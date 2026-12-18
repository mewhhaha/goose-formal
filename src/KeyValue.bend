import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Token.bend as T
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Hash.bend as H
import ./KeyHash.bend as K
import ./KeySource.bend as Src
import ./Window.bend as Win
import ./TokenWindow.bend as X

# Canonical interned identifiers use a negative text offset. Every
# other present token gets the low 31 bits of its FNV-1a hash.
def interned(+x: Nat) -> S.Atom:
  S.Word{S.difference(64n,0n,B.extend(31n,32n,x))}

def hashed(+a: Win.Range) -> S.Atom:
  S.Word{B.low(31n,K.raw(Win.size(a),0n,a,H.seed_bits()))}

def key(+ident: Bool, +x: Nat, +a: Win.Range) -> S.Atom:
  Bool.pick(S.Atom,Bool.and(ident,Cmp.is_gt(Z.compare32(x,0n))),interned(x),hashed(a))

def empty() -> S.Atom:
  S.Flags{B.expand([69n,59n,114n,8n],64n)}

def answer(+data: List<&2,Nat>, +row: List<&2,Nat>, neg: Bool, past: Bool) -> S.Atom:
  Bool.pick(S.Atom,Bool.or(neg,past),empty(),
    key(Nat.is_eq(S.cell(row,7n),1n),S.cell(row,3n),Src.region(data,row)))

def result(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Atom:
  +i = S.bits64(id)
  answer(data,S.row_at(rows,i),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))))

def zero(k: Nat) -> {Z.high(k,0n) == False{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+w: {==}

def safe(+k: Nat, +x: Nat, sign: {Z.high(k,x) == False{} : Bool}) ->
  {S.safe(S.Minus{},k,0n,x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Bool,Z.high(k,1n+j),False{},sign) :
        {Bool.or(Bool.not(Bool.or(Z.high(k,0n),_)),
          S.test(S.Minus{},k,S.rank(k,0n),S.rank(k,1n+j))) == True{} : Bool}
        %Equal.sym(Bool,Z.high(k,0n),False{},zero(k)) :
          {Bool.or(Bool.not(Bool.or(_,False{})),
            S.test(S.Minus{},k,S.rank(k,0n),S.rank(k,1n+j))) == True{} : Bool} {==}

def sign(+x: Nat, +high: Bool, positive: A.Truth(Cmp.is_gt(Z.order(high,False{},x,0n)))) ->
  {high == False{} : Bool}:
  match high:
    case True{}: match positive:
    case False{}: {==}

def negative(+x: Nat, positive: A.Truth(Cmp.is_gt(Z.compare32(x,0n)))) ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.word(B.extend(31n,32n,x))) ==
   S.Good{interned(x)} : S.Value}:
  +v = B.extend(31n,32n,x)
  low = Equal.trans(Bool,Z.high(63n,v),Z.high(31n,x),False{},
    A.extension_sign(31n,32n,x),sign(x,Z.high(31n,x),positive))
  %Equal.sym(Bool,S.safe(S.Minus{},63n,0n,v),True{},safe(63n,v,low)) :
    {S.checked(_,S.difference(64n,0n,v)) == S.Good{interned(x)} : S.Value} {==}

def clear(+x: Nat, +v: S.Value, eq: {v == S.word(x) : S.Value}) ->
  {Src.masked(v) == S.Good{S.Word{B.low(31n,x)}} : S.Value}:
  %Equal.sym(S.Value,v,S.word(x),eq) : {Src.masked(_) == S.Good{S.Word{B.low(31n,x)}} : S.Value} {==}

def hash(+a: Win.Range, valid: Win.Valid(a)) ->
  {Src.masked(M.callee0(Win.view(a))) == S.Good{hashed(a)} : S.Value}:
  clear(K.raw(Win.size(a),0n,a,H.seed_bits()),M.callee0(Win.view(a)),K.walk(Win.size(a),0n,a,H.seed_bits(),({==},valid)))

def bounded(+a: Win.Range, lo: Bool, hi: Bool,
            fits: A.Truth(Bool.and(lo,hi)), valid: Win.Valid(a)) ->
  {Src.masked(M.callee0(S.within(hi,S.within(lo,Win.view(a))))) ==
    S.Good{hashed(a)} : S.Value}:
  match lo hi:
    case True{} True{}: hash(a,valid)
    case True{} False{}: match fits:
    case False{} _: match fits:

def truth(+a: Bool, proof: {a == True{} : Bool}) -> A.Truth(a):
  %Equal.sym(Bool,a,True{},proof) : A.Truth(_) Unit{}

def fallback(+data: List<&2,Nat>, +row: List<&2,Nat>, ok: T.Active(T.checks(True{},row,S.count(data)))) ->
  {Src.masked(M.callee0(Src.view(data,row))) == S.Good{hashed(Src.region(data,row))} : S.Value}:
  +lo = Nat.is_le(T.start(row),T.stop(row))
  +hi = Nat.is_le(T.stop(row),S.count(data))
  +fits = Bool.and(lo,hi)
  Win.again(fits,
    {Src.masked(M.callee0(Src.view(data,row))) == S.Good{hashed(Src.region(data,row))} : S.Value},
    truth(fits,T.enabled(lo,hi,ok)),u => v => bounded(Src.region(data,row),lo,hi,u,X.valid(data,row,v)))

def test(ident: Bool, pos: Bool) -> S.Value:
  S.choose(S.bit(ident),S.bit(pos),S.bit(False{}))

# A positive identifier needs no text range. Only the fallback
# receives the additional proof that the view fits its backing array.
def finish(+ident: Bool, +pos: Bool, +x: Nat, +a: Win.Range, +value: S.Value, +check: S.Value,
           proof: A.Truth(pos) ->
             {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.word(B.extend(31n,32n,x))) ==
              S.Good{interned(x)} : S.Value},
           rest: T.Active(check) -> {Src.masked(value) == S.Good{hashed(a)} : S.Value},
           ok: T.Active(S.binary(S.Or{},S.Exact{},test(ident,pos),check))) ->
  {S.choose(test(ident,pos),
    S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.word(B.extend(31n,32n,x))),
    Src.masked(value)) == S.Good{Bool.pick(S.Atom,Bool.and(ident,pos),interned(x),hashed(a))} : S.Value}:
  match ident pos:
    case True{} True{}: proof(Unit{})
    case True{} False{}: rest(ok)
    case False{} _: rest(ok)

def entry(+neg: Bool, +past: Bool, +inside: Bool, +row: List<&2,Nat>, size: Nat) -> S.Value:
  +tag = S.within(inside,S.word(S.cell(row,7n)))
  +x = S.within(inside,S.word(S.cell(row,3n)))
  +hit = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},tag,S.word(1n)),
    S.binary(S.SignedGt32{},S.Exact{},x,S.word(0n)))
  S.binary(S.Or{},S.Exact{},T.logic(neg,past),
    S.binary(S.Or{},S.Exact{},hit,T.checks(inside,row,size)))

def paths(+data: List<&2,Nat>, +row: List<&2,Nat>, neg: Bool, past: Bool, inside: Bool,
          ok: T.Active(entry(neg,past,inside,row,S.count(data)))) ->
  {Src.query(S.Exact{},data,row,neg,past,inside) == S.Good{answer(data,row,neg,past)} : S.Value}:
  match neg past inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: match ok:
    case False{} False{} True{}:
      +x = S.cell(row,3n)
      finish(Nat.is_eq(S.cell(row,7n),1n),Cmp.is_gt(Z.compare32(x,0n)),x,
        Src.region(data,row),M.callee0(Src.view(data,row)),T.checks(True{},row,S.count(data)),
        p => negative(x,p),q => fallback(data,row,q),ok)

def exact(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, ok: {G.eval(Req.entry(),C.inputs(data,rows,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {M.run(data,rows,id) == S.Good{result(data,rows,id)} : S.Value}:
  +i = S.bits64(id)
  +n = S.rows(rows)
  +row = S.row_at(rows,i)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +past = Cmp.is_ge(Z.compare(i,n))
  +inside = Nat.is_lt(i,n)
  Equal.trans(S.Value,M.run(data,rows,id),Src.run(S.Exact{},data,rows,id),S.Good{result(data,rows,id)},
    Src.extract(data,rows,id),paths(data,row,neg,past,inside,
      T.yes(entry(neg,past,inside,row,S.count(data)),ok)))
