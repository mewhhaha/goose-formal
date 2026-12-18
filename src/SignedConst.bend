import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Groups.bend as F
import ./Immediate.bend as I
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOp.bend as O
import ./SignedWrite.bend as J
import ./Sleb.bend as T

# An i32.const keeps the low 32 bits and encodes their signed value.
def wide(x: Nat) -> Nat:
  B.extend(31n,32n,B.low(32n,x))

def low(+x: Nat) ->
  {B.low(7n,B.low(32n,x)) == B.low(7n,B.extend(31n,32n,B.low(32n,x))) : Nat}:
  +i = B.low(32n,x)
  %M.lower(7n,25n,B.extend(31n,32n,B.low(32n,x))) :
    {B.low(7n,i) == _ : Nat}
  %Equal.sym(Nat,B.low(32n,B.extend(31n,32n,B.low(32n,x))),i,
    Equal.trans(Nat,B.low(32n,B.extend(31n,32n,B.low(32n,x))),B.low(32n,i),i,
      M.low_fill(Z.high(31n,i),32n,32n,i),M.retain(32n,0n,x))) :
    {B.low(7n,i) == B.low(7n,_) : Nat}
  {==}

def order(+sign: Bool,+i: Nat) ->
  {Z.order(sign,False{},i,64n) == Z.order(sign,False{},B.fill(sign,32n,32n,i),64n) : Cmp}:
  match sign:
    case True{}: {==}
    case False{}: {==}

def compare(+i: Nat) ->
  {Z.compare32(i,64n) == Z.compare(B.extend(31n,32n,i),64n) : Cmp}:
  +v = B.extend(31n,32n,i)
  %Equal.sym(Bool,Z.high(63n,v),Z.high(31n,i),A.extension_sign(31n,32n,i)) :
    {Z.compare32(i,64n) == Z.order(_,False{},v,64n) : Cmp}
  order(Z.high(31n,i),i)

def bytes(+v: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Bool.and(S.lower_bound(6n,v),Z.fits(6n,v)),[B.low(7n,v)],O.bytes(v))

def pair(+out: S.Value,+a: S.Value,+b: S.Value) -> S.Value:
  S.seq(out,S.seq(a,S.seq(b,S.bind(S.apply(~S.push,S.apply(~S.push,S.buffer(Nil{}),a),b),
    +arg => S.bind(S.apply(~S.splice,out,arg),+end => end)))))

def shortcut(xs: List<&2,Nat>,op: Nat,b: S.Value) -> S.Value:
  I.done(pair(S.buffer(xs),S.word(op),b))

def source(+xs: List<&2,Nat>,+op: Nat,+v: Nat,upper: S.Value,b: S.Value) -> S.Value:
  S.choose(J.predicate(6n,v,upper),shortcut(xs,op,b),I.done(O.source(xs,op,v)))

def emit(+xs: List<&2,Nat>,+op: Nat,+v: Nat,+upper: S.Value,+b: S.Value,
         cmp: {upper == S.bit(Z.fits(6n,v)) : S.Value},
         digit: {b == S.word(B.low(7n,v)) : S.Value}) ->
  {source(xs,op,v,upper,b) == O.result(xs,op,bytes(v)) : S.Value}:
  +goal = O.result(xs,op,bytes(v))
  +guard = J.predicate(6n,v,upper)
  %Equal.sym(S.Value,O.source(xs,op,v),O.result(xs,op,O.bytes(v)),O.emit(xs,op,v)) :
    {S.choose(guard,shortcut(xs,op,b),I.done(_)) == goal : S.Value}
  %Equal.sym(S.Value,b,S.word(B.low(7n,v)),digit) :
    {S.choose(guard,shortcut(xs,op,_),O.result(xs,op,O.bytes(v))) == goal : S.Value}
  %Equal.sym(S.Value,upper,S.bit(Z.fits(6n,v)),cmp) :
    {S.choose(J.predicate(6n,v,_),O.result(xs,op,[B.low(7n,v)]),O.result(xs,op,O.bytes(v))) == goal : S.Value}
  O.pick(S.lower_bound(6n,v),Z.fits(6n,v),xs,op,[B.low(7n,v)],O.bytes(v))

def digit(+x: Nat) ->
  {S.checked_narrow(S.Word{8n},S.Word{B.masked(32n,B.low(32n,x),127n)}) ==
   S.word(B.low(7n,B.extend(31n,32n,B.low(32n,x)))) : S.Value}:
  +i = B.low(32n,x)
  %low(x) : {S.checked_narrow(S.Word{8n},S.Word{B.masked(32n,i,127n)}) == S.word(_) : S.Value}
  %Equal.sym(Nat,B.masked(32n,i,127n),B.low(7n,i),M.low_mask(7n,25n,i)) :
    {S.checked_narrow(S.Word{8n},S.Word{_}) == S.word(B.low(7n,i)) : S.Value}
  F.cast(B.low(7n,i),F.low8(i))

def upper(+i: Nat) ->
  {S.bit(Cmp.is_lt(Z.compare32(i,64n))) == S.bit(Z.fits(6n,B.extend(31n,32n,i))) : S.Value}:
  +v = B.extend(31n,32n,i)
  %Equal.sym(Cmp,Z.compare32(i,64n),Z.compare(v,64n),compare(i)) :
    {S.bit(Cmp.is_lt(_)) == S.bit(Z.fits(6n,v)) : S.Value}
  J.upper(v)

def branch32(xs: List<&2,Nat>,+i: Nat) -> S.Value:
  source(xs,65n,B.extend(31n,32n,i),S.bit(Cmp.is_lt(Z.compare32(i,64n))),
    S.checked_narrow(S.Word{8n},S.Word{B.masked(32n,i,127n)}))

def emit32(+xs: List<&2,Nat>,+x: Nat) ->
  {branch32(xs,B.low(32n,x)) == S.Good{S.Buffer{xs,65n <> bytes(B.extend(31n,32n,B.low(32n,x)))}} : S.Value}:
  +i = B.low(32n,x)
  emit(xs,65n,B.extend(31n,32n,i),S.bit(Cmp.is_lt(Z.compare32(i,64n))),
    S.checked_narrow(S.Word{8n},S.Word{B.masked(32n,i,127n)}),upper(i),digit(x))

def emit64(+xs: List<&2,Nat>,+x: Nat) ->
  {source(xs,66n,x,J.small(x),J.digit(x)) == O.result(xs,66n,bytes(x)) : S.Value}:
  emit(xs,66n,x,J.small(x),J.digit(x),J.upper(x),F.digit(x))

# Once the one-group path is included, the two shortcuts and the
# general encoder always produce the shortest signed encoding.
def payload(ds: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{Nil{},ds}}

def select(+lo: Bool,+hi: Bool,+a: List<&2,Nat>,+b: List<&2,Nat>) ->
  {payload(Bool.pick(List<&2,Nat>,Bool.and(lo,hi),a,b)) ==
   S.choose(S.binary(S.And{},S.Exact{},S.bit(lo),S.bit(hi)),payload(a),payload(b)) : S.Value}:
  match lo hi:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def choose(+k: Nat,+v: Nat,+a: List<&2,Nat>,+b: List<&2,Nat>) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Bool.and(S.lower_bound(k,v),Z.fits(k,v)),a,b)

def groups(+v: Nat,c: List<&2,Nat>) -> List<&2,Nat>:
  choose(6n,v,[B.low(7n,v)],choose(13n,v,O.pair(v),c))

def paths(+v: Nat,+c: List<&2,Nat>) ->
  {payload(groups(v,c)) ==
   J.paths(6n,13n,v,payload([B.low(7n,v)]),payload(O.pair(v)),payload(c)) : S.Value}:
  +a : List<&2,Nat> = [B.low(7n,v)]
  +b = O.pair(v)
  +more = choose(13n,v,b,c)
  %Equal.sym(S.Value,J.small(v),S.bit(Z.fits(6n,v)),J.upper(v)) :
    {payload(groups(v,c)) == S.choose(J.predicate(6n,v,_),payload(a),
      S.choose(J.predicate(13n,v,J.medium(v)),payload(b),payload(c))) : S.Value}
  %select(S.lower_bound(13n,v),Z.fits(13n,v),b,c) :
    {payload(groups(v,c)) == S.choose(J.predicate(6n,v,S.bit(Z.fits(6n,v))),payload(a),_) : S.Value}
  select(S.lower_bound(6n,v),Z.fits(6n,v),a,more)

def first(+s: Bool,+x: Nat) ->
  {payload([B.low(7n,C.word(64n,s,x))]) == payload([C.word(7n,s,x)]) : S.Value}:
  %C.lower(7n,57n,s,x) : {payload([B.low(7n,C.word(64n,s,x))]) == payload([_]) : S.Value}
  {==}

def second(+s: Bool,+x: Nat,fit: Z.Below(x,Z.weight(63n))) ->
  {payload(O.pair(C.word(64n,s,x))) == payload([128n+C.word(7n,s,x),C.word(7n,s,B.high(7n,x))]) : S.Value}:
  +v = C.word(64n,s,x)
  +q = B.high(7n,x)
  %C.lower(7n,57n,s,x) : {payload(O.pair(v)) == payload([128n+_,C.word(7n,s,q)]) : S.Value}
  %C.lower(7n,57n,s,q) : {payload(O.pair(v)) == payload([128n+B.low(7n,v),_]) : S.Value}
  %J.arithmetic(s,x,fit) : {payload(O.pair(v)) == payload([128n+B.low(7n,v),B.low(7n,_)]) : S.Value}
  {==}

def shortest(+s: Bool,+x: Nat,fit: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n))) ->
  {payload(groups(C.word(64n,s,x),T.encode(10n,s,x))) == payload(T.encode(10n,s,x)) : S.Value}:
  (p,q) = fit
  +v = C.word(64n,s,x)
  +a = payload([B.low(7n,v)])
  +b = payload(O.pair(v))
  +c = payload(T.encode(10n,s,x))
  %Equal.sym(S.Value,payload(groups(v,T.encode(10n,s,x))),J.paths(6n,13n,v,a,b,c),paths(v,T.encode(10n,s,x))) :
    {_ == c : S.Value}
  %J.choose(Nil{},s,x,a,b,c,first(s,x),second(s,x,p),{==}) :
    {J.paths(6n,13n,v,a,b,c) == _ : S.Value}
  J.split(s,x,a,b,c,C.twice(x,Z.weight(63n),q))

def data(v: S.Value) -> List<&2,Nat>:
  match v:
    case S.Good{S.Buffer{Nil{},ds}}: ds
    case _: Nil{}

def canonical(+v: Nat,fit: {B.low(64n,v) == v : Nat}) ->
  {bytes(v) == T.bytes(v) : List<&2,Nat>}:
  +s = B.test(63n,v)
  +x = C.word(64n,s,v)
  %Equal.trans(Nat,C.word(64n,s,x),B.low(64n,v),v,C.inverse(64n,s,v),fit) :
    {groups(_,T.bytes(v)) == T.bytes(v) : List<&2,Nat>}
  %shortest(s,x,C.twice(x,Z.weight(63n),C.magnitude(63n,v))) :
    {groups(C.word(64n,s,x),T.bytes(v)) == data(_) : List<&2,Nat>}
  {==}

def preserved(+n: Nat,+k: Nat,+x: Nat) ->
  {B.low(1n+Nat.add(n,k),B.extend(n,k,B.low(1n+n,x))) ==
   B.extend(n,k,B.low(1n+n,x)) : Nat}:
  +i = B.low(1n+n,x)
  B.recover(1n+Nat.add(n,k),B.extend(n,k,i),A.extension_fits(n,k,i,B.low_fits(1n+n,x)))

def canonical32(+x: Nat) ->
  {bytes(B.extend(31n,32n,B.low(32n,x))) == T.bytes(B.extend(31n,32n,B.low(32n,x))) : List<&2,Nat>}:
  canonical(B.extend(31n,32n,B.low(32n,x)),preserved(31n,32n,x))

def canonical64(+x: Nat) ->
  {bytes(B.low(64n,x)) == T.bytes(B.low(64n,x)) : List<&2,Nat>}:
  canonical(B.low(64n,x),M.retain(64n,0n,x))
