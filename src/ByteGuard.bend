import Base
import ./Bits.bend as B
import ./ByteClass.bend as D
import ./ByteTests.bend as T
import ./Memo.bend as M
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K

def check(kind: Bool, sign: Bool, +o: Cmp, tag: Bool, clear: Bool, no: S.Value, +tail: S.Value) -> S.Value:
  mark = Q.load(1n,o,S.choose(S.bit(Bool.not(Bool.not(clear))),tail,no))
  node = Q.load(1n,o,S.choose(S.bit(tag),mark,tail))
  S.choose(S.bit(kind),S.choose(S.bit(sign),node,tail),tail)

def final(+tag: Bool, +clear: Bool, +no: S.Value, +tail: S.Value) ->
  {S.choose(S.bit(tag),S.choose(S.bit(Bool.not(Bool.not(clear))),tail,no),tail) ==
   S.choose(S.binary(S.And{},S.Exact{},S.bit(tag),S.bit(Bool.not(clear))),no,tail) : S.Value}:
  match tag clear:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def decision(+kind: Bool, +sign: Bool, +o: Cmp, +tag: Nat, +flags: Nat, +no: S.Value, +tail: S.Value) ->
  {check(kind,sign,o,Nat.is_eq(S.link(True{},tag),5n),Nat.is_eq(B.single(43n,flags),0n),no,tail) ==
   S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},
    S.choose(S.bit(kind),S.bit(sign),S.bit(False{})),
    S.binary(S.Eq{},S.Exact{},S.widen32(S.within(Cmp.is_lt(o),S.word(tag))),S.word(5n))),
    S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(Cmp.is_lt(o),S.word(flags)),S.power(43n)),S.word(0n))),
    no,tail) : S.Value}:
  match kind sign o:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}
    case True{} True{} LT{}: final(Nat.is_eq(S.link(True{},tag),5n),Nat.is_eq(B.single(43n,flags),0n),no,tail)

def declaration(+xs: List<&2,List<&2,Nat>>, k: Nat, +d: Nat, no: S.Value, tail: S.Value) -> S.Value:
  check(Nat.is_eq(k,8n),Cmp.is_ge(Z.compare(d,0n)),Nat.cmp(d,S.rows(xs)),Nat.is_eq(S.link(True{},D.cell(xs,d,2n)),5n),
    Nat.is_eq(B.single(43n,D.cell(xs,d,1n)),0n),no,tail)

def root(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, sign: Cmp, o: Cmp, no: S.Value, +tail: S.Value) -> S.Value:
  marked = declaration(xs,S.cell(row,0n),S.cell(row,3n),no,tail)
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,o,marked),tail)

def ready(+sign: Cmp, +o: Cmp, +xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +no: S.Value, +tail: S.Value) ->
  {root(xs,row,sign,o,no,tail) ==
    S.choose(S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),
      S.bind(S.within(Cmp.is_lt(o),S.Good{S.Row{row}}),
        +r => T.marked(S.member(r,0n),S.member(r,3n),xs))),no,tail) : S.Value}:
  match sign o:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case GT{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}:
      +d = S.cell(row,3n)
      decision(Nat.is_eq(S.cell(row,0n),8n),Cmp.is_ge(Z.compare(d,0n)),Nat.cmp(d,S.rows(xs)),
        D.cell(xs,d,2n),D.cell(xs,d,1n),no,tail)
    case GT{} LT{}:
      +d = S.cell(row,3n)
      decision(Nat.is_eq(S.cell(row,0n),8n),Cmp.is_ge(Z.compare(d,0n)),Nat.cmp(d,S.rows(xs)),
        D.cell(xs,d,2n),D.cell(xs,d,1n),no,tail)

def prior(record: S.Atom,+known: S.Value,rest: S.Value) -> S.Value:
  S.seq(known,S.choose(S.binary(S.SignedGe{},S.Exact{},known,S.word(0n)),
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},known,S.word(1n)),S.Good{record}),rest))

def cache(record: S.Atom,same: Bool,valid: Bool,+v: Nat,x: S.Value,y: S.Value,z: S.Value) -> S.Value:
  keep : S.Value = S.Good{S.Pair{S.Bit{Nat.is_eq(v,1n)},record}}
  S.choose(S.bit(same),S.choose(S.bit(Bool.not(valid)),S.choose(S.bit(Cmp.is_lt(Z.compare(v,0n))),x,keep),y),z)

def hit(+sign: Cmp,+v: Nat,+record: S.Atom,+rest: S.Value) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),rest,S.Good{S.Pair{S.Bit{Nat.is_eq(v,1n)},record}}) ==
   S.choose(S.bit(Cmp.is_ge(sign)),S.Good{S.Pair{S.Bit{Nat.is_eq(v,1n)},record}},rest) : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def decoded(+same: Bool,+empty: Bool,+v: Nat,+record: S.Atom,+rest: S.Value) ->
  {cache(record,same,empty,v,rest,rest,rest) ==
   prior(record,S.choose(S.bit(Bool.not(same)),M.decode(S.word(0n)),
    S.choose(S.bit(empty),S.boundary(True{},0n),S.word(v))),rest) : S.Value}:
  match same empty:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: hit(Z.compare(v,0n),v,record,rest)

def decision_bits(+same: Bool, +bits: Nat, +record: S.Atom, +rest: S.Value) ->
  {cache(record,same,Nat.is_eq(B.masked(64n,bits,1n),0n),S.signed_shift(bits,1n),rest,rest,rest) ==
   prior(record,M.decode(S.choose(S.bit(Bool.not(same)),S.word(0n),S.word(bits))),rest) : S.Value}:
  match same:
    case False{}: {==}
    case True{}: decoded(True{},Nat.is_eq(B.masked(64n,bits,1n),0n),S.signed_shift(bits,1n),record,rest)

def memo(record: S.Atom, o: Cmp, +old: Nat, tag: Nat, x: S.Value, y: S.Value, z: S.Value) -> S.Value:
  +bits = M.extract(old,0n)
  Q.load(1n,o,cache(record,Nat.is_eq(S.signed_shift(old,16n),tag),
    Nat.is_eq(B.masked(64n,bits,1n),0n),S.signed_shift(bits,1n),x,y,z))

def match_tag(+o: Cmp, +old: Nat, +tag: Nat, +record: S.Atom, +rest: S.Value) ->
  {memo(record,o,old,tag,rest,rest,rest) ==
    prior(record,M.decode(M.read(S.within(Cmp.is_lt(o),S.word(old)),S.word(tag),S.word(0n))),rest) : S.Value}:
  match o:
    case LT{}: decision_bits(Nat.is_eq(S.signed_shift(old,16n),tag),M.extract(old,0n),record,rest)
    case EQ{}: {==}
    case GT{}: {==}

def gates(early: Bool, negative: Bool, past: Bool, o: Cmp, kind: Bool, record: S.Atom, next: S.Value) -> S.Value:
  +no : S.Value = S.Good{S.Pair{S.Bit{False{}},record}}
  ty = Q.load(0n,o,S.choose(S.bit(Bool.not(Bool.not(kind))),next,no))
  S.choose(S.bit(early),no,S.choose(S.bit(negative),no,S.choose(S.bit(Bool.not(past)),ty,no)))

def skip(+kind: Bool,+record: S.Atom,+next: S.Value) ->
  {S.choose(S.bit(Bool.not(Bool.not(kind))),next,S.Good{S.Pair{S.Bit{False{}},record}}) ==
   S.choose(S.bit(Bool.not(kind)),S.Good{S.Pair{S.Bit{False{}},record}},next) : S.Value}:
  match kind:
    case True{}: {==}
    case False{}: {==}

def initial(+early: Bool,+negative: Bool,+past: Bool,+o: Cmp,+k: Nat,+record: S.Atom,+next: S.Value) ->
  {gates(early,negative,past,o,Nat.is_eq(k,8n),record,next) ==
   S.choose(S.choose(S.bit(early),S.bit(True{}),S.binary(S.Ne{},S.Exact{},
    K.lookup(negative,past,Cmp.is_lt(o),k),S.word(8n))),S.Good{S.Pair{S.Bit{False{}},record}},next) : S.Value}:
  match early negative past o:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} LT{}: skip(Nat.is_eq(k,8n),record,next)
    case False{} False{} False{} EQ{}: {==}
    case False{} False{} False{} GT{}: {==}

def continue_at(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, no: S.Value, x: S.Value) -> S.Value:
  +o = Nat.cmp(i,S.rows(ys))
  root(xs,S.row_at(ys,i),Z.compare(i,0n),o,no,Q.load(1n,o,x))

def run(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +no: S.Value,
        x: S.Value, y: S.Value, z: S.Value) -> S.Value:
  +record = D.record(xs,ys)
  +o = Nat.cmp(i,S.rows(ys))
  read = memo(record,o,D.cell(ys,i,23n),S.sum(64n,i,1n),continue_at(xs,ys,i,no,x),
    continue_at(xs,ys,i,no,y),continue_at(xs,ys,i,no,z))
  gates(D.early(i),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),o,
    Nat.is_eq(D.cell(ys,i,0n),8n),record,read)

def access(+o: Cmp, +v: S.Value) -> {Q.load(1n,o,v) == S.within(Cmp.is_lt(o),v) : S.Value}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def single(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +no: S.Value, +x: S.Value, +m: Nat) ->
  {run(xs,ys,i,no,x,x,x) == T.start(xs,ys,i,False{},S.Modulo{m},no,S.within(Nat.is_lt(i,S.rows(ys)),x)) : S.Value}:
  +entry = run(xs,ys,i,no,x,x,x)
  +record = D.record(xs,ys)
  +o = Nat.cmp(i,S.rows(ys))
  +old = D.cell(ys,i,23n)
  +tag = S.sum(64n,i,1n)
  +row = S.row_at(ys,i)
  +known = T.known(ys,i,False{},S.Modulo{m})
  +ignore = T.ignore(ys,i)
  +rest = continue_at(xs,ys,i,no,x)
  +keep : S.Value = S.Good{S.Pair{S.Bit{False{}},record}}
  %access(o,x) : {entry == T.start(xs,ys,i,False{},S.Modulo{m},no,_) : S.Value}
  %ready(Z.compare(i,0n),o,xs,row,no,Q.load(1n,o,x)) :
    {entry == S.choose(ignore,keep,prior(record,known,_)) : S.Value}
  %match_tag(o,old,tag,record,rest) : {entry == S.choose(ignore,keep,_) : S.Value}
  initial(D.early(i),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),o,S.cell(row,0n),record,
    memo(record,o,old,tag,rest,rest,rest))

def select(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +no: S.Value, +yes: S.Value,
           +x: S.Value,+y: S.Value,+z: S.Value,+m: Nat,
           left: {x == D.scan(1n+S.rows(xs),xs,ys,D.cell(ys,i,4n),yes,no) : S.Value},
           middle: {y == D.scan(1n+S.rows(xs),xs,ys,D.cell(ys,i,4n),yes,no) : S.Value},
           right: {z == D.scan(1n+S.rows(xs),xs,ys,D.cell(ys,i,4n),yes,no) : S.Value}) ->
  {run(xs,ys,i,no,x,y,z) == T.expression(xs,ys,i,False{},S.Modulo{m},yes,no) : S.Value}:
  +v = D.scan(1n+S.rows(xs),xs,ys,D.cell(ys,i,4n),yes,no)
  +out = T.expression(xs,ys,i,False{},S.Modulo{m},yes,no)
  %Equal.sym(S.Value,x,v,left) : {run(xs,ys,i,no,_,y,z) == out : S.Value}
  %Equal.sym(S.Value,y,v,middle) : {run(xs,ys,i,no,v,_,z) == out : S.Value}
  %Equal.sym(S.Value,z,v,right) : {run(xs,ys,i,no,v,v,_) == out : S.Value}
  single(xs,ys,i,no,v,m)
