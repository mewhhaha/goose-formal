import Base
import ./ByteClass.bend as D
import ./FieldMemo.bend as F
import ./Memo.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K

def fetch(t: S.Value, i: S.Value, j: Nat) -> S.Value:
  S.apply(~S.column,t,S.apply(~S.pair,i,S.word(j)))

def kind(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +n = S.rows(ys)
  K.lookup(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)),Nat.is_lt(i,n),D.cell(ys,i,0n))

def ignore(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.choose(S.bit(D.early(i)),S.bit(True{}),S.binary(S.Ne{},S.Exact{},kind(ys,i),S.word(8n)))

def guarded(+guard: S.Value, raw: S.Value) -> S.Value:
  S.choose(guard,M.decode(S.choose(guard,raw,S.Fault{})),S.Fault{})

def known(+ys: List<&2,List<&2,Nat>>, +i: Nat, test: Bool, p: S.Policy) -> S.Value:
  +inside = Nat.is_lt(i,S.rows(ys))
  guard = Bool.pick(S.Value,test,M.permitted(inside,S.safe(S.Plus{},63n,i,1n),True{},0n),S.bit(True{}))
  guarded(guard,M.read(S.within(inside,S.word(D.cell(ys,i,23n))),F.tag(i,p),S.word(0n)))

def root_guard(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +decl = fetch(S.table(ys),S.word(i),3n)
  kind = fetch(S.table(ys),S.word(i),0n)
  before = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(8n)),
    S.binary(S.SignedGe{},S.Exact{},decl,S.word(0n)))
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(True{}),
    S.choose(S.bit(Nat.is_lt(i,S.rows(ys))),
      S.binary(S.Or{},S.Exact{},S.invert(before),S.binary(S.Lt{},S.Exact{},decl,S.word(S.rows(xs)))),S.bit(False{})))

def marked(+kind: S.Value, +decl: S.Value, +xs: List<&2,List<&2,Nat>>) -> S.Value:
  +has_decl = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(8n)),
    S.binary(S.SignedGe{},S.Exact{},decl,S.word(0n)))
  tag = S.binary(S.Eq{},S.Exact{},S.widen32(fetch(S.table(xs),decl,2n)),S.word(5n))
  flag = S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},fetch(S.table(xs),decl,1n),S.power(43n)),S.word(0n))
  S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},has_decl,tag),flag)

def root(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, test: Bool) -> S.Value:
  guard = Bool.pick(S.Value,test,root_guard(xs,ys,i),S.bit(True{}))
  S.choose(guard,S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),
    S.bind(S.within(Nat.is_lt(i,S.rows(ys)),S.Good{S.Row{S.row_at(ys,i)}}),
      +r => marked(S.member(r,0n),S.member(r,3n),xs))),S.Fault{})

def branch(+record: S.Value, skip: S.Value, +value: S.Value, root: S.Value, no: S.Value, tail: S.Value) -> S.Value:
  S.choose(skip,S.apply(~S.pair,S.bit(False{}),record),
    S.seq(value,S.choose(S.binary(S.SignedGe{},S.Exact{},value,S.word(0n)),
      S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},value,S.word(1n)),record),S.choose(root,no,tail))))

def start(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +test: Bool, p: S.Policy,
          no: S.Value, tail: S.Value) -> S.Value:
  branch(S.Good{D.record(xs,ys)},ignore(ys,i),known(ys,i,test,p),root(xs,ys,i,test),no,tail)

def rest(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
         yes: S.Value, no: S.Value) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(ys)),D.scan(1n+S.rows(xs),xs,ys,D.cell(ys,i,4n),yes,no))

def expression(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, test: Bool, +p: S.Policy,
               yes: S.Value, +no: S.Value) -> S.Value:
  start(xs,ys,i,test,p,no,rest(xs,ys,i,yes,no))

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, +test: Bool,
           +p: S.Policy) -> S.Value:
  expression(xs,ys,i,test,p,F.source(xs,ys,i,f,True{},test,p),F.source(xs,ys,i,f,False{},test,p))
