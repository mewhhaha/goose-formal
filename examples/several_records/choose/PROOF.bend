import Base
import ./LAWS.bend as L
import ./ListLinks.bend as N
import ./ScanFlags.bend as F
import ./Token.bend as T
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

# The source with its two table accesses left open.
def body(test: S.Value,+set: S.Value,+last: Nat,+full: Bool,+xs: List<&2,List<&2,Nat>>,+used: Nat) -> S.Value:
  S.choose(test,
    S.chain(S.update(set,S.Good{L.items(xs,used)},0n),+v => S.apply(~S.pair,S.Good{L.log(1n,full)},v)),
    S.bind(S.choose(S.bit(full),S.Good{L.items(xs,1n)},S.Good{L.items(xs,used)}),+r =>
      S.chain(S.update(set,r,0n),+v => S.apply(~S.pair,S.Good{L.log(last,full)},v))))

def cases(+inside: Bool,+off: Bool,+full: Bool,+last: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat) ->
  {body(S.within(inside,S.bit(Bool.not(off))),S.within(inside,S.table(ys)),last,full,xs,used) ==
    S.within(inside,S.Good{L.result(off,full,last,ys,used)}) : S.Value}:
  match inside off full:
    case False{} _ _: {==}
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} _: {==}

def source(+last: Nat,+full: Bool,+xs: List<&2,List<&2,Nat>>,+used: Nat,+i: Nat,+policy: S.Policy) ->
  {body(S.binary(S.Ne{},policy,S.within(Nat.is_lt(i,S.rows(xs)),S.word(S.cell(S.row_at(xs,i),0n))),S.word(0n)),
     S.set_row(xs,i,1n,2n),last,full,xs,used) ==
   S.within(Nat.is_lt(i,S.rows(xs)),
     S.Good{L.result(Nat.is_eq(S.cell(S.row_at(xs,i),0n),0n),full,last,S.replaced(xs,i,1n,2n),used)}) : S.Value}:
  +inside = Nat.is_lt(i,S.rows(xs))
  +cell = S.cell(S.row_at(xs,i),0n)
  +ys = S.replaced(xs,i,1n,2n)
  +end = S.within(inside,S.Good{L.result(Nat.is_eq(cell,0n),full,last,ys,used)})
  %Equal.sym(S.Value,S.binary(S.Ne{},policy,S.within(inside,S.word(cell)),S.word(0n)),
     S.within(inside,S.bit(Bool.not(Nat.is_eq(cell,0n)))),F.differs(inside,cell,0n,policy)) :
    {body(_,S.set_row(xs,i,1n,2n),last,full,xs,used) == end : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,1n,2n),S.within(inside,S.table(ys)),N.edit(xs,i,1n,2n)) :
    {body(S.within(inside,S.bit(Bool.not(Nat.is_eq(cell,0n)))),_,last,full,xs,used) == end : S.Value}
  cases(inside,Nat.is_eq(cell,0n),full,last,xs,ys,used)

def model(+last: Nat,full: Bool,+xs: List<&2,List<&2,Nat>>,+used: Nat,+i: Nat) ->
  {Model.run(last,full,xs,used,i) == S.within(Nat.is_lt(i,S.rows(xs)),
    S.Good{L.result(Nat.is_eq(S.cell(S.row_at(xs,i),0n),0n),full,last,S.replaced(xs,i,1n,2n),used)}) : S.Value}:
  match full:
    case True{}: source(last,True{},xs,used,i,S.Exact{})
    case False{}: source(last,False{},xs,used,i,S.Exact{})

def L.choose(last,full,xs,used,i,ok):
  +out : S.Value = S.Good{L.result(Nat.is_eq(S.cell(S.row_at(xs,i),0n),0n),full,last,S.replaced(xs,i,1n,2n),used)}
  %F.present(Nat.is_lt(i,S.rows(xs)),out,T.yes(S.bit(Nat.is_lt(i,S.rows(xs))),ok)) : {Model.run(last,full,xs,used,i) == _ : S.Value}
  model(last,full,xs,used,i)

def Safety.total(last,full,xs,used,i,ok):
  (L.result(Nat.is_eq(S.cell(S.row_at(xs,i),0n),0n),full,last,S.replaced(xs,i,1n,2n),used),L.choose(last,full,xs,used,i,ok))

def Safety.satisfiable():
  (0n,False{},[[0n,0n]],0n,0n,{==})
