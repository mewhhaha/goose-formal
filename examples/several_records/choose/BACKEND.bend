import Base
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Optimized code checks the index twice before it loads the flag.
def jumps(+order: Cmp,+off: Bool,+yes: S.Atom,+no: S.Atom) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),
    S.choose(S.bit(Bool.not(Bool.not(off))),
      S.choose(S.bit(Cmp.is_lt(order)),S.Good{no},S.Fault{}),S.choose(S.bit(Cmp.is_lt(order)),S.Good{yes},S.Fault{})),
    S.Fault{}))

def paths(+order: Cmp,+off: Bool,+full: Bool,+last: Nat,+ys: List<&2,List<&2,Nat>>,+used: Nat) ->
  {jumps(order,off,L.result(False{},full,last,ys,used),L.result(True{},full,last,ys,used)) ==
    S.within(Cmp.is_lt(order),S.Good{L.result(off,full,last,ys,used)}) : S.Value}:
  match order off:
    case LT{} True{}: {==}
    case LT{} False{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def linked(+last: Nat,+full: Bool,+xs: List<&2,List<&2,Nat>>,+used: Nat,+i: Nat,+policy: S.Policy) ->
  {jumps(Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),0n),
     L.result(False{},full,last,S.replaced(xs,i,1n,2n),used),L.result(True{},full,last,S.replaced(xs,i,1n,2n),used)) ==
   User.body(S.binary(S.Ne{},policy,S.within(Nat.is_lt(i,S.rows(xs)),S.word(S.cell(S.row_at(xs,i),0n))),S.word(0n)),
     S.set_row(xs,i,1n,2n),last,full,xs,used) : S.Value}:
  +off = Nat.is_eq(S.cell(S.row_at(xs,i),0n),0n)
  +ys = S.replaced(xs,i,1n,2n)
  %Equal.sym(S.Value,User.body(S.binary(S.Ne{},policy,S.within(Nat.is_lt(i,S.rows(xs)),
      S.word(S.cell(S.row_at(xs,i),0n))),S.word(0n)),S.set_row(xs,i,1n,2n),last,full,xs,used),
      S.within(Nat.is_lt(i,S.rows(xs)),S.Good{L.result(off,full,last,ys,used)}),User.source(last,full,xs,used,i,policy)) :
    {jumps(Nat.cmp(i,S.rows(xs)),off,L.result(False{},full,last,ys,used),L.result(True{},full,last,ys,used)) == _ : S.Value}
  paths(Nat.cmp(i,S.rows(xs)),off,full,last,ys,used)

def Target.execution(last,full,xs,used,i,r0,r1,d,h,m):
  match full:
    case True{}: linked(last,True{},xs,used,i,S.Modulo{m})
    case False{}: linked(last,False{},xs,used,i,S.Modulo{m})
