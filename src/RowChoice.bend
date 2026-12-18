import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowMatch.bend as F
import ./RowRange.bend as D
import ./RowBound.bend as H

def reject(early: Bool, q: F.Query, rest: S.Value) -> S.Value:
  S.choose(S.bit(early),S.Good{F.fallback(q)},rest)

def answer(early: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query) -> S.Atom:
  Bool.pick(S.Atom,early,F.fallback(q),F.first(S.rows(xs),i,limit,xs,q))

def total(+early: Bool, +signed: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query, current: Z.Below(i,Z.weight(63n)),
          valid: D.admitted(limit,xs)) ->
  {reject(early,q,D.run(1n+S.rows(xs),S.Exact{},signed,i,limit,xs,q)) ==
   S.Good{answer(early,i,limit,xs,q)} : S.Value}:
  match early:
    case True{}: {==}
    case False{}: H.bounded(signed,i,limit,xs,q,current,valid)

def flag(a: S.Atom) -> Bool:
  match a:
    case S.Bit{b}: b
    case _: False{}

def bit(+a: S.Atom) -> Type:
  {a == S.Bit{flag(a)} : S.Atom}

def decide(ok: Bool, +a: S.Atom, yes: bit(a)) ->
  bit(Bool.pick(S.Atom,ok,S.Bit{True{}},a)):
  match ok:
    case True{}: {==}
    case False{}: yes

def unset(ok: Bool, +a: S.Atom, yes: bit(a)) ->
  bit(Bool.pick(S.Atom,ok,a,S.Bit{False{}})):
  match ok:
    case True{}: yes
    case False{}: {==}

def predicate(n: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +k: Nat, +x: Nat, +f: F.Filter) ->
  bit(F.first(n,i,limit,xs,F.Find{k,x,f,F.Present{},S.Bit{False{}}})):
  match n:
    case 0n: {==}
    case 1n+ +j:
      +q : F.Query = F.Find{k,x,f,F.Present{},S.Bit{False{}}}
      +row = S.row_at(xs,i)
      +tail = F.first(j,1n+i,limit,xs,q)
      unset(Nat.is_lt(i,limit),F.select(q,row,tail),
        decide(F.accepts(q,row),tail,predicate(j,1n+i,limit,xs,k,x,f)))

def present(early: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +k: Nat, +x: Nat, +f: F.Filter) ->
  bit(answer(early,i,limit,xs,F.Find{k,x,f,F.Present{},S.Bit{False{}}})):
  match early:
    case True{}: {==}
    case False{}: predicate(S.rows(xs),i,limit,xs,k,x,f)

def success(+v: S.Value, +a: S.Atom, eq: {v == S.Good{a} : S.Value}, yes: bit(a)) ->
  {S.predicate(v) == Some{flag(a)} : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,v,S.Good{a},eq) : {S.predicate(_) == Some{flag(a)} : Maybe<&2,Bool>}
  %Equal.sym(S.Atom,a,S.Bit{flag(a)},yes) :
    {S.predicate(S.Good{_}) == Some{flag(a)} : Maybe<&2,Bool>} {==}
