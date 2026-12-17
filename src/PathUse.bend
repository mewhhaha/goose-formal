import Base
import ./Chains.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z

# An arbitrary continuation of a walk has only two possible inputs.
# This includes failed and cyclic walks even outside the entry contract.
def value(v: Maybe<&2,Nat>) -> S.Value:
  match v:
    case None{}: S.Fault{}
    case Some{i}: S.word(i)

def End(v: S.Value) -> Type:
  (&j:Maybe<&2,Nat> -> {v == value(j) : S.Value})

def select(stop: Bool, inside: Bool, more: Bool, +i: Nat, +v: S.Value, next: End(v)) ->
  End(C.select(stop,inside,more,i,v)):
  match stop inside more:
    case True{} _ _: (Some{i},{==})
    case False{} False{} _: (None{},{==})
    case False{} True{} False{}: (Some{i},{==})
    case False{} True{} True{}: next

def end(n: Nat,+xs: List<&2,List<&2,Nat>>,+key: Nat,+narrow: Bool,+gate: S.Gate,+i: Nat) ->
  End(S.follow(n,xs,key,narrow,gate,i)):
  match n:
    case 0n: (None{},{==})
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +j = S.link(narrow,S.cell(row,key))
      select(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.follows(S.row_gate(gate),i,row),i,
             S.follow(k,xs,key,narrow,gate,j),end(k,xs,key,narrow,gate,j))

def missing(inside: Bool) -> {S.within(inside,S.Fault{}) == S.Fault{} : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

# A selected self-link can never provide an endpoint, whatever the
# bound. Outside the acyclic contract this is exhaustion in the model.
def stuck(n: Nat,+xs: List<&2,List<&2,Nat>>,+key: Nat,+narrow: Bool,+gate: S.Gate,+i: Nat,
          +active: {S.stops(gate,Z.compare(i,0n)) == False{} : Bool},
          +take: {S.follows(S.row_gate(gate),i,S.row_at(xs,i)) == True{} : Bool},
          +back: {S.link(narrow,S.cell(S.row_at(xs,i),key)) == i : Nat}) ->
  {S.follow(n,xs,key,narrow,gate,i) == S.Fault{} : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +next = S.link(narrow,S.cell(row,key))
      +inside = Nat.is_lt(i,S.rows(xs))
      %Equal.sym(Bool,S.stops(gate,Z.compare(i,0n)),False{},active) :
        {C.select(_,inside,S.follows(S.row_gate(gate),i,row),i,S.follow(k,xs,key,narrow,gate,next)) == S.Fault{} : S.Value}
      %Equal.sym(Bool,S.follows(S.row_gate(gate),i,row),True{},take) :
        {C.select(False{},inside,_,i,S.follow(k,xs,key,narrow,gate,next)) == S.Fault{} : S.Value}
      %Equal.sym(Nat,next,i,back) :
        {S.within(inside,S.follow(k,xs,key,narrow,gate,_)) == S.Fault{} : S.Value}
      %Equal.sym(S.Value,S.follow(k,xs,key,narrow,gate,i),S.Fault{},
        stuck(k,xs,key,narrow,gate,i,active,take,back)) :
        {S.within(inside,_) == S.Fault{} : S.Value}
      missing(inside)
