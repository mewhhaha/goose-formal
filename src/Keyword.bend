import Base
import ./Sequence.bend as Q
import ./Semantics.bend as S
import ./Bounds.bend as A

# A filter is allowed to collide. Only equality of the complete spelling
# decides whether this table entry can return its reserved token kind.
def filter(~hash: List<&2,Nat> -> Nat, +query: List<&2,Nat>, +key: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(hash(query),hash(key)),Nat.is_eq(S.count(query),S.count(key)))

def hit(~hash: List<&2,Nat> -> Nat, +query: List<&2,Nat>, +key: List<&2,Nat>,
        eq: A.Truth(Q.equal(query,key))) ->
  {filter(~hash,query,key) == True{} : Bool}:
  %Q.reflect(query,key,eq) :
    {filter(~hash,query,_) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(hash(query),hash(query)),True{},Q.reflexive(hash(query))) :
    {Bool.and(_,Nat.is_eq(S.count(query),S.count(query))) == True{} : Bool}
  Q.reflexive(S.count(query))

def decide(+pass: Bool, +same: Bool, +kind: Nat,
           necessary: A.Truth(same) -> {pass == True{} : Bool}) ->
  {Bool.pick(Nat,Bool.and(pass,same),kind,1n) == Bool.pick(Nat,same,kind,1n) : Nat}:
  match pass same:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}:
      %necessary(Unit{}) : {Bool.pick(Nat,False{},kind,1n) == Bool.pick(Nat,_,kind,1n) : Nat}
      {==}

def Lookup(~hash: List<&2,Nat> -> Nat, +key: List<&2,Nat>, +kind: Nat, +query: List<&2,Nat>) -> Type:
  {Bool.pick(Nat,Bool.and(filter(~hash,query,key),Q.equal(query,key)),kind,1n) ==
   Bool.pick(Nat,Q.equal(query,key),kind,1n) : Nat}

def checked(~hash: List<&2,Nat> -> Nat, +key: List<&2,Nat>, +kind: Nat, +query: List<&2,Nat>) ->
  Lookup(~hash,key,kind,query):
  decide(filter(~hash,query,key),Q.equal(query,key),kind,p => hit(~hash,query,key,p))
