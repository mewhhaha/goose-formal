import Base
import ./Bounds.bend as A
import ./Wasm.bend as W
import ./Semantics.bend as S

# The tests agree with the source's tests of the slice.
def flips(c: Cmp) -> {Cmp.is_gt(c) == Bool.not(Cmp.is_le(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def over(+a: Nat,+b: Nat) -> {W.greater(a,b) == Bool.not(Nat.is_le(a,b)) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ +i _: flips(Nat.cmp(1n+i,b))

def refused(+a: Nat,+s: Nat,+n: Nat,+u: Bool,+v: Bool,eu: {Nat.is_le(a,s) == u : Bool},ev: {Nat.is_le(s,n) == v : Bool}) ->
  {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(Bool.not(u),Bool.not(v)) : Bool}:
  %eu : {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(Bool.not(_),Bool.not(v)) : Bool}
  %ev : {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(Bool.not(Nat.is_le(a,s)),Bool.not(_)) : Bool}
  %over(a,s) : {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(_,Bool.not(Nat.is_le(s,n))) : Bool}
  %over(s,n) : {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(W.greater(a,s),_) : Bool}
  {==}

# An ordered difference is exact, and leads back to the end.
def exact(a: Nat,s: Nat,p: A.Truth(Nat.is_le(a,s))) -> {S.difference(64n,s,a) == Nat.sub(s,a) : Nat}:
  match a s:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+i 0n: match p:
    case 1n+i 1n+j: exact(i,j,p)

def back(a: Nat,s: Nat,p: A.Truth(Nat.is_le(a,s))) -> {Nat.add(a,S.difference(64n,s,a)) == s : Nat}:
  match a s:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+i 0n: match p:
    case 1n+ +i 1n+ +j: %back(i,j,p) : {1n+Nat.add(i,S.difference(64n,j,i)) == 1n+_ : Nat}
      {==}

def truth(+b: Bool,eq: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},eq) : A.Truth(_)
  Unit{}

# A returned byte slice is checked twice. Wasm first compares the
# endpoints, then checks the sum of the offset and the stored length.
def stored(+xs: List<&2,Nat>, +a: Nat, +d: Nat, +stop: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_le(stop,S.count(xs))), S.Good{S.View{a,d,xs}}, S.Fault{})

def extract(+xs: List<&2,Nat>, +a: Nat, +t: Nat, +bad: Bool) -> S.Value:
  +d = S.difference(64n,t,a)
  S.choose(S.bit(bad), S.Fault{}, stored(xs,a,d,Nat.add(a,d)))

def viewed(+xs: List<&2,Nat>, +a: Nat, +t: Nat, +u: Bool, +v: Bool) -> S.Value:
  S.within(v,S.within(u,S.Good{S.View{a,Nat.sub(t,a),xs}}))

def accepted(+xs: List<&2,Nat>, +a: Nat, +t: Nat, +u: Bool, +v: Bool,
             +left: {Nat.is_le(a,t) == u : Bool}, +right: {Nat.is_le(t,S.count(xs)) == v : Bool}) ->
  {extract(xs,a,t,Bool.or(Bool.not(u),Bool.not(v))) == viewed(xs,a,t,u,v) : S.Value}:
  match u v:
    case True{} True{}:
      %Equal.sym(Nat,Nat.add(a,S.difference(64n,t,a)),t,back(a,t,truth(Nat.is_le(a,t),left))) :
        {stored(xs,a,S.difference(64n,t,a),_) == viewed(xs,a,t,True{},True{}) : S.Value}
      %exact(a,t,truth(Nat.is_le(a,t),left)) :
        {stored(xs,a,S.difference(64n,t,a),t) == S.Good{S.View{a,_,xs}} : S.Value}
      %Equal.sym(Bool,Nat.is_le(t,S.count(xs)),True{},right) :
        {S.choose(S.bit(_),S.Good{S.View{a,S.difference(64n,t,a),xs}},S.Fault{}) == S.Good{S.View{a,S.difference(64n,t,a),xs}} : S.Value}
      {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def returned(+xs: List<&2,Nat>, +a: Nat, +t: Nat) ->
  {extract(xs,a,t,Bool.or(W.greater(a,t),W.greater(t,S.count(xs)))) ==
   viewed(xs,a,t,Nat.is_le(a,t),Nat.is_le(t,S.count(xs))) : S.Value}:
  +n = S.count(xs)
  +u = Nat.is_le(a,t)
  +v = Nat.is_le(t,n)
  %Equal.sym(Bool,Bool.or(W.greater(a,t),W.greater(t,n)),Bool.or(Bool.not(u),Bool.not(v)),
             refused(a,t,n,u,v,{==},{==})) :
    {extract(xs,a,t,_) == viewed(xs,a,t,u,v) : S.Value}
  accepted(xs,a,t,u,v,{==},{==})
