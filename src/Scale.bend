import Base
import ./Semantics.bend as S
import ./SignedAddress.bend as A

# Powers of two from 2 through 256 use a shift. Every other
# non-unit stride is a product in the active address width.
def opcode(shift: Bool,+wide: Bool) -> Nat:
  Bool.pick(Nat,shift,Bool.pick(Nat,wide,134n,116n),Bool.pick(Nat,wide,126n,108n))

def pair(+x: Nat,shift: Bool,+wide: Bool) -> List<&2,Nat>:
  S.append(A.bytes(x,wide),opcode(shift,wide))

def powers(n: Nat,+x: Nat,+k: Nat,+power: Nat,+wide: Bool) -> List<&2,Nat>:
  match n:
    case 0n: pair(x,False{},wide)
    case 1n+i:
      Bool.pick(List<&2,Nat>,Nat.is_eq(x,power),pair(k,True{},wide),
        powers(i,x,1n+k,Nat.add(power,power),wide))

def bytes(+x: Nat,wide: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Nat.is_eq(x,1n),Nil{},powers(8n,x,1n,2n,wide))

def test(rev: Bool,x: Nat,k: Nat,yes: S.Value,no: S.Value) -> S.Value:
  match rev:
    case True{}: S.choose(S.bit(Nat.is_ne(x,k)),no,yes)
    case False{}: S.choose(S.bit(Nat.is_eq(x,k)),yes,no)

def Action() -> Type:
  @+xs:List<&2,Nat> -> @+wide:Bool -> @+h:Nat -> @+m:Nat -> @+x:Nat -> @+shift:Bool -> S.Value

def arms(~emit: Action(),+rev: Bool,n: Nat,+xs: List<&2,Nat>,+wide: Bool,+h: Nat,+m: Nat,
         +x: Nat,+k: Nat,+power: Nat) -> S.Value:
  match n:
    case 0n: emit(xs,wide,h,m,x,False{})
    case 1n+i:
      test(rev,x,power,emit(xs,wide,h,m,k,True{}),
        arms(~emit,rev,i,xs,wide,h,m,x,1n+k,Nat.add(power,power)))

def run(~emit: Action(),+rev: Bool,+xs: List<&2,Nat>,wide: Bool,h: Nat,m: Nat,+x: Nat) -> S.Value:
  test(rev,x,1n,S.buffer(xs),arms(~emit,rev,8n,xs,wide,h,m,x,1n,2n))

def result(xs: List<&2,Nat>,ds: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{xs,ds}}

def choose(+x: Nat,+k: Nat,+rev: Bool,+xs: List<&2,Nat>,+a: List<&2,Nat>,+b: List<&2,Nat>) ->
  {test(rev,x,k,result(xs,a),result(xs,b)) ==
   result(xs,Bool.pick(List<&2,Nat>,Nat.is_eq(x,k),a,b)) : S.Value}:
  match x k:
    case 0n 0n:
      match rev:
        case True{}: {==}
        case False{}: {==}
    case 0n 1n+j:
      match rev:
        case True{}: {==}
        case False{}: {==}
    case 1n+i 0n:
      match rev:
        case True{}: {==}
        case False{}: {==}
    case 1n+i 1n+j:
      match rev:
        case True{}: choose(i,j,True{},xs,a,b)
        case False{}: choose(i,j,False{},xs,a,b)

def joined(+rev: Bool,+x: Nat,+k: Nat,+xs: List<&2,Nat>,+a: List<&2,Nat>,+b: List<&2,Nat>,
           +yes: S.Value,+no: S.Value,first: {yes == result(xs,a) : S.Value},
           rest: {no == result(xs,b) : S.Value}) ->
  {test(rev,x,k,yes,no) == result(xs,Bool.pick(List<&2,Nat>,Nat.is_eq(x,k),a,b)) : S.Value}:
  +goal = result(xs,Bool.pick(List<&2,Nat>,Nat.is_eq(x,k),a,b))
  %Equal.sym(S.Value,yes,result(xs,a),first) : {test(rev,x,k,_,no) == goal : S.Value}
  %Equal.sym(S.Value,no,result(xs,b),rest) : {test(rev,x,k,result(xs,a),_) == goal : S.Value}
  choose(x,k,rev,xs,a,b)

def Correct(~emit: Action()) -> Type:
  @+xs:List<&2,Nat> -> @+wide:Bool -> @+h:Nat -> @+m:Nat -> @+v:Nat -> @+shift:Bool ->
  {emit(xs,wide,h,m,v,shift) == result(xs,pair(v,shift,wide)) : S.Value}

def all(~emit: Action(),~ok: Correct(~emit),+rev: Bool,+n: Nat,+xs: List<&2,Nat>,
        +wide: Bool,+h: Nat,+m: Nat,+x: Nat,+k: Nat,+power: Nat) ->
  {arms(~emit,rev,n,xs,wide,h,m,x,k,power) == result(xs,powers(n,x,k,power,wide)) : S.Value}:
  match n:
    case 0n: ok(xs,wide,h,m,x,False{})
    case 1n++i:
      +p = Nat.add(power,power)
      +next : Nat = 1n+k
      joined(rev,x,power,xs,pair(k,True{},wide),powers(i,x,next,p,wide),
        emit(xs,wide,h,m,k,True{}),arms(~emit,rev,i,xs,wide,h,m,x,next,p),ok(xs,wide,h,m,k,True{}),
        all(~emit,~ok,rev,i,xs,wide,h,m,x,next,p))

def emitted(~emit: Action(),~ok: Correct(~emit),+rev: Bool,+xs: List<&2,Nat>,
            +wide: Bool,+h: Nat,+m: Nat,+x: Nat) ->
  {run(~emit,rev,xs,wide,h,m,x) == result(xs,bytes(x,wide)) : S.Value}:
  joined(rev,x,1n,xs,Nil{},powers(8n,x,1n,2n,wide),
    S.buffer(xs),arms(~emit,rev,8n,xs,wide,h,m,x,1n,2n),{==},all(~emit,~ok,rev,8n,xs,wide,h,m,x,1n,2n))
