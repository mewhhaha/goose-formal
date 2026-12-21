import Base
import ./Bounds.bend as A
import ./FormalPath.bend as P
import ./FormalEntry.bend as E
import ./Semantics.bend as S

def row(first: Nat,next: Nat,symbol: Nat) -> List<&2,Nat>:
  [0n,0n,0n,0n,first,0n,next,0n,0n,0n,0n,symbol]

# No function or successor is required on either arithmetic return.
def direct(s: Nat,f: Nat,q: Nat) -> E.allowed([],s,f,0n,q):
  Unit{}

def zero() -> P.valid([row(0n,1n,7n)],0n,0n):
  (Unit{},(({==},Unit{}),({==},Unit{})))

def repeated() -> P.valid([row(0n,0n,7n)],0n,1n):
  (Unit{},(({==},Unit{}),(({==},Unit{}),({==},Unit{}))))

def unused() ->
  {P.run([row(0n,1n,7n)],0n,0n) == S.word(7n) : S.Value}:
  P.exact([row(0n,1n,7n)],0n,0n,Unit{},zero())

def one() ->
  {P.run([row(0n,0n,7n)],0n,1n) == S.word(7n) : S.Value}:
  P.exact([row(0n,0n,7n)],0n,1n,Unit{},repeated())

def bad_function(ok: P.valid([row(0n,0n,7n)],1n,0n)) -> Empty:
  (bound,rest) = ok
  (first,path) = rest
  (sign,invalid) = first
  invalid

def bad_first(ok: P.valid([row(1n,0n,7n)],0n,0n)) -> Empty:
  (bound,rest) = ok
  (first,path) = rest
  (sign,invalid) = path
  invalid

def reached(ok: P.valid([row(0n,1n,7n)],0n,1n)) -> Empty:
  (bound,rest) = ok
  (first,path) = rest
  (head,last) = path
  (sign,invalid) = last
  invalid

def exhausted(ok: P.valid([row(0n,0n,7n)],0n,2n)) -> Empty:
  (bound,rest) = ok
  bound

# 0 -> 2 -> 1. The next field of row 1 is outside the table.
def rows() -> List<&2,List<&2,Nat>>:
  [row(0n,2n,3n),row(0n,3n,8n),row(0n,1n,4n)]

def several() -> {P.run(rows(),0n,2n) == S.word(8n) : S.Value}:
  P.exact(rows(),0n,2n,Unit{},
    (Unit{},(({==},Unit{}),(({==},Unit{}),(({==},Unit{}),({==},Unit{}))))))

def one_more(ok: P.valid(rows(),0n,3n)) -> Empty:
  (bound,rest) = ok
  (first,path) = rest
  (a,steps) = path
  (b,tail) = steps
  (c,last) = tail
  (sign,invalid) = last
  invalid

def overflow(+s: Nat,+f: Nat,+e: Nat,+q: Nat,
             bad: {S.safe(S.Plus{},63n,s,E.offset(e)) == False{} : Bool},
             ok: E.premise(LT{},GT{},[],s,f,e,q)) -> Empty:
  %bad : A.Truth(_)
  %Equal.sym(Bool,S.safe(S.Plus{},63n,s,E.offset(e)),True{},ok) : A.Truth(_)
  Unit{}
