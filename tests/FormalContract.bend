import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FormalCases.bend as X
import ./FormalComplete.bend as I
import ./FormalEntry.bend as E
import ./FormalGuard.bend as T
import ./FormalLocal.bend as Local
import ./FormalRepeat.bend as R
import ./Goose.bend as G
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SymbolThreshold.bend as H

# Check concrete witnesses for all three branches against the actual
# JSON term. Keep the signed bit patterns symbolic in the kernel.
def witness(+xs: List<&2,List<&2,Nat>>,+v: Nat,
            example: (&e:Nat -> {e == v : Nat} & E.allowed(xs,0n,0n,e,B.value(B.expand(H.groups(),64n))))) ->
  (&e:Nat -> {e == v : Nat} & {G.eval(Q.entry(),C.inputs(xs,0n,0n,e),S.Exact{}) == S.bit(True{}) : S.Value}):
  (e,pair) = example
  (eq,ok) = pair
  +e = e
  (e,(eq,I.accepts(xs,0n,0n,e,ok)))

def direct(s: Nat,f: Nat) ->
  {G.eval(Q.entry(),C.inputs([],s,f,0n),S.Exact{}) == S.bit(True{}) : S.Value}:
  {==}

def local() ->
  (&e:Nat -> {e == Z.mask(64n) : Nat} &
    {G.eval(Q.entry(),C.inputs([],0n,0n,e),S.Exact{}) == S.bit(True{}) : S.Value}):
  witness([],Z.mask(64n),Local.here())

def zero() ->
  (&e:Nat -> {e == B.value(B.expand(H.groups(),64n)) : Nat} &
    {G.eval(Q.entry(),C.inputs([X.row(0n,1n,7n)],0n,0n,e),S.Exact{}) == S.bit(True{}) : S.Value}):
  witness([X.row(0n,1n,7n)],B.value(B.expand(H.groups(),64n)),R.zero())

def repeated() ->
  (&e:Nat -> {e == B.value(B.expand(R.prior(),64n)) : Nat} &
    {G.eval(Q.entry(),C.inputs([X.row(0n,0n,7n)],0n,0n,e),S.Exact{}) == S.bit(True{}) : S.Value}):
  witness([X.row(0n,0n,7n)],B.value(B.expand(R.prior(),64n)),R.repeated())

# Independently reduce the counted subexpression on small tables.
def several() -> {T.query(X.rows(),0n,S.word(2n)) == S.bit(True{}) : S.Value}:
  {==}

def invalid() -> {T.query(X.rows(),0n,S.word(3n)) == S.bit(False{}) : S.Value}:
  {==}

def excess() -> {T.query([X.row(0n,0n,7n)],0n,S.word(2n)) == S.bit(False{}) : S.Value}:
  {==}

def bad_function() -> {T.query([X.row(0n,0n,7n)],1n,S.word(0n)) == S.bit(False{}) : S.Value}:
  {==}

def bad_first() -> {T.query([X.row(1n,0n,7n)],0n,S.word(0n)) == S.bit(False{}) : S.Value}:
  {==}

def negative(+xs: List<&2,List<&2,Nat>>,+n: Nat,neg: {Z.high(63n,n) == True{} : Bool}) ->
  {T.test(S.Le{},S.word(n),S.table(xs)) == S.bit(False{}) : S.Value}:
  %Equal.sym(Bool,Z.high(63n,n),True{},neg) :
    {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},n,0n))),S.bit(Nat.is_le(n,S.rows(xs))),S.bit(False{})) ==
      S.bit(False{}) : S.Value}
  {==}
