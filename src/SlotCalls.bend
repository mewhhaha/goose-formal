import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Contracts.bend as E
import ./Capture.bend as C
import ./Requires.bend as R
import ./DownBound.bend as DB
import ./DownSweep.bend as DS
import ./ListLinks.bend as L
import ./SlotAppend.bend as A
import ./SlotSafety.bend as P
import ./SlotSource.bend as Src

# The caller with a test of the search's condition before its first read.
def tree() -> G.Expr:
  E.enforce(C.tree(),R.rules())

def checked(+xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat) -> S.Value:
  S.choose(DB.allowed(xs,n),DS.start(xs,n,x,S.Exact{}),S.Fault{})

def raw(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat) ->
  {G.eval(tree(),C.inputs(xs,n,key),S.Exact{}) == A.body(xs,n,S.bits64(key),checked(xs,n,S.bits64(key)),S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  +x = S.bits64(key)
  +r = A.record(S.table(xs),n)
  +e : G.Env = G.Bind{3n,S.word(x),G.Bind{2n,r,C.inputs(xs,n,key)}}
  +i = DS.step(S.word(n),p)
  %Src.search(1n+S.rows(xs),e,i,p) : {G.eval(tree(),C.inputs(xs,n,key),p) ==
    A.body(xs,n,x,S.choose(DB.allowed(xs,n),S.seq(i,_),S.Fault{}),p) : S.Value}
  %L.edit(xs,n,0n,x) : {G.eval(tree(),C.inputs(xs,n,key),p) ==
    A.guarded(A.negative(x),A.full(n),S.choose(DB.allowed(xs,n),S.seq(i,Src.eval(1n+S.rows(xs),e,i,p)),S.Fault{}),p,r,
      A.edited(S.update(S.choose(S.bit(A.spare(n,S.rows(xs))),_,S.table(A.appended(xs,x))),r,1n),p)) : S.Value}
  {==}

def reached(+xs: List<&2,List<&2,Nat>>, +n: Nat, +v: S.Value, +stay: S.Value, +go: S.Value, fits: P.Fits(n,S.rows(xs))) ->
  {A.guarded(False{},False{},S.choose(DB.allowed(xs,n),v,S.Fault{}),S.Exact{},stay,go) == A.guarded(False{},False{},v,S.Exact{},stay,go) : S.Value}:
  (clear,rest) = fits
  (top,le) = rest
  %Equal.sym(S.Value,DB.allowed(xs,n),S.bit(True{}),P.legal(n,n,xs,{==},clear,le)) :
    {A.guarded(False{},False{},S.choose(_,v,S.Fault{}),S.Exact{},stay,go) == A.guarded(False{},False{},v,S.Exact{},stay,go) : S.Value}
  {==}

# The search runs only for a valid key and a set that is not full. The
# entry condition then bounds the count, which allows the first read.
def decide(+a: Bool, +b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +v: S.Value, +stay: S.Value, +go: S.Value,
           ok: {S.choose(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(True{}),P.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {A.guarded(a,b,S.choose(DB.allowed(xs,n),v,S.Fault{}),S.Exact{},stay,go) == A.guarded(a,b,v,S.Exact{},stay,go) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: reached(xs,n,v,stay,go,P.fits(n,S.rows(xs),ok))

def calls(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, ok: {P.entry(n,S.rows(xs),S.bits64(key)) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(),C.inputs(xs,n,key),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,n,key),S.Exact{}) : S.Value}:
  +x = S.bits64(key)
  +old = A.record(S.table(xs),n)
  +t = A.store(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),S.replaced(xs,n,0n,x),A.appended(xs,x))
  +v = DS.start(xs,n,x,S.Exact{})
  Equal.trans(S.Value,G.eval(tree(),C.inputs(xs,n,key),S.Exact{}),A.body(xs,n,x,checked(xs,n,x),S.Exact{}),G.eval(C.tree(),C.inputs(xs,n,key),S.Exact{}),
    raw(xs,n,key),
    %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,n,key),S.Exact{}),A.body(xs,n,x,v,S.Exact{}),Src.raw(xs,n,key,S.Exact{})) :
      {A.body(xs,n,x,checked(xs,n,x),S.Exact{}) == _ : S.Value}
    decide(A.negative(x),A.full(n),xs,n,v,old,A.edited(S.update(t,old,1n),S.Exact{}),ok))
