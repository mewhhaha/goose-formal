import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./BINDINGS.bend as B
import ./IntervalSource.bend as Q
import ./EffectSpec.bend as E
import ./EffectAnswer.bend as Source
import ./EffectCode.bend as K
import ./EffectFrame.bend as P
import ./EffectWasm.bend as X

def bare(+code: W.Code, +c: P.Tables, +place: Nat, +frame: Nat, +m: Nat, +outer: Nat, +inner: Nat, +ids: List<&2,W.Immediate>) ->
  {W.observe(W.nested_exec(W.budgeted(code,outer,inner,ids),P.run(X.params(c,place,frame)),m)) ==
   W.observe(W.nested_exec(W.budgeted(code,outer,inner,ids),W.Run{X.params(c,place,frame),W.EmptyStack{},W.prepare(X.params(c,place,frame),W.initial(W.get(X.params(c,place,frame),0n)))},m)) : S.Value}:
  match c:
    case P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}: {==}

# The function starts on an empty stack. Its code stays a name, so that
# neither side runs it.
def started(+code: W.Code, +c: P.Tables, +place: Nat, +frame: Nat, +m: Nat, +outer: Nat, +inner: Nat, +ids: List<&2,W.Immediate>,
            small: {W.scratch() == W.allowance(code) : Nat}) ->
  {W.observe(W.nested_exec(W.budgeted(code,outer,inner,ids),P.run(X.params(c,place,frame)),m)) == W.nested_loops(code,X.params(c,place,frame),m,outer,inner,ids) : S.Value}:
  %small : {W.observe(W.nested_exec(W.budgeted(code,outer,inner,ids),P.run(X.params(c,place,frame)),m)) ==
    W.observe(W.nested_within(W.budgeted(code,outer,inner,ids),W.Run{X.params(c,place,frame),W.EmptyStack{},W.prepare(X.params(c,place,frame),W.initial(W.get(X.params(c,place,frame),0n)))},m,_)) : S.Value}
  bare(code,c,place,frame,m,outer,inner,ids)

# Two spellings of the same linked code give the same answer.
def relinked(+code: W.Code, +a: W.Code, +c: P.Tables, +place: Nat, +frame: Nat, +m: Nat, +outer: Nat, +inner: Nat, +ids: List<&2,W.Immediate>, +answer: S.Value,
             small: {W.scratch() == W.allowance(code) : Nat}, same: {a == W.budgeted(code,outer,inner,ids) : W.Code}, ok: {W.observe(W.nested_exec(a,P.run(X.params(c,place,frame)),m)) == answer : S.Value}) ->
  {W.nested_loops(code,X.params(c,place,frame),m,outer,inner,ids) == answer : S.Value}:
  %started(code,c,place,frame,m,outer,inner,ids,small) : {_ == answer : S.Value}
  %same : {W.observe(W.nested_exec(_,P.run(X.params(c,place,frame)),m)) == answer : S.Value}
  ok

# The visits of the search stay a name, since the literal would be unrolled.
def rounds(+n: Nat, +same: {65n == n : Nat}, +c: P.Tables, +place: Nat, +frame: Nat, +m: Nat, +outer: Nat, +inner: Nat) ->
  {W.nested_loops(T.code(),X.params(c,place,frame),m,outer,inner,K.ids()) ==
   E.value(E.walk(outer,inner,n,S.Modulo{m},P.roots(c),P.sets(c),P.alternatives(c),P.cells(c),P.frames(c),place,frame)) : S.Value}:
  relinked(T.code(),X.code(outer,inner,W.budgeted(B.quote(),n,0n,[])),c,place,frame,m,outer,inner,K.ids(),
    E.value(E.walk(outer,inner,n,S.Modulo{m},P.roots(c),P.sets(c),P.alternatives(c),P.cells(c),P.frames(c),place,frame)),
    {==},K.linked(outer,inner,n,same),X.answers(outer,inner,n,c,place,frame,m))

# The statement of the goal, with the visits of both loops still names.
def named(+n: Nat, +same: {65n == n : Nat}, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
          +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat, +r: Nat, +d0: Nat, +d1: Nat, +d2: Nat, +d3: Nat, +d4: Nat, +m: Nat, +outer: Nat, +inner: Nat, +answer: S.Value,
          source: {answer == E.value(E.walk(outer,inner,n,S.Modulo{m},roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame))) : S.Value}) ->
  {W.nested_loops(T.code(),T.inputs(roots,sets,xs,cs,frames,place,frame,r,d0,d1,d2,d3,d4),m,outer,inner,[W.Groups{75n,8n}]) == answer : S.Value}:
  %Equal.sym(S.Value,answer,E.value(E.walk(outer,inner,n,S.Modulo{m},roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame))),source) :
    {W.nested_loops(T.code(),T.inputs(roots,sets,xs,cs,frames,place,frame,r,d0,d1,d2,d3,d4),m,outer,inner,[W.Groups{75n,8n}]) == _ : S.Value}
  rounds(n,same,P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames},S.bits64(place),S.bits64(frame),m,outer,inner)

# The specification names its walk. The two are compared on their own, so
# that the source tree stays closed.
def opened(+roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>,
           +place: Nat, +frame: Nat, +p: S.Policy) ->
  {E.value(E.result(p,roots,sets,xs,cs,frames,place,frame)) ==
   E.value(E.walk(1n+S.rows(xs),1n+S.rows(cs),S.paced(S.rows(xs),65n),p,roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame))) : S.Value}:
  {==}

def T.execution(roots,sets,xs,cs,frames,place,frame,r,d0,d1,d2,d3,d4,m):
  +roots = roots
  +sets = sets
  +xs = xs
  +cs = cs
  +frames = frames
  +place = place
  +frame = frame
  +m = m
  +n = S.paced(S.rows(xs),65n)
  named(n,Equal.sym(Nat,n,65n,Q.paced(S.rows(xs),65n)),roots,sets,xs,cs,frames,place,frame,r,d0,d1,d2,d3,d4,m,1n+S.rows(xs),1n+S.rows(cs),
    G.eval(C.tree(),C.inputs(roots,sets,xs,cs,frames,place,frame),S.Modulo{m}),
    Equal.trans(S.Value,G.eval(C.tree(),C.inputs(roots,sets,xs,cs,frames,place,frame),S.Modulo{m}),E.value(E.result(S.Modulo{m},roots,sets,xs,cs,frames,place,frame)),
      E.value(E.walk(1n+S.rows(xs),1n+S.rows(cs),n,S.Modulo{m},roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame))),
      Source.source(roots,sets,xs,cs,frames,place,frame,S.Modulo{m}),opened(roots,sets,xs,cs,frames,place,frame,S.Modulo{m})))
