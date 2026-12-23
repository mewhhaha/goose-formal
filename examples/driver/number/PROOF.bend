import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Model.bend as Model
import ./DecimalScan.bend as D
import ./DecimalSource.bend as Source
import ./DecimalWhole.bend as Whole
import ./LAWS.bend as Laws
import ./Requires.bend as Requires
import ./Safety.bend as Safety

def start(+xs: List<&2,Nat>, +p: S.Policy) -> S.Value:
  +z = S.word(0n)
  D.close(p,S.word(S.count(xs)),D.trip(1n+S.count(xs),p,S.view(xs),z,z,z))

def frame(+xs: List<&2,Nat>) -> G.Env:
  +z = S.word(0n)
  G.Bind{5n,z,G.Bind{4n,z,G.Bind{3n,z,G.Bind{2n,S.view(xs),G.Bind{1n,z,C.inputs(xs)}}}}}

def evaluated(+xs: List<&2,Nat>, +p: S.Policy) -> {G.eval(C.tree(),C.inputs(xs),p) == start(xs,p) : S.Value}:
  %Source.raw(1n+S.count(xs),Source.Number{},frame(xs),p) :
    {G.eval(C.tree(),C.inputs(xs),p) == D.close(p,S.word(S.count(xs)),_) : S.Value}
  {==}

def model(+n: Nat, +xs: S.Value, +v: S.Value, +start: S.Value, +t: S.Value) ->
  {Model.trip1(n,xs,v,start,t) == D.trip(n,S.Exact{},xs,start,v,t) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      %model(k,xs,D.moved(p,v),start,D.grown(p,t,D.digit(p,xs,v))) :
        {Model.trip1(1n+k,xs,v,start,t) == D.step(p,xs,start,v,t,_) : S.Value}
      {==}

def modeled(+xs: List<&2,Nat>) -> {Model.run(xs) == start(xs,S.Exact{}) : S.Value}:
  +z = S.word(0n)
  %model(1n+S.count(xs),S.view(xs),z,z,z) : {Model.run(xs) == D.close(S.Exact{},S.word(S.count(xs)),_) : S.Value}
  {==}

def translation(+xs: List<&2,Nat>) -> {Model.run(xs) == G.eval(C.tree(),C.inputs(xs),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),S.Exact{}),start(xs,S.Exact{}),evaluated(xs,S.Exact{})) :
    {Model.run(xs) == _ : S.Value}
  modeled(xs)

def Laws.read_exactly(xs):
  %Equal.sym(S.Value,Model.run(xs),start(xs,S.Exact{}),modeled(xs)) : {_ == S.Good{Laws.expected(xs)} : S.Value}
  Whole.exact(xs)

def Safety.total(xs):
  (Laws.expected(xs),Laws.read_exactly(xs))

# The reader starts at zero, which its condition admits.
def guarded(+xs: List<&2,Nat>, +p: S.Policy) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(xs),p) == start(xs,p) : S.Value}:
  %Source.raw(1n+S.count(xs),Source.Number{},frame(xs),p) :
    {G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(xs),p) == D.close(p,S.word(S.count(xs)),_) : S.Value}
  {==}

def Safety.calls(xs):
  +p : S.Policy = S.Exact{}
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(xs),p),start(xs,p),G.eval(C.tree(),C.inputs(xs),p),
    guarded(xs,p),Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),p),start(xs,p),evaluated(xs,p)))
