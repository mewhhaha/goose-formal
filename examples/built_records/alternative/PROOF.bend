import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./RootKeys.bend as K
import ./LAWS.bend as L

# The returned record with the two checked casts left open.
def row(+bound: Nat, +flags: Nat, +root: S.Value, +from: S.Value, +target: Nat, +component: Nat) -> S.Value:
  S.put(0n,root,S.put(1n,from,S.put(2n,S.word(target),S.put(3n,S.word(bound),
  S.put(4n,S.literal32([127n,127n,127n,127n,15n]),S.put(5n,S.word(component),
  S.put(6n,L.bit(flags,1n),S.put(7n,L.bit(flags,2n),S.put(8n,L.bit(flags,4n),S.blank())))))))))

def cast(+x: Nat) -> S.Value:
  S.cast32(S.Exact{},S.word(x))

def shape(+bound: Nat, +flags: Nat, +root: Nat, +from: Nat, +target: Nat, +component: Nat) ->
  {M.run(bound,flags,root,from,target,component) == row(bound,flags,cast(root),cast(from),target,component) : S.Value}:
  {==}

def test(+bound: Nat, +flags: Nat, +root: Nat, +from: Nat, +target: Nat, +component: Nat) ->
  {G.eval(Req.entry(),C.inputs(bound,flags,root,from,target,component),S.Exact{}) ==
   S.choose(S.bit(K.fit(root)),S.bit(K.fit(from)),S.bit(False{})) : S.Value}:
  {==}

def separated(+a: Bool, +b: Bool, both: {a == True{} : Bool} & {S.bit(b) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  (first,second) = both
  (first,K.holds(b,second))

def fitting(+a: Bool, +b: Bool, ok: {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  separated(a,b,K.split(a,S.bit(b),ok))

def filled(+bound: Nat, +flags: Nat, +root: Nat, +from: Nat, +target: Nat, +component: Nat,
           fits: {K.fit(root) == True{} : Bool} & {K.fit(from) == True{} : Bool}) ->
  {row(bound,flags,cast(root),cast(from),target,component) == L.built(bound,flags,root,from,target,component) : S.Value}:
  (first,second) = fits
  %Equal.sym(S.Value,cast(root),L.cut(root),K.cast(root,first)) :
    {row(bound,flags,_,cast(from),target,component) == L.built(bound,flags,root,from,target,component) : S.Value}
  %Equal.sym(S.Value,cast(from),L.cut(from),K.cast(from,second)) :
    {row(bound,flags,L.cut(root),_,target,component) == L.built(bound,flags,root,from,target,component) : S.Value}
  {==}

def result(+bound: Nat, +flags: Nat, +root: Nat, +from: Nat, +target: Nat, +component: Nat,
           allowed: L.Allowed(bound,flags,root,from,target,component)) ->
  {M.run(bound,flags,root,from,target,component) == L.built(bound,flags,root,from,target,component) : S.Value}:
  %Equal.sym(S.Value,M.run(bound,flags,root,from,target,component),row(bound,flags,cast(root),cast(from),target,component),
    shape(bound,flags,root,from,target,component)) :
    {_ == L.built(bound,flags,root,from,target,component) : S.Value}
  filled(bound,flags,root,from,target,component,
    fitting(K.fit(root),K.fit(from),
      %test(bound,flags,root,from,target,component) : {_ == S.bit(True{}) : S.Value} allowed))

def L.alternative(bound,flags,root,from,target,component,allowed):
  +bound = bound
  +flags = flags
  +root = root
  +from = from
  +target = target
  +component = component
  result(bound,flags,root,from,target,component,allowed)

def answer(v: S.Value) -> S.Atom:
  match v:
    case S.Good{a}: a
    case S.Fault{}: S.Word{0n}

def Safety.total(bound,flags,root,from,target,component,allowed):
  +bound = bound
  +flags = flags
  +root = root
  +from = from
  +target = target
  +component = component
  (answer(L.built(bound,flags,root,from,target,component)),result(bound,flags,root,from,target,component,allowed))

def Safety.satisfiable():
  (0n,0n,0n,0n,0n,0n,{==})
