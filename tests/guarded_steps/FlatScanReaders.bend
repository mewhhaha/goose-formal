import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./SizeClass.bend as D
import ./Capture.bend as C
import ./TailRule.bend as T
import ./ImageTypeRule.bend as X
import ./FlatScanRule.bend as R

def nodes() -> T.Rows():
  [[0n,0n,0n,0n,1n,0n,0n,0n,0n,0n,0n],
   [0n,0n,0n,0n,0n,0n,2n,0n,0n,0n,1n],
   [0n,0n,0n,0n,0n,0n,3n,0n,0n,0n,2n],
   [0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n]]

def types(root: Nat,child: Nat,array: Nat) -> T.Rows():
  [[8n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,root,0n,0n],
   [7n,3n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n,0n,0n,0n],
   [3n,0n,0n,0n,0n,0n,0n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,2n,0n,1n,0n],
   [5n,2n,0n,0n,0n,0n,0n,0n,0n,array,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,3n,child,0n,0n]]

def mode() -> T.Mode:
  T.Plain{S.Exact{}}

# The first active field is a pooled reference. The image child changes
# the memo of type 3. A scalar follows and the bad final field breaks.
# These answers include every input row and both writes.
def answer(+kind: Nat,bits: Nat) -> S.Value:
  X.value(nodes(),X.Flagged{False{},types(66n,bits,kind)})

# Follow the non-padding reference branch of the captured field step.
# A shape change that fails to find the binding makes these laws fail.
def reference(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,_,rest}: reference(rest)
    case G.If{_,_,G.Let{_,_,G.If{_,arm,_}}}: arm
    case _: G.Abort{}

def scan(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}: scan(x)
    case G.If{_,_,rest}: scan(rest)
    case G.Let{_,G.Share{G.If{G.First{_},G.Block{x},_}},_}: scan(x)
    case G.Let{_,G.Share{G.Second{G.RankedTree{_,_,_,G.ShortFold{_,_,_,_,_,G.Share{x}}}}},_}: reference(x)
    case G.Let{_,_,rest}: scan(rest)
    case _: G.Abort{}

# These are the substitutions that G.descend performs inside RankedTree.
# The step receives the recursive approximations as parameters.
def branch(+d: Nat,+n: Nat,child: G.Expr) -> G.Expr:
  G.plug(G.resolve(scan(C.tree()),d,n),n,child)

def test(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,G.Share{x},_}: x
    case _: G.Abort{}

def consume(e: G.Expr,v: S.Value,env: G.Env,p: S.Policy) -> S.Value:
  match e:
    case G.Let{slot,G.Share{_},rest}: S.chain(v,+a => G.execute(rest,G.Bind{slot,a,env},p))
    case _: S.Fault{}

def split(+d: Nat,+n: Nat,+child: G.Expr,+env: G.Env,+p: S.Policy) ->
  {G.execute(branch(d,n,child),env,p) ==
   consume(branch(d,n,child),G.execute(test(branch(d,n,child)),env,p),env,p) : S.Value}:
  {==}

# The cursor is advanced before the guard. The two borrowed rows keep
# their indices at 33 and 34. The old receiver is in the outer scope.
def scope(base: G.Env,node: S.Value,row: S.Value,j: Nat,b: Bool,ok: Bool) -> G.Env:
  G.Bind{34n,row,G.Bind{30n,S.word(j),G.Bind{33n,node,
    G.Bind{32n,S.bit(ok),G.Bind{31n,S.bit(b),base}}}}}

def packed(stop: Bool,r: S.Atom,+j: Nat,b: Bool,ok: Bool) -> S.Value:
  S.Good{S.Pair{S.Pair{S.Bit{stop},S.Pair{r,S.Pair{S.Word{j},S.Pair{S.Bit{b},S.Bit{ok}}}}},S.Word{j}}}

def capture(d: Nat,n: Nat,child: G.Expr,base: G.Env,p: S.Policy,
            node: S.Value,row: S.Value,+j: Nat,b: Bool,+ok: Bool,+r: S.Atom) ->
  {consume(branch(d,n,child),S.Good{S.Pair{S.Bit{False{}},r}},scope(base,node,row,j,b,ok),p) ==
   packed(False{},r,j,True{},ok) : S.Value}:
  {==}

def failed(d: Nat,n: Nat,child: G.Expr,base: G.Env,p: S.Policy,
            node: S.Value,row: S.Value,+j: Nat,+b: Bool,ok: Bool,+r: S.Atom) ->
  {consume(branch(d,n,child),S.Good{S.Pair{S.Bit{True{}},r}},scope(base,node,row,j,b,ok),p) ==
   packed(True{},r,j,b,False{}) : S.Value}:
  {==}

def fault(d: Nat,n: Nat,child: G.Expr,env: G.Env,p: S.Policy) ->
  {consume(branch(d,n,child),S.Fault{},env,p) == S.Fault{} : S.Value}:
  {==}

def hit() ->
  {G.eval(C.tree(),C.inputs([],types(130n,8n,1n),0n),S.Exact{}) ==
   X.value([],X.Flagged{True{},types(130n,8n,1n)}) : S.Value}:
  {==}

def model(kind: Nat) -> S.Value:
  M.run(nodes(),types(2n,0n,kind),0n)

def lowering() -> {model(1n) == answer(1n,8n) : S.Value}:
  {==}

def rule() ->
  {X.value(nodes(),R.run(mode(),nodes(),types(2n,0n,1n),0n)) == answer(1n,8n) : S.Value}:
  {==}

# With a growing array, image and fixed storage both write false.
# The failing guard breaks immediately and must preserve both codes.
def stopped() -> {model(3n) == answer(3n,4100n) : S.Value}:
  {==}

def guard() ->
  {X.value(nodes(),R.run(mode(),nodes(),types(2n,0n,3n),0n)) == answer(3n,4100n) : S.Value}:
  {==}

# Check the updated receiver and both flags before the next field.
def moved() ->
  {M.move0(S.Good{D.record(nodes(),types(2n,0n,1n))},S.word(0n),S.word(1n),
     S.bit(False{}),S.bit(True{})) ==
   S.Good{S.Pair{S.Bit{True{}},S.Pair{D.record(nodes(),types(2n,8n,1n)),
     S.Pair{S.Word{2n},S.Pair{S.Bit{True{}},S.Bit{True{}}}}}}} : S.Value}:
  {==}
