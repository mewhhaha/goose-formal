import Base
import ./PathBound.bend as B
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./LAWS.bend as A
import ./Links.bend as L
import ./Model.bend as Model
import ./PathComplete.bend as D
import ./PathLoop.bend as U
import ./Refine.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def root(fs: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, frame: Nat) -> S.Value:
  S.put(9n,S.table(fs),S.put(13n,S.table(xs),S.put(140n,S.word(frame),S.blank())))

def seed(+fs: List<&2,List<&2,Nat>>, +frame: Nat) -> S.Value:
  S.within(Nat.is_lt(frame,S.rows(fs)),S.word(A.first(fs,frame)))

def source(+fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +frame: Nat, +node: Nat,
           +p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(fs,xs,frame,node),p) == Model.run(fs,xs,frame,node) : S.Value}:
  +initial = seed(fs,frame)
  %U.translate(1n+S.rows(xs),T.inputs(fs,xs,frame,node),initial,p) :
    {G.eval(T.tree(),T.inputs(fs,xs,frame,node),p) == S.seq(initial,_) : S.Value}
  {==}

def translation(+fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +frame: Nat, +node: Nat) ->
  {Model.run(fs,xs,frame,node) == G.eval(T.tree(),T.inputs(fs,xs,frame,node),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(T.tree(),T.inputs(fs,xs,frame,node),S.Exact{}),
    Model.run(fs,xs,frame,node),source(fs,xs,frame,node,S.Exact{}))

def next(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  L.next(xs,1n,True{},i)

def spec(n: Nat, xs: List<&2,List<&2,Nat>>, node: Nat, i: Nat) -> S.Value:
  C.follow(n,xs,1n,True{},A.gate(node),i)

def test(b: Bool, +i: Nat, +x: S.Value, +y: S.Value, eq: {x == y : S.Value}) ->
  {S.choose(S.bit(b),x,S.word(i)) == Bool.pick(S.Value,b,y,S.word(i)) : S.Value}:
  match b:
    case True{}:
      eq
    case False{}:
      {==}

def compare(sign: Cmp, +inside: Bool, +x: Nat, +link: Nat, +node: Nat, +i: Nat, +v: S.Value,
            f: @+a:S.Value -> S.Value, ih: {f(S.word(S.link(True{},link))) == v : S.Value}) ->
  {S.choose(S.choose(S.bit(Cmp.is_ge(sign)),
      S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(x))),S.word(node)),S.bit(False{})),
    S.bind(S.widen32(S.within(inside,S.word(link))),f),S.word(i)) ==
   C.select(Cmp.is_lt(sign),inside,Nat.is_ne(S.link(True{},x),node),i,v) : S.Value}:
  match sign inside:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case GT{} False{}:
      {==}
    case EQ{} True{}:
      test(Nat.is_ne(S.link(True{},x),node),i,f(S.word(S.link(True{},link))),v,ih)
    case GT{} True{}:
      test(Nat.is_ne(S.link(True{},x),node),i,f(S.word(S.link(True{},link))),v,ih)

def connect(n: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +frame: Nat,
            +node: Nat, +i: Nat) ->
  {Model.walk(n,root(fs,xs,frame),S.word(node),S.word(i)) == spec(n,xs,node,i) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +row = S.row_at(xs,i)
      compare(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.cell(row,0n),S.cell(row,1n),node,i,
        spec(k,xs,node,next(xs,i)),+v => Model.walk(k,root(fs,xs,frame),S.word(node),v),
        connect(k,fs,xs,frame,node,next(xs,i)))

def begin(inside: Bool, +i: Nat, +v: S.Value, f: @+a:S.Value -> S.Value,
          eq: {f(S.word(i)) == v : S.Value}) ->
  {S.bind(S.within(inside,S.word(i)),f) == S.within(inside,v) : S.Value}:
  match inside:
    case True{}:
      eq
    case False{}:
      {==}

def bounded(n: Nat, +fs: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, +frame: Nat, node: Nat) -> S.Value:
  S.within(Nat.is_lt(frame,S.rows(fs)),spec(n,xs,node,A.first(fs,frame)))

def result(fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, frame: Nat, node: Nat) -> S.Value:
  bounded(1n+S.rows(xs),fs,xs,frame,node)

def arbitrary(+n: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +frame: Nat, +node: Nat) ->
  {A.trial(n,fs,xs,frame,node) == bounded(n,fs,xs,frame,node) : S.Value}:
  +i = A.first(fs,frame)
  begin(Nat.is_lt(frame,S.rows(fs)),i,spec(n,xs,node,i),+v => Model.walk(n,root(fs,xs,frame),S.word(node),v),
    connect(n,fs,xs,frame,node,i))

def agree(+fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +frame: Nat, +node: Nat) ->
  {Model.run(fs,xs,frame,node) == result(fs,xs,frame,node) : S.Value}:
  arbitrary(1n+S.rows(xs),fs,xs,frame,node)

def cutoff(+n: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +frame: Nat, +node: Nat,
           +value: S.Value, eq: {value == bounded(n,fs,xs,frame,node) : S.Value}) ->
  B.Cutoff(S.rows(xs),n,value,Model.run(fs,xs,frame,node)):
  +i = A.first(fs,frame)
  B.transfer(S.rows(xs),n,value,Model.run(fs,xs,frame,node),bounded(n,fs,xs,frame,node),
    result(fs,xs,frame,node),eq,agree(fs,xs,frame,node),
    B.restrict(Nat.is_lt(frame,S.rows(fs)),S.rows(xs),n,spec(n,xs,node,i),spec(1n+S.rows(xs),xs,node,i),
      B.cutoff(n,xs,1n,True{},A.gate(node),i)))

def A.cutoff(n,fs,xs,frame,node):
  +fs = fs
  +xs = xs
  +n = n
  +frame = frame
  +node = node
  cutoff(n,fs,xs,frame,node,A.trial(n,fs,xs,frame,node),arbitrary(n,fs,xs,frame,node))

def Answer(+xs: List<&2,List<&2,Nat>>, i: Nat, node: Nat, v: S.Value) -> Type:
  C.Answer(1n+S.rows(xs),xs,1n,True{},A.gate(node),Nil{},i,v)

def checked(inside: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +node: Nat,
            ok: {S.within(inside,C.condition(xs,1n,True{},A.gate(node),i)) == S.bit(True{}) : S.Value}) ->
  Answer(xs,i,node,S.within(inside,spec(1n+S.rows(xs),xs,node,i))):
  match inside:
    case True{}:
      C.finite(xs,1n,True{},A.gate(node),i,ok)
    case False{}:
      Empty.absurd(Answer(xs,i,node,S.Fault{}),
        %Equal.sym(S.Value,S.Fault{},S.bit(True{}),ok) : R.Defined(_) Unit{})

def A.lookup(fs,xs,frame,node,ok):
  +fs = fs
  +xs = xs
  +frame = frame
  +node = node
  +i = A.first(fs,frame)
  %Equal.sym(S.Value,Model.run(fs,xs,frame,node),result(fs,xs,frame,node),agree(fs,xs,frame,node)) :
    Answer(xs,i,node,_)
  checked(Nat.is_lt(frame,S.rows(fs)),xs,i,node,ok)

def necessary(inside: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +node: Nat,
              ok: R.Defined(S.within(inside,spec(1n+S.rows(xs),xs,node,i)))) ->
  {S.within(inside,C.condition(xs,1n,True{},A.gate(node),i)) == S.bit(True{}) : S.Value}:
  match inside:
    case False{}:
      match ok:
    case True{}:
      D.necessary(xs,1n,True{},A.gate(node),i,ok)

def A.necessary(fs,xs,frame,node,ok):
  +fs = fs
  +xs = xs
  +frame = frame
  +node = node
  necessary(Nat.is_lt(frame,S.rows(fs)),xs,A.first(fs,frame),node,
    %agree(fs,xs,frame,node) : R.Defined(_) ok)

def total(xs: List<&2,List<&2,Nat>>, i: Nat, node: Nat, v: S.Value, result: Answer(xs,i,node,v)) ->
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value}):
  (ids,j,path,len,end) = result
  (S.Word{j},end)

def requires(inside: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +node: Nat) ->
  {S.search(S.within(inside,S.word(i)),S.word(node),S.table(xs),1n,True{},0n,True{}) ==
   S.within(inside,C.condition(xs,1n,True{},A.gate(node),i)) : S.Value}:
  match inside:
    case True{}:
      {==}
    case False{}:
      {==}

def Safety.total(fs,xs,frame,node,ok):
  +fs = fs
  +xs = xs
  +frame = frame
  +node = node
  +i = A.first(fs,frame)
  total(xs,i,node,Model.run(fs,xs,frame,node),A.lookup(fs,xs,frame,node,
    %requires(Nat.is_lt(frame,S.rows(fs)),xs,i,node) : {_ == S.bit(True{}) : S.Value} ok))

# The initial exit is zero. Its node matches before any link is taken.
def Safety.satisfiable():
  ([[]],[[0n]],0n,0n,{==})
