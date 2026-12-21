import Base
import ./Bounds.bend as B
import ./DecimalLoop.bend as D
import ./Goose.bend as G
import ./Repeat.bend as I
import ./Residue.bend as R
import ./Semantics.bend as S

# An isolated expression in the existing semantics. Slots 0 and 1
# carry the mutable fixed-length buffer and the next byte index.
# Neither this test expression nor its slots are a compiler capture.
def body(limit: Nat,byte: Nat) -> G.Expr:
  store : G.Expr = G.StoreByte{G.Name{0n},G.Pair{G.Name{1n},G.Integer{byte}}}
  next : G.Expr = G.Endpoint{G.Integer{1n},G.Name{1n}}
  G.If{G.Binary{S.Lt{},G.Name{1n},G.Integer{limit}},
       G.Pair{store,next},G.Return{G.Name{0n}}}

def locals(i: Nat,xs: List<&2,Nat>,env: G.Env) -> G.Env:
  G.Bind{1n,S.word(i),G.Bind{0n,S.buffer(xs),env}}

def run(k: Nat,n: Nat,b: Nat,xs: List<&2,Nat>) -> S.Value:
  G.eval(G.Loop{k,0n,1n,body(n,b)},locals(0n,xs,G.EmptyEnv{}),S.Exact{})

# No premise on the byte being overwritten. The unvisited suffix
# stays intact and the zero prefix grows by exactly one.
def room(+i: Nat,+x: Nat,+xs: List<&2,Nat>) ->
  {Nat.is_lt(i,S.count(D.pad(i,x <> xs))) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+j: room(j,x,xs)

def replace(+i: Nat,+x: Nat,+xs: List<&2,Nat>) ->
  {S.replace_byte(D.pad(i,x <> xs),i,0n) == D.pad(1n+i,xs) : List<&2,Nat>}:
  match i:
    case 0n: {==}
    case 1n++j:
      %replace(j,x,xs) :
        {S.replace_byte(D.pad(1n+j,x <> xs),1n+j,0n) == 0n <> _ : List<&2,Nat>}
      {==}

def store(+i: Nat,+x: Nat,+xs: List<&2,Nat>) ->
  {D.write(S.buffer(D.pad(i,x <> xs)),i,S.word(0n)) == S.buffer(D.pad(1n+i,xs)) : S.Value}:
  %replace(i,x,xs) : {D.write(S.buffer(D.pad(i,x <> xs)),i,S.word(0n)) == S.buffer(_) : S.Value}
  %room(i,x,xs) :
    {D.write(S.buffer(D.pad(i,x <> xs)),i,S.word(0n)) ==
     S.within(_,S.buffer(S.replace_byte(D.pad(i,x <> xs),i,0n))) : S.Value}
  {==}

def step(+i: Nat,+x: Nat,+xs: List<&2,Nat>,env: G.Env,+n: Nat,
         lt: {Nat.is_lt(i,n) == True{} : Bool}) ->
  {G.execute(body(n,0n),locals(i,D.pad(i,x <> xs),env),S.Exact{}) ==
   S.pair(S.Buffer{D.pad(1n+i,xs),[]},S.Word{1n+i}) : S.Value}:
  %store(i,x,xs) :
    {G.execute(body(n,0n),locals(i,D.pad(i,x <> xs),env),S.Exact{}) ==
     S.apply(~S.pair,_,S.word(1n+i)) : S.Value}
  %lt :
    {G.execute(body(n,0n),locals(i,D.pad(i,x <> xs),env),S.Exact{}) ==
     S.choose(S.bit(_),S.apply(~S.pair,D.write(S.buffer(D.pad(i,x <> xs)),i,S.word(0n)),S.word(1n+i)),
              S.buffer(D.pad(i,x <> xs))) : S.Value}
  {==}

def copies(k: Nat) -> G.Expr:
  G.copies(k,0n,1n,body(20n,0n),G.Abort{})

def rest(k: Nat,env: G.Env,v: S.Value) -> S.Value:
  S.resume(v,+a => +b => G.execute(copies(k),G.Bind{1n,b,G.Bind{0n,a,env}},S.Exact{}))

def finish(+i: Nat,+env: G.Env,fit: {i == 20n : Nat}) ->
  {G.execute(copies(1n),locals(i,D.pad(i,[]),env),S.Exact{}) == S.buffer(I.data()) : S.Value}:
  %Equal.sym(Nat,i,20n,fit) :
    {G.execute(copies(1n),locals(_,D.pad(_,[]),env),S.Exact{}) == S.buffer(I.data()) : S.Value}
  {==}

# One visit for each remaining byte and one final guard. A continuing
# step supplies both live locals to the strictly smaller suffix.
def visits(+xs: List<&2,Nat>,+i: Nat,+env: G.Env,+fit: {Nat.add(i,S.count(xs)) == 20n : Nat}) ->
  {G.execute(copies(1n+S.count(xs)),locals(i,D.pad(i,xs),env),S.Exact{}) == S.buffer(I.data()) : S.Value}:
  match xs:
    case Nil{}:
      finish(i,env,%B.right_zero(i) : {_ == 20n : Nat}
        fit)
    case +x <> +ys:
      +more : {Nat.is_lt(i,20n) == True{} : Bool} =
        %fit : {Nat.is_lt(i,_) == True{} : Bool}
        R.more(i,S.count(ys))
      +here = locals(i,D.pad(i,x <> ys),env)
      %Equal.sym(S.Value,G.execute(body(20n,0n),here,S.Exact{}),
        S.pair(S.Buffer{D.pad(1n+i,ys),[]},S.Word{1n+i}),step(i,x,ys,env,20n,more)) :
        {rest(1n+S.count(ys),here,_) == S.buffer(I.data()) : S.Value}
      visits(ys,1n+i,here,
        %B.right_succ(i,S.count(ys)) : {_ == 20n : Nat}
        fit)

def initialize(+xs: List<&2,Nat>,+fit: {S.count(xs) == 20n : Nat}) ->
  {run(21n,I.size(),0n,xs) == S.buffer(S.zero_rows(20n)) : S.Value}:
  %fit : {run(1n+_,I.size(),0n,xs) == S.buffer(I.data()) : S.Value}
  visits(xs,0n,G.EmptyEnv{},fit)

# Fewer visits cannot silently accept the last backedge. A changed
# count of 19 leaves the last nonzero byte untouched. Index 20 faults
# at the store itself, independently of the remaining visit budget.
def controls() ->
  {run(20n,20n,0n,I.data()) == S.Fault{} : S.Value} &
  {run(21n,19n,0n,D.pad(19n,[7n])) == S.buffer(D.pad(19n,[7n])) : S.Value} &
  {G.execute(body(21n,0n),locals(20n,I.data(),G.EmptyEnv{}),S.Exact{}) == S.Fault{} : S.Value} &
  {run(21n,21n,0n,I.data()) == S.Fault{} : S.Value} &
  {run(21n,20n,1n,I.data()) ==
   S.buffer([1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n]) : S.Value}:
  ({==},({==},({==},({==},{==}))))
