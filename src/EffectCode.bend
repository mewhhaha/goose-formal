import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T
import ./BINDINGS.bend as B

# The search is called with the number of rounds in its source.
def ids() -> List<&2,W.Immediate>:
  [W.Groups{75n,8n}]

# W.budgeted with the body of the search behind a name. Its loops would
# otherwise be opened at every call.
def paced(c: W.Code, +outer: Nat, +inner: Nat, +search: W.Code) -> W.Code:
  match c:
    case W.End{}: W.End{}
    case W.Step{op,t}: W.Step{op,paced(t,outer,inner,search)}
    case W.Block{b,t}: W.Block{paced(b,outer,inner,search),paced(t,outer,inner,search)}
    case W.Loop{+b,t}:
      W.Block{Bool.pick(W.Code,W.single_edge(b,0n),W.unroll(outer,paced(b,inner,0n,search)),W.exhausted()),paced(t,outer,inner,search)}
    case W.Call{+i,k,+b,t}: W.Call{i,k,Bool.pick(W.Code,W.listed(i,ids()),search,b),paced(t,outer,inner,search)}
    case W.IfVoid{b,t}: W.IfVoid{paced(b,outer,inner,search),paced(t,outer,inner,search)}
    case W.IfElse{x,y,t}: W.IfElse{paced(x,outer,inner,search),paced(y,outer,inner,search),paced(t,outer,inner,search)}
    case W.If32{x,y,t}: W.If32{paced(x,outer,inner,search),paced(y,outer,inner,search),paced(t,outer,inner,search)}
    case W.If64{x,y,t}: W.If64{paced(x,outer,inner,search),paced(y,outer,inner,search),paced(t,outer,inner,search)}

# The function is one labelled block. The outer loop has its own block
# inside it, and the inner loop is inside the block for one alternative.
def main() -> W.Code:
  A.block(2n,T.code())

def turn() -> W.Code:
  A.body(A.block(35n,main()))

def choice() -> W.Code:
  A.block(41n,turn())

def step() -> W.Code:
  A.body(A.block(43n,choice()))

def query() -> W.Code:
  A.block(32n,step())

# W.budgeted with the rounds of the search as a parameter.
def spaced(c: W.Code, +outer: Nat, +inner: Nat, +n: Nat) -> W.Code:
  match c:
    case W.End{}: W.End{}
    case W.Step{op,t}: W.Step{op,spaced(t,outer,inner,n)}
    case W.Block{b,t}: W.Block{spaced(b,outer,inner,n),spaced(t,outer,inner,n)}
    case W.Loop{+b,t}:
      W.Block{Bool.pick(W.Code,W.single_edge(b,0n),W.unroll(outer,spaced(b,inner,0n,n)),W.exhausted()),spaced(t,outer,inner,n)}
    case W.Call{+i,k,+b,t}: W.Call{i,k,Bool.pick(W.Code,W.listed(i,ids()),W.budgeted(b,n,0n,ids()),b),spaced(t,outer,inner,n)}
    case W.IfVoid{b,t}: W.IfVoid{spaced(b,outer,inner,n),spaced(t,outer,inner,n)}
    case W.IfElse{x,y,t}: W.IfElse{spaced(x,outer,inner,n),spaced(y,outer,inner,n),spaced(t,outer,inner,n)}
    case W.If32{x,y,t}: W.If32{spaced(x,outer,inner,n),spaced(y,outer,inner,n),spaced(t,outer,inner,n)}
    case W.If64{x,y,t}: W.If64{spaced(x,outer,inner,n),spaced(y,outer,inner,n),spaced(t,outer,inner,n)}

def spacing(c: W.Code, +outer: Nat, +inner: Nat) -> {spaced(c,outer,inner,65n) == W.budgeted(c,outer,inner,ids()) : W.Code}:
  match c:
    case W.End{}: {==}
    case W.Step{+op,+t}:
      %spacing(t,outer,inner) : {spaced(W.Step{op,t},outer,inner,65n) == W.Step{op,_} : W.Code}
      {==}
    case W.Block{+b,+t}:
      %spacing(b,outer,inner) : {spaced(W.Block{b,t},outer,inner,65n) == W.Block{_,W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(t,outer,inner) : {spaced(W.Block{b,t},outer,inner,65n) == W.Block{spaced(b,outer,inner,65n),_} : W.Code}
      {==}
    case W.Call{+i,+k,+b,+t}:
      %spacing(t,outer,inner) : {spaced(W.Call{i,k,b,t},outer,inner,65n) == W.Call{i,k,Bool.pick(W.Code,W.listed(i,ids()),W.budgeted(b,65n,0n,ids()),b),_} : W.Code}
      {==}
    case W.IfVoid{+b,+t}:
      %spacing(b,outer,inner) : {spaced(W.IfVoid{b,t},outer,inner,65n) == W.IfVoid{_,W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(t,outer,inner) : {spaced(W.IfVoid{b,t},outer,inner,65n) == W.IfVoid{spaced(b,outer,inner,65n),_} : W.Code}
      {==}
    case W.IfElse{+x,+y,+t}:
      %spacing(x,outer,inner) : {spaced(W.IfElse{x,y,t},outer,inner,65n) == W.IfElse{_,W.budgeted(y,outer,inner,ids()),W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(y,outer,inner) : {spaced(W.IfElse{x,y,t},outer,inner,65n) == W.IfElse{spaced(x,outer,inner,65n),_,W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(t,outer,inner) : {spaced(W.IfElse{x,y,t},outer,inner,65n) == W.IfElse{spaced(x,outer,inner,65n),spaced(y,outer,inner,65n),_} : W.Code}
      {==}
    case W.If32{+x,+y,+t}:
      %spacing(x,outer,inner) : {spaced(W.If32{x,y,t},outer,inner,65n) == W.If32{_,W.budgeted(y,outer,inner,ids()),W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(y,outer,inner) : {spaced(W.If32{x,y,t},outer,inner,65n) == W.If32{spaced(x,outer,inner,65n),_,W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(t,outer,inner) : {spaced(W.If32{x,y,t},outer,inner,65n) == W.If32{spaced(x,outer,inner,65n),spaced(y,outer,inner,65n),_} : W.Code}
      {==}
    case W.If64{+x,+y,+t}:
      %spacing(x,outer,inner) : {spaced(W.If64{x,y,t},outer,inner,65n) == W.If64{_,W.budgeted(y,outer,inner,ids()),W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(y,outer,inner) : {spaced(W.If64{x,y,t},outer,inner,65n) == W.If64{spaced(x,outer,inner,65n),_,W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(t,outer,inner) : {spaced(W.If64{x,y,t},outer,inner,65n) == W.If64{spaced(x,outer,inner,65n),spaced(y,outer,inner,65n),_} : W.Code}
      {==}
    case W.Loop{+b,+t}:
      %spacing(b,inner,0n) : {spaced(W.Loop{b,t},outer,inner,65n) == W.Block{Bool.pick(W.Code,W.single_edge(b,0n),W.unroll(outer,_),W.exhausted()),W.budgeted(t,outer,inner,ids())} : W.Code}
      %spacing(t,outer,inner) : {spaced(W.Loop{b,t},outer,inner,65n) == W.Block{Bool.pick(W.Code,W.single_edge(b,0n),W.unroll(outer,spaced(b,inner,0n,65n)),W.exhausted()),_} : W.Code}
      {==}

# The search holds no call with that number itself.
def opened(+outer: Nat, +inner: Nat, +n: Nat) -> {paced(T.code(),outer,inner,W.budgeted(B.quote(),n,0n,[])) == spaced(T.code(),outer,inner,n) : W.Code}:
  {==}

def linked(+outer: Nat, +inner: Nat, +n: Nat, same: {65n == n : Nat}) -> {paced(T.code(),outer,inner,W.budgeted(B.quote(),n,0n,[])) == W.budgeted(T.code(),outer,inner,ids()) : W.Code}:
  %spacing(T.code(),outer,inner) : {paced(T.code(),outer,inner,W.budgeted(B.quote(),n,0n,[])) == _ : W.Code}
  %Equal.sym(Nat,65n,n,same) : {paced(T.code(),outer,inner,W.budgeted(B.quote(),n,0n,[])) == spaced(T.code(),outer,inner,_) : W.Code}
  opened(outer,inner,n)
