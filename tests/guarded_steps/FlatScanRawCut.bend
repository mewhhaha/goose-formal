import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanTarget.bend as Q
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def links(+a: R.ABI,+xs: K.Rows(),ls: W.Locals) -> W.Locals:
  +rows = P.links(a,xs)
  W.SetAt{11n,rows,W.SetAt{9n,W.Header{R.addr(a,2n),rows},ls}}

def front() -> W.Code:
  A.take(16n,A.after(5n,Q.ops(W.End{},W.End{},W.End{},W.End{})),W.End{})

def shape(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code) ->
  {A.take(17n,A.after(4n,Q.ops(im,fx,wd,fr)),W.End{}) == W.Step{W.Get{0n},front()} : W.Code}:
  {==}

def loaded(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(front(),W.push(P.owner(a,xs),ls,W.EmptyStack{},R.state(ys)),m,n)) ==
   R.start(links(a,xs,ls),ys) : W.Flow}:
  {==}

def read(+c: W.Code,+ls: W.Locals,+ys: K.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+f: W.Flow,
         owner: {W.get(ls,0n) == p : W.Slot},
         ran: {F.path(W.limited(c,W.push(p,ls,W.EmptyStack{},R.state(ys)),m,n)) == f : W.Flow}) ->
  {F.path(W.limited(W.Step{W.Get{0n},c},R.start(ls,ys),m,n)) == f : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {F.path(W.limited(c,W.push(_,ls,W.EmptyStack{},R.state(ys)),m,n)) == f : W.Flow}
  ran

def header(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
           +ls: W.Locals,+m: Nat,+n: Nat,owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(A.take(17n,A.after(4n,Q.ops(im,fx,wd,fr)),W.End{}),R.start(ls,ys),m,n)) ==
   R.start(links(a,xs,ls),ys) : W.Flow}:
  +c = Q.ops(im,fx,wd,fr)
  +out = R.start(links(a,xs,ls),ys)
  %Equal.sym(W.Code,A.take(17n,A.after(4n,c),W.End{}),W.Step{W.Get{0n},front()},shape(im,fx,wd,fr)) :
    {F.path(W.limited(_,R.start(ls,ys),m,n)) == out : W.Flow}
  read(front(),ls,ys,m,n,P.owner(a,xs),out,owner,loaded(a,xs,ys,ls,m,n))
