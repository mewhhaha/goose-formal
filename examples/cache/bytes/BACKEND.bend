import Base
import ./CacheInline.bend as I
import ./Capture.bend as C
import ./Goose.bend as G
import ./PROOF.bend as User
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SpongeCode.bend as O
import ./SpongeEntire.bend as Y
import ./SpongeReply.bend as Reply
import ./SpongeRun.bend as R
import ./SpongeStart.bend as Q
import ./SpongeText.bend as T
import ./Target.bend as Target
import ./Wasm.bend as W

# The compiled function is one block. Keep its body as a variable while
# the frame around it is opened.
def shell() -> {W.Block{O.back(0n,O.root()),W.End{}} == Target.code() : W.Code}:
  {==}

def spanned(+code: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +m: Nat) ->
  {W.span(code,Target.inputs(a,b,c,d,k,xs,ptr,r),m,1n) ==
    W.observe(W.limited_in(code,Q.at0(a,b,c,d,k,xs,ptr,r),m,1n+S.count(xs),W.allowance(code))) : S.Value}:
  {==}

def opened(+body: W.Code, +ls: W.Locals, +st: W.State, +m: Nat, +l: Nat, +u: Nat) ->
  {W.observe(W.limited_in(W.Block{body,W.End{}},W.Run{ls,W.EmptyStack{},st},m,l,u)) ==
    W.observe(W.leave(W.limited_in(body,W.Run{ls,W.EmptyStack{},st},m,l,u))) : S.Value}:
  +inside = W.leave(W.limited_in(body,W.Run{ls,W.EmptyStack{},st},m,l,u))
  %F.end_limit(inside,m,u,l) :
    {W.observe(W.limited_in(W.Block{body,W.End{}},W.Run{ls,W.EmptyStack{},st},m,l,u)) == W.observe(_) : S.Value}
  {==}

def machine(+code: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +m: Nat, +u: Nat,
            shape: {W.Block{O.back(0n,O.root()),W.End{}} == code : W.Code}) ->
  {W.observe(W.limited_in(code,Q.at0(a,b,c,d,k,xs,ptr,r),m,1n+S.count(xs),u)) ==
    R.whole(1n+S.count(xs),S.Modulo{m},xs,T.Lanes{a,b,c,d,k}) : S.Value}:
  +l : Nat = 1n+S.count(xs)
  +start = Q.at0(a,b,c,d,k,xs,ptr,r)
  +out = R.whole(1n+S.count(xs),S.Modulo{m},xs,T.Lanes{a,b,c,d,k})
  %shape : {W.observe(W.limited_in(_,start,m,l,u)) == out : S.Value}
  Equal.trans(S.Value,W.observe(W.limited_in(W.Block{O.back(0n,O.root()),W.End{}},start,m,l,u)),
    W.observe(W.leave(W.limited_in(O.back(0n,O.root()),start,m,l,u))),out,
    opened(O.back(0n,O.root()),Q.locals0(a,b,c,d,k,xs,ptr,r),O.editing(a,b,c,d,k),m,l,u),
    Y.whole(Reply.Alone{},a,b,c,d,k,xs,ptr,r,m,1n+S.count(xs),u))

def Target.execution(a,b,c,d,k,xs,ptr,r,m):
  +a = a
  +b = b
  +c = c
  +d = d
  +k = k
  +xs = xs
  +ptr = ptr
  +r = r
  +m = m
  +code = Target.code()
  +u = W.allowance(code)
  +spanning = W.span(code,Target.inputs(a,b,c,d,k,xs,ptr,r),m,1n)
  +running = W.observe(W.limited_in(code,Q.at0(a,b,c,d,k,xs,ptr,r),m,1n+S.count(xs),u))
  +out = R.whole(1n+S.count(xs),S.Modulo{m},xs,T.Lanes{a,b,c,d,k})
  +source = G.eval(C.tree(),C.inputs(a,b,c,d,k,xs),S.Modulo{m})
  Equal.trans(S.Value,spanning,running,source,spanned(code,a,b,c,d,k,xs,ptr,r,m),
    Equal.trans(S.Value,running,out,source,machine(code,a,b,c,d,k,xs,ptr,r,m,u,shell()),
      Equal.sym(S.Value,source,out,User.tree(a,b,c,d,k,xs,S.Modulo{m}))))
