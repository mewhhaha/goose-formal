import Base
import ./FlatScanCalls.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanRawBodies.bend as B
import ./FrameLinked.bend as L
import ./Semantics.bend as S
import ./TailCode.bend as U
import ./TailRule.bend as K
import ./Target.bend as T
import ./Wasm.bend as W

def installed(+d: Nat,+n: Nat,+k: L.Kit) -> C.Code:
  C.Bodies{L.image(k),U.storage(L.rest(k)),U.region(L.rest(k)),L.linked(d,n,k)}

def nested(+d: Nat,+n: Nat,c: W.Code) -> W.Code:
  W.layered(c,[T.cc_frame_size_index()],T.queries(),d,1n+n)

def pair(+d: Nat,+n: Nat,h: W.Code,f: W.Code) -> W.Code:
  W.descend_pair(d,1n+n,T.cc_frame_size_index(),T.cc_root_component_size_index(),h,f)

def quoted(+d: Nat,+n: Nat) -> W.Code:
  pair(d,n,nested(d,n,T.cc_root_component_size_body()),nested(d,n,T.cc_frame_size_body()))

# The frame and root-component searches share the original depth and
# visit budgets. At this call site the quoted helper is a callee.
def resolved(+d: Nat,+n: Nat) ->
  {quoted(d,n) == L.linked(d,n,L.kit(d,n)) : W.Code}:
  +k = L.kit(d,n)
  +h = nested(d,n,T.cc_root_component_size_body())
  +f = nested(d,n,T.cc_frame_size_body())
  %Equal.sym(W.Code,h,L.help(k),L.helped(d,n)) :
    {pair(d,n,_,f) == L.linked(d,n,k) : W.Code}
  %Equal.sym(W.Code,f,L.open(k),L.opened(d,n)) :
    {pair(d,n,L.help(k),_) == L.linked(d,n,k) : W.Code}
  {==}

def linked(+d: Nat,+n: Nat,child: W.Code) -> C.Code:
  +v : Nat = 1n+n
  C.Bodies{W.layered(T.callee2798(),[],T.queries(),d,v),
    B.recurse(T.target2834(),d,v,T.callee2834()),B.recurse(T.target2815(),d,v,T.callee2815()),child}

def agree(+d: Nat,+n: Nat) ->
  {linked(d,n,quoted(d,n)) == installed(d,n,L.kit(d,n)) : C.Code}:
  +k = L.kit(d,n)
  %Equal.sym(W.Code,quoted(d,n),L.linked(d,n,k),resolved(d,n)) :
    {linked(d,n,_) == installed(d,n,k) : C.Code}
  {==}

def supply(+d: Nat,+n: Nat,+target: W.Immediate,helper: W.Immediate,
           query: W.Code,other: W.Code,+ids: List<&2,W.Immediate>) -> W.Code:
  +v : Nat = 1n+n
  W.descend_pair(d,v,target,helper,W.layered(other,[target],ids,d,v),W.layered(query,[target],ids,d,v))

def project(+xs: K.Rows(),+ys: K.Rows(),+target: W.Immediate,+helper: W.Immediate,
            +query: W.Code,+other: W.Code,+ids: List<&2,W.Immediate>) ->
  {E.pair(xs,ys,target,helper,query,other,ids) ==
   supply(1n+S.rows(ys),S.rows(xs),target,helper,query,other,ids) : W.Code}:
  {==}

def identify(+d: Nat,+n: Nat) ->
  {supply(d,n,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries()) == quoted(d,n) : W.Code}:
  {==}

# Compare the two quoted indices before specializing the recursive
# depth. Unfolding every child at a concrete successor is unnecessary.
def attach(+d: Nat,+n: Nat,+c: W.Code,
           same: {c == supply(d,n,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries()) : W.Code}) ->
  {linked(d,n,c) == installed(d,n,L.kit(d,n)) : C.Code}:
  +p = supply(d,n,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())
  %Equal.sym(W.Code,c,p,same) :
    {linked(d,n,_) == installed(d,n,L.kit(d,n)) : C.Code}
  %Equal.sym(W.Code,p,quoted(d,n),identify(d,n)) :
    {linked(d,n,_) == installed(d,n,L.kit(d,n)) : C.Code}
  agree(d,n)

def map(+xs: K.Rows(),+ys: K.Rows(),+child: W.Code) ->
  {B.bodies(xs,ys,child) == linked(1n+S.rows(ys),S.rows(xs),child) : C.Code}:
  {==}

def actual(+xs: K.Rows(),+ys: K.Rows()) ->
  {B.bodies(xs,ys,E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())) ==
   installed(1n+S.rows(ys),S.rows(xs),L.kit(1n+S.rows(ys),S.rows(xs))) : C.Code}:
  +d : Nat = 1n+S.rows(ys)
  +n = S.rows(xs)
  +c = E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())
  Equal.trans(C.Code,B.bodies(xs,ys,c),linked(d,n,c),installed(d,n,L.kit(d,n)),
    map(xs,ys,c),attach(d,n,c,
      project(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())))
