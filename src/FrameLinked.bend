import Base
import ./BINDINGS.bend as BND
import ./CodeSplit.bend as A
import ./FrameRule.bend as Q
import ./FrameText.bend as X
import ./Semantics.bend as S
import ./TailCode.bend as C
import ./TailLink.bend as TL
import ./CallCode.bend as CC
import ./Target.bend as T
import ./Wasm.bend as W

# The searches of the optimized body besides its own. Every proof about
# the body keeps them opaque and uses only their replies.
type Kit is Data:
  Linked{image: W.Code,tail: W.Code,rest: C.Kit}

def image(k: Kit) -> W.Code:
  match k:
    case Linked{c,_,_}: c

def tail(k: Kit) -> W.Code:
  match k:
    case Linked{_,c,_}: c

def rest(k: Kit) -> C.Kit:
  match k:
    case Linked{_,_,c}: c

def kit(+d: Nat,+n: Nat) -> Kit:
  Linked{CC.image(d,1n+n),C.linked(d,n,TL.kit(d,n)),TL.kit(d,n)}

def turn(g: Q.Group,child: W.Code,next: W.Code) -> W.Code:
  match g:
    case Q.Owner{}: X.owner_turn(X.helper(child),next)
    case Q.Record{}: X.record_turn(child,next)
    case Q.Items{}: X.item_turn(child,next)
    case Q.Payloads{}: X.variant_turn(child,next)

def main() -> W.Code:
  A.body(T.cc_frame_size_body())

def parts(+k: Kit,child: W.Code,owners: W.Code,records: W.Code,items: W.Code,variants: W.Code) -> X.Parts:
  X.Parts{image(k),C.run(rest(k)),tail(k),C.region(rest(k)),child,X.unwound(owners),X.unwound(records),X.unwound(items),X.unwound(variants)}

def whole(+k: Kit,child: W.Code,owners: W.Code,records: W.Code,items: W.Code,variants: W.Code) -> W.Code:
  A.swap(0n,T.cc_frame_size_body(),A.swap(4n,main(),X.search(parts(k,child,owners,records,items,variants))))

# The quoted search holds the helper at its call. If the helper is the
# checked function itself, its call is a back-reference without a body.
def seat(checked: Bool) -> W.Code:
  match checked:
    case True{}: W.exhausted()
    case False{}: X.helper(W.exhausted())

# The optimized bodies before linking: the search with its own loops. What
# stands at its calls to itself is a parameter.
def bare(+k: Kit,+e: W.Code) -> X.Parts:
  X.Parts{image(k),C.run(rest(k)),tail(k),C.region(rest(k)),e,X.cycle(X.owner_turn(seat(BND.helper_checked()),X.back())),X.cycle(X.record_turn(e,X.back())),
    X.cycle(X.item_turn(e,X.back())),X.cycle(X.variant_turn(e,X.back()))}

def search(+k: Kit,+e: W.Code) -> W.Code:
  A.swap(0n,T.cc_frame_size_body(),A.swap(4n,main(),X.search(bare(k,e))))

def open(+k: Kit) -> W.Code:
  search(k,W.End{})

# A checked helper quotes the search at its call. That copy is no query of
# its own, so its calls to itself trap. Linking replaces the whole copy.
def held(checked: Bool,+k: Kit) -> W.Code:
  match checked:
    case True{}: search(k,W.exhausted())
    case False{}: W.End{}

def help(+k: Kit) -> W.Code:
  X.helper(held(BND.helper_checked(),k))

def unrolled(+links: Nat,+g: Q.Group,+child: W.Code) -> W.Code:
  W.unroll(links,turn(g,child,X.back()))

def relink(+k: Kit,+links: Nat,+child: W.Code) ->
  {W.paired(open(k),T.cc_frame_size_index(),T.cc_root_component_size_index(),help(k),child,links) ==
   whole(k,child,unrolled(links,Q.Owner{},child),unrolled(links,Q.Record{},child),unrolled(links,Q.Items{},child),unrolled(links,Q.Payloads{},child)) : W.Code}:
  {==}

# One schedule gives the search below and all four loops. The search takes
# its child from the first visit, so both share a single budget.
type Stage is Data:
  Whole{}
  Direct{}
  Turns{group: Q.Group}

def build(+k: Kit,s: S.Schedule,t: Stage) -> W.Code:
  match s t:
    case S.Query{+fields} Whole{}:
      whole(k,build(k,fields,Direct{}),build(k,fields,Turns{Q.Owner{}}),build(k,fields,Turns{Q.Record{}}),build(k,fields,Turns{Q.Items{}}),build(k,fields,Turns{Q.Payloads{}}))
    case S.Visit{head,rest} Direct{}: build(k,head,Whole{})
    case S.Visit{+head,+rest} Turns{+g}: turn(g,build(k,head,Whole{}),X.onward(build(k,rest,Turns{g})))
    case _ _: W.exhausted()

def linked(depth: Nat,n: Nat,+k: Kit) -> W.Code:
  W.descend_pair(depth,1n+n,T.cc_frame_size_index(),T.cc_root_component_size_index(),help(k),open(k))

def rewound(+g: Q.Group,+c: W.Code,+next: W.Code) -> {W.rewind(turn(g,c,X.back()),next) == turn(g,c,X.onward(next)) : W.Code}:
  match g:
    case Q.Owner{}: {==}
    case Q.Record{}: {==}
    case Q.Items{}: {==}
    case Q.Payloads{}: {==}

def visits(n: Nat,+s: S.Schedule,+g: Q.Group,+k: Kit) -> {build(k,S.passes(n,s),Turns{g}) == unrolled(n,g,build(k,s,Whole{})) : W.Code}:
  match n:
    case 0n: {==}
    case 1n++n:
      +c = build(k,s,Whole{})
      +u = unrolled(n,g,c)
      %Equal.sym(W.Code,W.rewind(turn(g,c,X.back()),u),turn(g,c,X.onward(u)),rewound(g,c,u)) : {turn(g,c,X.onward(build(k,S.passes(n,s),Turns{g}))) == _ : W.Code}
      %visits(n,s,g,k) : {turn(g,c,X.onward(build(k,S.passes(n,s),Turns{g}))) == turn(g,c,X.onward(_)) : W.Code}
      {==}

def descent(depth: Nat,+n: Nat,+k: Kit) -> {build(k,S.schedule(depth,1n+n),Whole{}) == linked(depth,n,k) : W.Code}:
  match depth:
    case 0n: {==}
    case 1n++depth:
      +links : Nat = 1n+n
      +s = S.schedule(depth,links)
      +child = linked(depth,n,k)
      +c = build(k,s,Whole{})
      +p = S.passes(links,s)
      +a = build(k,p,Turns{Q.Owner{}})
      +b = build(k,p,Turns{Q.Record{}})
      +d = build(k,p,Turns{Q.Items{}})
      +e = build(k,p,Turns{Q.Payloads{}})
      %Equal.sym(W.Code,linked(1n+depth,n,k),whole(k,child,unrolled(links,Q.Owner{},child),unrolled(links,Q.Record{},child),unrolled(links,Q.Items{},child),unrolled(links,Q.Payloads{},child)),relink(k,links,child)) :
        {whole(k,c,a,b,d,e) == _ : W.Code}
      %descent(depth,n,k) :
        {whole(k,c,a,b,d,e) == whole(k,_,unrolled(links,Q.Owner{},_),unrolled(links,Q.Record{},_),unrolled(links,Q.Items{},_),unrolled(links,Q.Payloads{},_)) : W.Code}
      %visits(links,s,Q.Owner{},k) : {whole(k,c,a,b,d,e) == whole(k,c,_,unrolled(links,Q.Record{},c),unrolled(links,Q.Items{},c),unrolled(links,Q.Payloads{},c)) : W.Code}
      %visits(links,s,Q.Record{},k) : {whole(k,c,a,b,d,e) == whole(k,c,a,_,unrolled(links,Q.Items{},c),unrolled(links,Q.Payloads{},c)) : W.Code}
      %visits(links,s,Q.Items{},k) : {whole(k,c,a,b,d,e) == whole(k,c,a,b,_,unrolled(links,Q.Payloads{},c)) : W.Code}
      %visits(links,s,Q.Payloads{},k) : {whole(k,c,a,b,d,e) == whole(k,c,a,b,d,_) : W.Code}
      {==}

# The linker below both bodies.
def opened(+d: Nat,+n: Nat) ->
  {W.layered(T.cc_frame_size_body(),[T.cc_frame_size_index()],T.queries(),d,1n+n) == open(kit(d,n)) : W.Code}:
  {==}

def helped(+d: Nat,+n: Nat) ->
  {W.layered(T.cc_root_component_size_body(),[T.cc_frame_size_index()],T.queries(),d,1n+n) == help(kit(d,n)) : W.Code}:
  {==}
