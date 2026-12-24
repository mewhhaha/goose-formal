import Base
import ./Bits.bend as B
import ./Bounds.bend as Bounds
import ./CacheFrame.bend as A
import ./CacheRound.bend as R
import ./CallPath.bend as Path
import ./HashFrame.bend as F
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./FieldReads.bend as N
import ./FieldViews.bend as V
import ./FieldTree.bend as K
import ./FieldWords.bend as M
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeCode.bend as O
import ./SpongeReply.bend as Reply
import ./SpongeStage.bend as Stage
import ./Target.bend as Target
import ./Wasm.bend as W

def start(e: M.Entry) -> W.Flow:
  +e = e
  F.flow(M.params(e),M.started(e))

def canon(e: M.Entry) -> List<&2,List<&2,Nat>>:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},h,i,r,p,d0,d1,d2,d3}: cs

def number(+e: M.Entry) -> Nat: L.wide(S.cell(S.row_at(canon(e),N.id(e)),0n))

# The field's number is read from its table before the hash starts.
def loaded(+e: M.Entry,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(37n,M.loading(),tail),start(e),m,l,u)) ==
   N.gate(Nat.cmp(N.id(e),S.rows(canon(e))),P.path(W.limited_in(tail,F.flow(M.ready(M.Numbered{},e,number(e)),M.started(e)),m,l,u))) : W.Flow}:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{a,b,c,d,k},i,r,p,d0,d1,d2,d3}: {==}

def addressed(+e: M.Entry,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(8n,M.marking(),tail),start(e),m,l,u)) ==
   P.path(W.limited_in(tail,F.flow(M.ready(M.Marked{},e,0n),M.started(e)),m,l,u)) : W.Flow}:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{a,b,c,d,k},i,r,p,d0,d1,d2,d3}: {==}

def ends() -> W.Code: W.Step{W.Br{1n},W.End{}}
def marked() -> W.Code: W.Block{M.content(M.Marked{}),ends()}
def numbered() -> W.Code: W.Block{M.content(M.Numbered{}),N.naming()}
def cut_marking() -> {O.front(8n,M.marking(),marked()) == M.marking() : W.Code}: {==}
def cut_loading() -> {O.front(37n,M.loading(),numbered()) == M.loading() : W.Code}: {==}
def cut_naming() -> {W.Block{N.found(),Reply.leaving()} == N.naming() : W.Code}: {==}
def whole() -> W.Code: W.Block{W.Block{W.Block{M.test(),M.marking()},M.loading()},W.End{}}
def same_code() -> {whole() == Target.code() : W.Code}: {==}

# One inlined hash word at the start of a block, and the code after it.
def worded(+p: M.Place,+e: M.Entry,+x: Nat,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(W.Block{M.content(p),tail},F.flow(M.ready(p,e,x),M.started(e)),m,l,u)) ==
   P.path(W.limited_in(tail,W.leave(F.done(M.site(p),M.owner(e),M.cells(e),M.started(e),M.item(p,x),M.ready(p,e,x))),m,l,u)) : W.Flow}:
  +from = F.flow(M.ready(p,e,x),M.started(e))
  +body = W.limited_in(M.content(p),from,m,l,u)
  +end = F.done(M.site(p),M.owner(e),M.cells(e),M.started(e),M.item(p,x),M.ready(p,e,x))
  Equal.trans(W.Flow,P.path(W.limited_in(W.Block{M.content(p),tail},from,m,l,u)),P.path(W.limited_in(tail,W.leave(body),m,l,u)),
    P.path(W.limited_in(tail,W.leave(end),m,l,u)),
    Stage.enter(M.content(p),tail,M.ready(p,e,x),N.state(M.started(e)),m,l,u),
    Stage.within(tail,body,end,m,l,u,M.stepped(p,e,x,M.started(e),m,l,u)))

# The values that the number's word leaves in the temporaries.
def temps(+x: Nat,h: H.State) -> N.Temps:
  match h:
    case H.Hash{+f,+g,+h,+v,+k}:
      +z = H.mix(v,H.Cell{x})
      +ab = S.sum(64n,f,g)
      +cd = S.sum(64n,h,z)
      +rb = R.rotate(g,13n,51n)
      +ra = R.rotate(ab,32n,32n)
      +rd = R.rotate(z,16n,48n)
      +b2 = B.exclusive(64n,rb,ab)
      +d2 = B.exclusive(64n,rd,cd)
      +ad = S.sum(64n,ra,d2)
      +cb = S.sum(64n,cd,b2)
      +qd = R.rotate(d2,21n,43n)
      +qb = R.rotate(b2,17n,47n)
      +qc = R.rotate(cb,32n,32n)
      N.Temps{z,H.mix(ad,H.Cell{x}),S.sum(64n,k,1n),ab,g,rb,b2,ab,ra,ra,cd,z,rd,d2,ad,d2,qd,B.exclusive(64n,qd,ad),cb,b2,qb,B.exclusive(64n,qb,cb),cb,qc,qc}

def after(+e: M.Entry) -> H.State: H.absorb(M.started(e),H.Cell{number(e)})

def kept(+e: M.Entry,+x: Nat,h: H.State) ->
  {F.done(M.site(M.Numbered{}),M.owner(e),M.cells(e),h,H.Cell{x},M.ready(M.Numbered{},e,x)) ==
   N.at(N.rest(e,x,temps(x,h)),H.absorb(h,H.Cell{x})) : W.Flow}:
  match h:
    case H.Hash{a,b,c,d,k}: {==}

def nested(+body: W.Code,+ls: W.Locals,h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Root{},W.limited_in(W.Block{body,Reply.leaving()},N.at(ls,h),m,l,u),m,l,u) ==
   V.view(V.Found{},W.limited_in(body,N.at(ls,h),m,l,u),m,l,u) : S.Value}:
  match h:
    case H.Hash{a,b,c,d,k}: {==}

# The path of a field inside the table.
def named(+e: M.Entry,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Root{},W.limited_in(M.loading(),start(e),m,l,u),m,l,u) ==
   S.within(Nat.is_lt(N.id(e),S.rows(canon(e))),K.value(e,number(e),after(e),m,l)) : S.Value}:
  +x = number(e)
  +c = Nat.cmp(N.id(e),S.rows(canon(e)))
  +out = K.value(e,x,after(e),m,l)
  +g = W.limited_in(numbered(),F.flow(M.ready(M.Numbered{},e,x),M.started(e)),m,l,u)
  +ls = N.rest(e,x,temps(x,M.started(e)))
  +f = W.limited_in(N.naming(),N.at(ls,after(e)),m,l,u)
  K.gated(V.Root{},W.limited_in(M.loading(),start(e),m,l,u),c,g,out,m,l,u,
    %cut_loading() : {P.path(W.limited_in(_,start(e),m,l,u)) == N.gate(c,P.path(g)) : W.Flow}
    loaded(e,numbered(),m,l,u),
    Equal.trans(S.Value,V.view(V.Root{},g,m,l,u),V.view(V.Root{},f,m,l,u),out,
      V.alike(V.Root{},g,f,m,l,u,
        %kept(e,x,M.started(e)) : {P.path(g) == P.path(W.limited_in(N.naming(),W.leave(_),m,l,u)) : W.Flow}
        worded(M.Numbered{},e,x,N.naming(),m,l,u)),
      %cut_naming() : {V.view(V.Root{},W.limited_in(_,N.at(ls,after(e)),m,l,u),m,l,u) == out : S.Value}
      Equal.trans(S.Value,V.view(V.Root{},W.limited_in(W.Block{N.found(),Reply.leaving()},N.at(ls,after(e)),m,l,u),m,l,u),
        V.view(V.Found{},W.limited_in(N.found(),N.at(ls,after(e)),m,l,u),m,l,u),out,
        nested(N.found(),ls,after(e),m,l,u),K.found(e,x,temps(x,M.started(e)),after(e),m,l,u))))

# The marker path leaves both blocks after its only word.
def outer(f: W.Flow,+m: Nat,+l: Nat,+u: Nat) -> S.Value:
  V.view(V.Root{},W.limited_in(M.loading(),W.leave(W.limited_in(M.marking(),W.leave(f),m,l,u)),m,l,u),m,l,u)

def around(+f: W.Flow,+g: W.Flow,+m: Nat,+l: Nat,+u: Nat,ok: {P.path(W.leave(f)) == P.path(W.leave(g)) : W.Flow}) ->
  {outer(f,m,l,u) == outer(g,m,l,u) : S.Value}:
  +x = W.limited_in(M.marking(),W.leave(f),m,l,u)
  +y = W.limited_in(M.marking(),W.leave(g),m,l,u)
  V.alike(V.Root{},W.limited_in(M.loading(),W.leave(x),m,l,u),W.limited_in(M.loading(),W.leave(y),m,l,u),m,l,u,
    Stage.within(M.loading(),x,y,m,l,u,Stage.next(M.marking(),W.leave(f),W.leave(g),m,l,u,ok)))

def leaves(+ls: W.Locals,h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Root{},W.limited_in(M.loading(),W.leave(W.limited_in(ends(),W.leave(N.at(ls,h)),m,l,u)),m,l,u),m,l,u) == S.Good{H.atom(h)} : S.Value}:
  match h:
    case H.Hash{a,b,c,d,k}: {==}

def absorbed(+e: M.Entry) -> H.State: H.absorb(M.started(e),H.Ones{})

def absent(+e: M.Entry,+m: Nat,+l: Nat,+u: Nat) -> {outer(start(e),m,l,u) == S.Good{H.atom(absorbed(e))} : S.Value}:
  +end = F.done(M.site(M.Marked{}),M.owner(e),M.cells(e),M.started(e),H.Ones{},M.ready(M.Marked{},e,0n))
  +from = F.flow(M.ready(M.Marked{},e,0n),M.started(e))
  +x = W.limited_in(M.marking(),start(e),m,l,u)
  +y = W.limited_in(ends(),W.leave(end),m,l,u)
  Equal.trans(S.Value,outer(start(e),m,l,u),V.view(V.Root{},W.limited_in(M.loading(),W.leave(y),m,l,u),m,l,u),S.Good{H.atom(absorbed(e))},
    V.alike(V.Root{},W.limited_in(M.loading(),W.leave(x),m,l,u),W.limited_in(M.loading(),W.leave(y),m,l,u),m,l,u,
      Stage.within(M.loading(),x,y,m,l,u,
        %cut_marking() : {P.path(W.limited_in(_,start(e),m,l,u)) == P.path(y) : W.Flow}
        Equal.trans(W.Flow,P.path(W.limited_in(O.front(8n,M.marking(),marked()),start(e),m,l,u)),P.path(W.limited_in(marked(),from,m,l,u)),P.path(y),
          addressed(e,marked(),m,l,u),worded(M.Marked{},e,0n,ends(),m,l,u)))),
    leaves(F.complete(M.site(M.Marked{}),M.owner(e),M.cells(e),M.started(e),H.Ones{},M.ready(M.Marked{},e,0n)),absorbed(e),m,l,u))

def left(n: Nat,+e: M.Entry) -> W.Flow: W.Jump{n,M.params(e),N.state(M.started(e))}

def crossed(+e: M.Entry,+m: Nat,+l: Nat,+u: Nat) ->
  {outer(left(1n,e),m,l,u) == V.view(V.Root{},W.limited_in(M.loading(),start(e),m,l,u),m,l,u) : S.Value}:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{a,b,c,d,k},i,r,p,d0,d1,d2,d3}: {==}

# The signed range test selects the marker or the table.
def routed(lo: Cmp,hi: Cmp,+e: M.Entry) -> W.Flow:
  W.Fork{Cmp.is_lt(lo),left(0n,e),W.Fork{Cmp.is_lt(hi),left(1n,e),start(e)}}

def order(+e: M.Entry) -> Cmp: Z.compare(N.id(e),0n)
def limit(+e: M.Entry) -> Cmp: Z.compare(N.id(e),S.rows(canon(e)))

def tested(+e: M.Entry,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(M.test(),start(e),m,l,u)) == P.path(routed(order(e),limit(e),e)) : W.Flow}:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{a,b,c,d,k},i,r,p,d0,d1,d2,d3}: {==}

def value(+e: M.Entry,gone: Bool,+m: Nat,+l: Nat) -> S.Value:
  Bool.pick(S.Value,gone,S.Good{H.atom(absorbed(e))},
    S.within(Nat.is_lt(N.id(e),S.rows(canon(e))),K.value(e,number(e),after(e),m,l)))

def missing(+e: M.Entry,+f: W.Flow,+m: Nat,+l: Nat,+u: Nat,ok: {P.path(W.leave(f)) == P.path(W.leave(start(e))) : W.Flow}) ->
  {outer(f,m,l,u) == S.Good{H.atom(absorbed(e))} : S.Value}:
  Equal.trans(S.Value,outer(f,m,l,u),outer(start(e),m,l,u),S.Good{H.atom(absorbed(e))},around(f,start(e),m,l,u,ok),absent(e,m,l,u))

def present(+lo: Cmp,+e: M.Entry,+m: Nat,+l: Nat,+u: Nat,
    ok: {P.path(W.leave(routed(lo,LT{},e))) == P.path(W.leave(left(1n,e))) : W.Flow}) ->
  {outer(routed(lo,LT{},e),m,l,u) == value(e,False{},m,l) : S.Value}:
  +at = V.view(V.Root{},W.limited_in(M.loading(),start(e),m,l,u),m,l,u)
  Equal.trans(S.Value,outer(routed(lo,LT{},e),m,l,u),outer(left(1n,e),m,l,u),value(e,False{},m,l),
    around(routed(lo,LT{},e),left(1n,e),m,l,u,ok),
    Equal.trans(S.Value,outer(left(1n,e),m,l,u),at,value(e,False{},m,l),crossed(e,m,l,u),named(e,m,l,u)))

def chosen(lo: Cmp,hi: Cmp,+e: M.Entry,+m: Nat,+l: Nat,+u: Nat) ->
  {outer(routed(lo,hi,e),m,l,u) == value(e,Bool.or(Cmp.is_lt(lo),Cmp.is_ge(hi)),m,l) : S.Value}:
  match lo hi:
    case LT{} LT{}: missing(e,routed(LT{},LT{},e),m,l,u,{==})
    case LT{} EQ{}: missing(e,routed(LT{},EQ{},e),m,l,u,{==})
    case LT{} GT{}: missing(e,routed(LT{},GT{},e),m,l,u,{==})
    case EQ{} EQ{}: missing(e,routed(EQ{},EQ{},e),m,l,u,{==})
    case EQ{} GT{}: missing(e,routed(EQ{},GT{},e),m,l,u,{==})
    case GT{} EQ{}: missing(e,routed(GT{},EQ{},e),m,l,u,{==})
    case GT{} GT{}: missing(e,routed(GT{},GT{},e),m,l,u,{==})
    case EQ{} LT{}: present(EQ{},e,m,l,u,{==})
    case GT{} LT{}: present(GT{},e,m,l,u,{==})

def opened(+t: W.Code,+k: W.Code,+g: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+l: Nat,+u: Nat) ->
  {W.observe(W.limited_in(W.Block{W.Block{W.Block{t,k},g},W.End{}},W.Run{ls,W.EmptyStack{},st},m,l,u)) ==
   V.view(V.Root{},W.limited_in(g,W.leave(W.limited_in(k,W.leave(W.limited_in(t,W.Run{ls,W.EmptyStack{},st},m,l,u)),m,l,u)),m,l,u),m,l,u) : S.Value}:
  +inside = W.leave(W.limited_in(g,W.leave(W.limited_in(k,W.leave(W.limited_in(t,W.Run{ls,W.EmptyStack{},st},m,l,u)),m,l,u)),m,l,u))
  %P.end_limit(inside,m,u,l) : {W.observe(W.limited_in(W.Block{W.Block{W.Block{t,k},g},W.End{}},W.Run{ls,W.EmptyStack{},st},m,l,u)) == W.observe(_) : S.Value}
  {==}

# The whole function, for every input and every number of trips.
def machine(+e: M.Entry,+m: Nat,+l: Nat,+u: Nat) ->
  {W.observe(W.limited_in(whole(),start(e),m,l,u)) == value(e,Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),m,l) : S.Value}:
  +f = W.limited_in(M.test(),start(e),m,l,u)
  +g = routed(order(e),limit(e),e)
  +out = value(e,Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),m,l)
  Equal.trans(S.Value,W.observe(W.limited_in(whole(),start(e),m,l,u)),outer(f,m,l,u),out,
    opened(M.test(),M.marking(),M.loading(),M.params(e),N.state(M.started(e)),m,l,u),
    Equal.trans(S.Value,outer(f,m,l,u),outer(g,m,l,u),out,
      around(f,g,m,l,u,Stage.leaving(f,g,tested(e,m,l,u))),chosen(order(e),limit(e),e,m,l,u)))
