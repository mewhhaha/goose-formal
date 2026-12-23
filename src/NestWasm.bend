import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./NestCode.bend as C
import ./NestFrame.bend as H
import ./NestModel.bend as V
import ./NestFlow.bend as N
import ./NestStep.bend as E
import ./NestTail.bend as J
import ./NestEnter.bend as K
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./NestSpec.bend as L

def still(+f: W.Flow) -> {F.path(F.path(f)) == F.path(f) : W.Flow}:
  match f:
    case W.Fork{True{},l,r}: still(l)
    case W.Fork{False{},l,r}: still(r)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def same(+child: W.Code, +f: W.Flow, +m: Nat, +r: W.Flow, ok: {H.done(child,f,m) == r : W.Flow}) ->
  {H.done(child,F.path(f),m) == r : W.Flow}:
  %ok : {H.done(child,F.path(f),m) == _ : W.Flow}
  Equal.sym(W.Flow,H.done(child,f,m),H.done(child,F.path(f),m),E.done(child,f,m,F.path(f),{==}))

def again(+child: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, ok: {f == g : W.Flow}) -> {H.done(child,f,m) == H.done(child,g,m) : W.Flow}:
  %ok : {H.done(child,f,m) == H.done(child,_,m) : W.Flow}
  {==}

# The answer of a visit after its own test and its call.
def onward(+child: W.Code, +inside: Cmp, +next: W.Flow, +m: Nat, +rn: Maybe<&2,Bool>, ok: {H.done(child,next,m) == H.end(rn) : W.Flow}) ->
  {H.done(child,Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),next,W.Trap{})),m) ==
   H.end(L.within(Cmp.is_lt(inside),rn)) : W.Flow}:
  match inside:
    case LT{}: ok
    case EQ{}: {==}
    case GT{}: {==}

def went(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape, +next: W.Code, +rc: Maybe<&2,Bool>, +rn: Maybe<&2,Bool>,
         ok: {H.done(child,W.nested_exec(next,H.run(H.locals(J.stepped(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),H.owner(a,xs),i,x,d,H.columns(r,at),S.cell(S.row_at(xs,D.wide(c)),6n))),m),m) == H.end(rn) : W.Flow}) ->
  {H.done(child,E.moved(child,next,H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m,rc),m) == H.end(L.either(rc,L.within(Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),rn))) : W.Flow}:
  match rc:
    case None{}: {==}
    case Some{True{}}: E.hit(a,xs,i,x,d,c,H.columns(r,at),m,child,s)
    case Some{False{}}:
      +go = W.nested_exec(next,H.run(H.locals(J.stepped(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),H.owner(a,xs),i,x,d,H.columns(r,at),S.cell(S.row_at(xs,D.wide(c)),6n))),m)
      %onward(child,Nat.cmp(D.wide(c),S.rows(xs)),F.path(go),m,rn,same(child,go,m,H.end(rn),ok)) :
        {H.done(child,F.path(W.nested_exec(C.move(child,next),H.run(H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))),m)),m) == _ : W.Flow}
      %J.move(a,xs,i,x,d,c,at,r,m,child,s,next) : {H.done(child,F.path(W.nested_exec(C.move(child,next),H.run(H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))),m)),m) == H.done(child,_,m) : W.Flow}
      {==}

def choose(+child: W.Code, neg: Bool, +inside: Cmp, +name: Bool, +tag: Bool, +stop: W.Flow, +hit: W.Flow, +go: W.Flow, +m: Nat,
           +rc: Maybe<&2,Bool>, +rn: Maybe<&2,Bool>, +rt: Maybe<&2,Bool>,
           os: {H.done(child,stop,m) == H.end(rt) : W.Flow}, oh: {H.done(child,hit,m) == H.end(Some{True{}}) : W.Flow},
           og: {H.done(child,go,m) == H.end(L.either(rc,L.within(Cmp.is_lt(inside),rn))) : W.Flow}) ->
  {H.done(child,E.route(neg,inside,name,tag,stop,hit,go),m) == H.end(L.visit(neg,Cmp.is_lt(inside),Bool.and(name,tag),rc,rn,rt)) : W.Flow}:
  match neg inside name tag:
    case True{} _ _ _: os
    case False{} EQ{} _ _: {==}
    case False{} GT{} _ _: {==}
    case False{} LT{} True{} True{}: oh
    case False{} LT{} True{} False{}: og
    case False{} LT{} False{} _: og

# One visit, once its calls and the next visit are known.
def turn(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape, +next: W.Code, +rc: Maybe<&2,Bool>, +rn: Maybe<&2,Bool>, +r7: Maybe<&2,Bool>, +r8: Maybe<&2,Bool>, +r9: Maybe<&2,Bool>,
         oc: {H.finish(H.called(child,a,xs,D.wide(c),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(rc) : W.Flow},
         o7: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,7n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r7) : W.Flow},
         o8: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,8n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r8) : W.Flow},
         o9: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r9) : W.Flow},
         on: {H.done(child,W.nested_exec(next,H.run(H.locals(J.stepped(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),H.owner(a,xs),i,x,d,H.columns(r,at),S.cell(S.row_at(xs,D.wide(c)),6n))),m),m) == H.end(rn) : W.Flow}) ->
  {H.done(child,W.nested_exec(C.step(child,next),H.run(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m),m) ==
   H.end(L.visit(Cmp.is_lt(Z.compare32(c,0n)),Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),Bool.and(L.names(S.row_at(xs,D.wide(c)),x),L.is_kind(r,10n)),rc,rn,
     L.either(L.either(r7,r8),r9))) : W.Flow}:
  +f = W.nested_exec(C.step(child,next),H.run(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m)
  +stop : W.Flow = W.Jump{1n,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),W.Plain{W.Saved{}}}
  +hit : W.Flow = W.Jump{2n,W.SetAt{4n,W.Flag{True{}},H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))},W.Plain{W.Saved{}}}
  +called = H.called(child,a,xs,D.wide(c),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)
  +go = E.after(child,next,called,H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m)
  +neg = Cmp.is_lt(Z.compare32(c,0n))
  +name = L.names(S.row_at(xs,D.wide(c)),x)
  +tag = L.is_kind(r,10n)
  %choose(child,neg,Nat.cmp(D.wide(c),S.rows(xs)),name,tag,stop,hit,go,m,rc,rn,L.either(L.either(r7,r8),r9),
    J.stop(a,xs,i,x,d,c,at,r,m,child,s,r7,r8,r9,o7,o8,o9),E.hit(a,xs,i,x,d,c,H.columns(r,at),m,child,s),
    Equal.trans(W.Flow,H.done(child,go,m),H.done(child,E.moved(child,next,H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m,rc),m),H.end(L.either(rc,L.within(Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),rn))),
      again(child,go,E.moved(child,next,H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m,rc),m,E.after_is(child,next,called,H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m,rc,oc)),
      went(a,xs,i,x,d,c,at,r,m,child,s,next,rc,rn,on))) :
    {H.done(child,f,m) == _ : W.Flow}
  E.done(child,f,m,E.route(neg,Nat.cmp(D.wide(c),S.rows(xs)),name,tag,stop,hit,go),E.visit(a,xs,i,x,d,c,at,r,m,child,next,s))

def code(n: Nat, +links: Nat) -> W.Code:
  W.descend_as(n,links,T.nest_index(),4n,T.nest_body())

def plan(n: Nat, +links: Nat) -> S.Schedule:
  S.schedule(n,1n+links)

def walk(k: Nat, n: Nat, links: Nat) -> W.Code:
  W.unroll(k,C.linked(code(n,links)))

def Answer(+n: Nat, +links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +top: Bool, +base: W.Locals, +m: Nat) -> Type:
  {H.finish(W.nested_exec(code(n,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) ==
   H.end(L.find(plan(n,links),S.Modulo{m},xs,i,x,d,L.Enter{})) : W.Flow}

# The first statements of a call, once its walk is known.
def begun(+child: W.Code, neg: Bool, deep: Cmp, +inside: Cmp, a: Bool, b: Bool, c: Bool, tag: Bool, name: Bool, +ls: W.Locals, +ks: W.Locals, +g: W.Flow,
          +r: Maybe<&2,Bool>, ok: {H.project(F.path(g)) == H.end(r) : W.Flow}) ->
  {H.project(K.route(neg,deep,inside,a,b,c,tag,name,K.early(False{},ls),K.early(False{},ks),K.early(True{},ks),F.path(g))) ==
   H.end(L.begin(Bool.or(neg,Cmp.is_gt(deep)),Cmp.is_lt(inside),Bool.or(a,Bool.or(b,c)),Bool.and(tag,name),r)) : W.Flow}:
  match neg deep inside a b c tag name:
    case True{} _ _ _ _ _ _ _: {==}
    case False{} GT{} _ _ _ _ _ _: {==}
    case False{} LT{} EQ{} _ _ _ _ _: {==}
    case False{} LT{} GT{} _ _ _ _ _: {==}
    case False{} EQ{} EQ{} _ _ _ _ _: {==}
    case False{} EQ{} GT{} _ _ _ _ _: {==}
    case False{} LT{} LT{} True{} _ _ _ _: {==}
    case False{} LT{} LT{} False{} True{} _ _ _: {==}
    case False{} LT{} LT{} False{} False{} True{} _ _: {==}
    case False{} LT{} LT{} False{} False{} False{} True{} True{}: {==}
    case False{} LT{} LT{} False{} False{} False{} True{} False{}: ok
    case False{} LT{} LT{} False{} False{} False{} False{} _: ok
    case False{} EQ{} LT{} True{} _ _ _ _: {==}
    case False{} EQ{} LT{} False{} True{} _ _ _: {==}
    case False{} EQ{} LT{} False{} False{} True{} _ _: {==}
    case False{} EQ{} LT{} False{} False{} False{} True{} True{}: {==}
    case False{} EQ{} LT{} False{} False{} False{} True{} False{}: ok
    case False{} EQ{} LT{} False{} False{} False{} False{} _: ok

def query(+n: Nat, +links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +top: Bool, +base: W.Locals, +m: Nat,
          ok: {H.done(code(n,links),W.nested_exec(walk(links,n,links),H.run(H.locals(K.opened(a,xs,top,base),H.owner(a,xs),i,x,d,H.columns(S.row_at(xs,i),H.address(a,i)),S.cell(S.row_at(xs,i),4n))),m),m) ==
               H.end(L.find(S.passes(links,plan(n,links)),S.Modulo{m},xs,i,x,d,L.At{S.row_at(xs,i),S.cell(S.row_at(xs,i),4n)})) : W.Flow}) ->
  Answer(1n+n,links,a,xs,i,x,d,top,base,m):
  +child = code(n,links)
  +row = S.row_at(xs,i)
  +r = L.find(S.passes(links,plan(n,links)),S.Modulo{m},xs,i,x,d,L.At{row,S.cell(row,4n)})
  +g = H.leave(child,W.nested_exec(walk(links,n,links),H.run(H.locals(K.opened(a,xs,top,base),H.owner(a,xs),i,x,d,H.columns(S.row_at(xs,i),H.address(a,i)),S.cell(S.row_at(xs,i),4n))),m),m)
  %begun(child,Cmp.is_lt(Z.compare(i,0n)),Z.compare(d,128n),Nat.cmp(i,S.rows(xs)),L.is_kind(row,3n),L.is_kind(row,43n),L.is_kind(row,1n),L.is_kind(row,10n),L.names(row,x),
     W.SetAt{5n,W.Saved{},H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)},K.fetched(H.locals(K.opened(a,xs,top,base),H.owner(a,xs),i,x,d,H.columns(S.row_at(xs,i),H.address(a,i)),S.cell(S.row_at(xs,i),4n))),g,r,ok) :
    {H.finish(W.nested_exec(code(1n+n,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) == _ : W.Flow}
  %K.enter(a,xs,i,x,d,m,child,links,top,base) :
    {H.finish(W.nested_exec(code(1n+n,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) == H.project(_) : W.Flow}
  {==}

def none(+links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +top: Bool, +base: W.Locals, +m: Nat) ->
  Answer(0n,links,a,xs,i,x,d,top,base,m):
  {==}

def walks(n: Nat, k: Nat, +links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +c: Nat, +at: Nat, +r: List<&2,Nat>, +m: Nat, +s: H.Shape) ->
  {H.done(code(n,links),W.nested_exec(walk(k,n,links),H.run(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m),m) ==
   H.end(L.find(S.passes(k,plan(n,links)),S.Modulo{m},xs,i,x,d,L.At{r,c})) : W.Flow}:
  match n k:
    case _ 0n: {==}
    case 0n 1n+ +j:
      turn(a,xs,i,x,d,c,at,r,m,code(0n,links),s,walk(j,0n,links),L.find(plan(0n,links),S.Modulo{m},xs,D.wide(c),x,S.sum(64n,d,1n),L.Enter{}),L.find(S.passes(j,plan(0n,links)),S.Modulo{m},xs,i,x,d,L.At{r,S.cell(S.row_at(xs,D.wide(c)),6n)}),L.find(plan(0n,links),S.Modulo{m},xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),L.Enter{}),L.find(plan(0n,links),S.Modulo{m},xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),L.Enter{}),L.find(plan(0n,links),S.Modulo{m},xs,D.wide(S.cell(r,9n)),x,S.sum(64n,d,1n),L.Enter{}),
        none(links,a,xs,D.wide(c),x,S.sum(64n,d,1n),False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m),
        none(links,a,xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m),
        none(links,a,xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m),
        none(links,a,xs,D.wide(S.cell(r,9n)),x,S.sum(64n,d,1n),False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m),
        walks(0n,j,links,a,xs,i,x,d,S.cell(S.row_at(xs,D.wide(c)),6n),at,r,m,J.stepped(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))))
    case 1n+ +q 1n+ +j:
      turn(a,xs,i,x,d,c,at,r,m,code(1n+q,links),s,walk(j,1n+q,links),L.find(plan(1n+q,links),S.Modulo{m},xs,D.wide(c),x,S.sum(64n,d,1n),L.Enter{}),L.find(S.passes(j,plan(1n+q,links)),S.Modulo{m},xs,i,x,d,L.At{r,S.cell(S.row_at(xs,D.wide(c)),6n)}),L.find(plan(1n+q,links),S.Modulo{m},xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),L.Enter{}),L.find(plan(1n+q,links),S.Modulo{m},xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),L.Enter{}),L.find(plan(1n+q,links),S.Modulo{m},xs,D.wide(S.cell(r,9n)),x,S.sum(64n,d,1n),L.Enter{}),
        query(q,links,a,xs,D.wide(c),x,S.sum(64n,d,1n),False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m,walks(q,links,links,a,xs,D.wide(c),x,S.sum(64n,d,1n),S.cell(S.row_at(xs,D.wide(c)),4n),H.address(a,D.wide(c)),S.row_at(xs,D.wide(c)),m,K.opened(a,xs,False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))))),
        query(q,links,a,xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m,walks(q,links,links,a,xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),S.cell(S.row_at(xs,D.wide(S.cell(r,7n))),4n),H.address(a,D.wide(S.cell(r,7n))),S.row_at(xs,D.wide(S.cell(r,7n))),m,K.opened(a,xs,False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))))),
        query(q,links,a,xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m,walks(q,links,links,a,xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),S.cell(S.row_at(xs,D.wide(S.cell(r,8n))),4n),H.address(a,D.wide(S.cell(r,8n))),S.row_at(xs,D.wide(S.cell(r,8n))),m,K.opened(a,xs,False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))))),
        query(q,links,a,xs,D.wide(S.cell(r,9n)),x,S.sum(64n,d,1n),False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m,walks(q,links,links,a,xs,D.wide(S.cell(r,9n)),x,S.sum(64n,d,1n),S.cell(S.row_at(xs,D.wide(S.cell(r,9n))),4n),H.address(a,D.wide(S.cell(r,9n))),S.row_at(xs,D.wide(S.cell(r,9n))),m,K.opened(a,xs,False{},W.shared(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))))),
        walks(1n+q,j,links,a,xs,i,x,d,S.cell(S.row_at(xs,D.wide(c)),6n),at,r,m,J.stepped(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))))

# From a finished call to the value the caller observes.
def live(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,s,st}: ls
    case _: W.BaseLocals{}

def restore(f: W.Flow,ls: W.Locals) -> W.Flow:
  match f:
    case W.Run{_,s,st}: W.Run{ls,s,st}
    case other: other

def kept(+f: W.Flow) -> {W.observe(f) == W.observe(restore(H.project(f),live(f))) : S.Value}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def value(+ls: W.Locals, r: Maybe<&2,Bool>) -> {W.observe(restore(H.end(r),ls)) == V.value(r) : S.Value}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def observed(+f: W.Flow, +r: Maybe<&2,Bool>, ok: {H.finish(f) == H.end(r) : W.Flow}) -> {W.observe(f) == V.value(r) : S.Value}:
  +g = F.path(f)
  %value(live(g),r) : {W.observe(f) == _ : S.Value}
  %ok : {W.observe(f) == W.observe(restore(_,live(g))) : S.Value}
  %kept(g) : {W.observe(f) == _ : S.Value}
  F.observe(f)

def calls(+n: Nat, +links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +top: Bool, +base: W.Locals, +m: Nat) ->
  Answer(n,links,a,xs,i,x,d,top,base,m):
  match n:
    case 0n: none(links,a,xs,i,x,d,top,base,m)
    case 1n+ +k:
      query(k,links,a,xs,i,x,d,top,base,m,
        walks(k,links,links,a,xs,i,x,d,S.cell(S.row_at(xs,i),4n),H.address(a,i),S.row_at(xs,i),m,K.opened(a,xs,top,base)))
