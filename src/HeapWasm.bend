import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./HeapCode.bend as C
import ./NestFrame.bend as H
import ./HeapFrame.bend as K
import ./HeapStep.bend as E
import ./HeapKids.bend as J
import ./NestModel.bend as V
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./NestSpec.bend as L
import ./HeapSpec.bend as Q

def body(child: W.Code, links: Nat) -> W.Code:
  W.relink_as(T.nest_body(),T.nest_index(),4n,child,links)

def early(+answer: Bool, ls: W.Locals) -> W.Flow:
  W.Run{W.SetAt{4n,W.Flag{answer},ls},W.Push{W.Flag{answer},W.EmptyStack{}},W.Plain{W.Saved{}}}

# Every way through a call up to its first operand.
def route(neg: Bool, deep: Cmp, +inside: Cmp, name: Bool, a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool,
          +yes: W.Flow, named: W.Flow, +no: W.Flow, go: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,neg,yes,Bool.pick(W.Flow,Cmp.is_le(deep),Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),
    Bool.pick(W.Flow,Bool.not(name),Bool.pick(W.Flow,a,no,Bool.pick(W.Flow,b,no,Bool.pick(W.Flow,c,no,Bool.pick(W.Flow,d,no,Bool.pick(W.Flow,e,no,
      Bool.pick(W.Flow,Bool.not(f),go,no)))))),named),W.Trap{})),yes))

def enter(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+child: W.Code,+links: Nat,+top: Bool,+base: W.Locals) ->
  {F.path(W.nested_exec(body(child,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) ==
   route(Cmp.is_lt(Z.compare(i,0n)),Z.compare(d,24n),Nat.cmp(i,S.rows(xs)),Q.is_kind(S.row_at(xs,i),17n),Q.is_kind(S.row_at(xs,i),12n),Q.is_kind(S.row_at(xs,i),13n),Q.is_kind(S.row_at(xs,i),14n),Q.is_kind(S.row_at(xs,i),15n),Q.is_kind(S.row_at(xs,i),16n),Q.is_kind(S.row_at(xs,i),47n),early(True{},W.SetAt{5n,W.Saved{},H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)}),early(Q.names(S.row_at(xs,i),x),K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)),early(False{},K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)),
     F.path(W.nested_exec(C.exit(),W.leave(J.onward(44n,child,links,K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base),m)),m))) : W.Flow}:
  match a top:
    case H.Memory{e,q,h,more} True{}: {==}
    case H.Memory{e,q,h,more} False{}: {==}

def passed(+f: Bool, +no: W.Flow, +g: W.Flow, +r: Maybe<&2,Bool>, on: {H.project(no) == H.end(Some{False{}}) : W.Flow}, ok: {H.project(F.path(g)) == H.end(r) : W.Flow}) ->
  {H.project(Bool.pick(W.Flow,Bool.not(f),F.path(g),no)) == H.end(Bool.pick(Maybe<&2,Bool>,f,Some{False{}},r)) : W.Flow}:
  match f:
    case True{}: on
    case False{}: ok

def plain(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, +f: Bool, +no: W.Flow, +g: W.Flow, +r: Maybe<&2,Bool>, on: {H.project(no) == H.end(Some{False{}}) : W.Flow}, ok: {H.project(F.path(g)) == H.end(r) : W.Flow}) ->
  {H.project(Bool.pick(W.Flow,a,no,Bool.pick(W.Flow,b,no,Bool.pick(W.Flow,c,no,Bool.pick(W.Flow,d,no,Bool.pick(W.Flow,e,no,Bool.pick(W.Flow,Bool.not(f),F.path(g),no))))))) ==
   H.end(Bool.pick(Maybe<&2,Bool>,Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(a,b),c),d),e),f),Some{False{}},r)) : W.Flow}:
  match a b c d e:
    case True{} _ _ _ _: on
    case False{} True{} _ _ _: on
    case False{} False{} True{} _ _: on
    case False{} False{} False{} True{} _: on
    case False{} False{} False{} False{} True{}: on
    case False{} False{} False{} False{} False{}: passed(f,no,g,r,on,ok)

# The first statements of a call, once the rest is known.
def begun(neg: Bool, deep: Cmp, +inside: Cmp, name: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +hit: Bool, +ls: W.Locals, +ks: W.Locals, +g: W.Flow,
          +r: Maybe<&2,Bool>, ok: {H.project(F.path(g)) == H.end(r) : W.Flow}) ->
  {H.project(route(neg,deep,inside,name,a,b,c,d,e,f,early(True{},ls),early(hit,ks),early(False{},ks),F.path(g))) ==
   H.end(Q.begin(Bool.or(neg,Cmp.is_gt(deep)),Cmp.is_lt(inside),name,hit,Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(a,b),c),d),e),f),r)) : W.Flow}:
  match neg deep inside name:
    case True{} _ _ _: {==}
    case False{} GT{} _ _: {==}
    case False{} LT{} EQ{} _: {==}
    case False{} LT{} GT{} _: {==}
    case False{} EQ{} EQ{} _: {==}
    case False{} EQ{} GT{} _: {==}
    case False{} LT{} LT{} True{}: {==}
    case False{} EQ{} LT{} True{}: {==}
    case False{} LT{} LT{} False{}: plain(a,b,c,d,e,f,early(False{},ks),g,r,{==},ok)
    case False{} EQ{} LT{} False{}: plain(a,b,c,d,e,f,early(False{},ks),g,r,{==},ok)

def code(n: Nat, +links: Nat) -> W.Code:
  W.descend_as(n,links,T.nest_index(),4n,T.nest_body())

def plan(n: Nat, +links: Nat) -> S.Schedule:
  S.schedule(n,1n+links)

def walk(k: Nat, n: Nat, links: Nat) -> W.Code:
  W.unroll(k,C.linked(code(n,links)))

# One call, once the calls on its operands and its walk have their answers.
def query(+n: Nat, +links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +top: Bool, +base: W.Locals, +m: Nat,
          o7: {H.finish(W.nested_exec(code(n,links),H.run(H.params(False{},H.owner(a,xs),W.Long{D.wide(S.cell(S.row_at(xs,i),7n))},W.Long{x},W.Long{S.sum(64n,d,1n)},W.shared(K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)))),m)) == H.end(Q.find(plan(n,links),S.Modulo{m},xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,S.sum(64n,d,1n),Q.Enter{})) : W.Flow},
          o8: {H.finish(W.nested_exec(code(n,links),H.run(H.params(False{},H.owner(a,xs),W.Long{D.wide(S.cell(S.row_at(xs,i),8n))},W.Long{x},W.Long{S.sum(64n,d,1n)},W.shared(K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)))),m)) == H.end(Q.find(plan(n,links),S.Modulo{m},xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,S.sum(64n,d,1n),Q.Enter{})) : W.Flow},
          o9: {H.finish(W.nested_exec(code(n,links),H.run(H.params(False{},H.owner(a,xs),W.Long{D.wide(S.cell(S.row_at(xs,i),9n))},W.Long{x},W.Long{S.sum(64n,d,1n)},W.shared(K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)))),m)) == H.end(Q.find(plan(n,links),S.Modulo{m},xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,S.sum(64n,d,1n),Q.Enter{})) : W.Flow},
          ow: {K.done(W.nested_exec(walk(links,n,links),H.run(K.locals(K.Opened{S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base},H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),4n))),m),m) == H.end(Q.find(S.passes(links,plan(n,links)),S.Modulo{m},xs,i,x,d,Q.At{S.cell(S.row_at(xs,i),4n)})) : W.Flow}) ->
  {H.finish(W.nested_exec(code(1n+n,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) == H.end(Q.find(plan(1n+n,links),S.Modulo{m},xs,i,x,d,Q.Enter{})) : W.Flow}:
  +child = code(n,links)
  +row = S.row_at(xs,i)
  +r7 = Q.find(plan(n,links),S.Modulo{m},xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,S.sum(64n,d,1n),Q.Enter{})
  +r8 = Q.find(plan(n,links),S.Modulo{m},xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,S.sum(64n,d,1n),Q.Enter{})
  +r9 = Q.find(plan(n,links),S.Modulo{m},xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,S.sum(64n,d,1n),Q.Enter{})
  +rw = Q.find(S.passes(links,plan(n,links)),S.Modulo{m},xs,i,x,d,Q.At{S.cell(row,4n)})
  +ready = K.ready(H.owner(a,xs),i,x,d,S.cell(row,2n),H.columns(row,H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)
  +g = W.nested_exec(C.exit(),W.leave(J.onward(44n,child,links,ready,m)),m)
  +r = L.either(Q.operand(Q.linked(S.cell(row,7n)),r7),L.either(Q.operand(Q.linked(S.cell(row,8n)),r8),L.either(Q.operand(Q.linked(S.cell(row,9n)),r9),rw)))
  %begun(Cmp.is_lt(Z.compare(i,0n)),Z.compare(d,24n),Nat.cmp(i,S.rows(xs)),Q.is_kind(row,17n),Q.is_kind(row,12n),Q.is_kind(row,13n),Q.is_kind(row,14n),Q.is_kind(row,15n),Q.is_kind(row,16n),Q.is_kind(row,47n),Q.names(row,x),
     W.SetAt{5n,W.Saved{},H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)},ready,g,r,
     J.kids(a,xs,i,x,d,m,S.cell(row,2n),H.address(a,i),row,H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base,child,links,r7,r8,r9,rw,o7,o8,o9,ow)) :
    {H.finish(W.nested_exec(code(1n+n,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) == _ : W.Flow}
  %enter(a,xs,i,x,d,m,child,links,top,base) :
    {H.finish(W.nested_exec(code(1n+n,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) == H.project(_) : W.Flow}
  {==}

# Zero stands for a whole call, and a successor for a walk with that many
# visits left.
def Answer(k: Nat, +n: Nat, +links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +top: Bool, +base: W.Locals, +s: K.Shape, +c: Nat, +m: Nat) -> Type:
  match k:
    case 0n: {H.finish(W.nested_exec(code(n,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) == H.end(Q.find(plan(n,links),S.Modulo{m},xs,i,x,d,Q.Enter{})) : W.Flow}
    case 1n+ +j: {K.done(W.nested_exec(walk(j,n,links),H.run(K.locals(s,H.owner(a,xs),i,x,d,c)),m),m) == H.end(Q.find(S.passes(j,plan(n,links)),S.Modulo{m},xs,i,x,d,Q.At{c})) : W.Flow}

def none(+links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +top: Bool, +base: W.Locals, +m: Nat) ->
  {H.finish(W.nested_exec(code(0n,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) == H.end(Q.find(plan(0n,links),S.Modulo{m},xs,i,x,d,Q.Enter{})) : W.Flow}:
  {==}

def blank() -> K.Shape:
  K.Opened{0n,W.Unknown{},W.Unknown{},W.Unknown{},False{},W.BaseLocals{}}

def answers(n: Nat, k: Nat, +links: Nat, +a: H.ABI, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +top: Bool, +base: W.Locals, +s: K.Shape, +c: Nat, +m: Nat) ->
  Answer(k,n,links,a,xs,i,x,d,top,base,s,c,m):
  match n k:
    case 0n 0n: none(links,a,xs,i,x,d,top,base,m)
    case _ 1n: {==}
    case 1n+ +q 0n:
      query(q,links,a,xs,i,x,d,top,base,m,
        answers(q,0n,links,a,xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,S.sum(64n,d,1n),False{},W.shared(K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)),blank(),0n,m),
        answers(q,0n,links,a,xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,S.sum(64n,d,1n),False{},W.shared(K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)),blank(),0n,m),
        answers(q,0n,links,a,xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,S.sum(64n,d,1n),False{},W.shared(K.ready(H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base)),blank(),0n,m),
        answers(q,1n+links,links,a,xs,i,x,d,top,base,K.Opened{S.cell(S.row_at(xs,i),2n),H.columns(S.row_at(xs,i),H.address(a,i)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base},S.cell(S.row_at(xs,i),4n),m))
    case 0n 2n+ +j:
      +ls = K.locals(s,H.owner(a,xs),i,x,d,c)
      E.turn(a,xs,i,x,d,c,m,code(0n,links),walk(j,0n,links),s,Q.find(plan(0n,links),S.Modulo{m},xs,D.wide(c),x,S.sum(64n,d,1n),Q.Enter{}),
        Q.find(S.passes(j,plan(0n,links)),S.Modulo{m},xs,i,x,d,Q.At{S.cell(S.row_at(xs,D.wide(c)),6n)}),
        none(links,a,xs,D.wide(c),x,S.sum(64n,d,1n),False{},W.shared(ls),m),
        answers(0n,1n+j,links,a,xs,i,x,d,top,base,K.stepped(a,xs,c,K.locals(s,H.owner(a,xs),i,x,d,c)),S.cell(S.row_at(xs,D.wide(c)),6n),m))
    case 1n+ +q 2n+ +j:
      +ls = K.locals(s,H.owner(a,xs),i,x,d,c)
      +w = D.wide(c)
      +e = S.sum(64n,d,1n)
      E.turn(a,xs,i,x,d,c,m,code(1n+q,links),walk(j,1n+q,links),s,Q.find(plan(1n+q,links),S.Modulo{m},xs,D.wide(c),x,S.sum(64n,d,1n),Q.Enter{}),
        Q.find(S.passes(j,plan(1n+q,links)),S.Modulo{m},xs,i,x,d,Q.At{S.cell(S.row_at(xs,D.wide(c)),6n)}),
        query(q,links,a,xs,w,x,e,False{},W.shared(ls),m,
          answers(q,0n,links,a,xs,D.wide(S.cell(S.row_at(xs,w),7n)),x,S.sum(64n,e,1n),False{},W.shared(K.ready(H.owner(a,xs),w,x,e,S.cell(S.row_at(xs,w),2n),H.columns(S.row_at(xs,w),H.address(a,w)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),False{},W.shared(ls))),blank(),0n,m),
          answers(q,0n,links,a,xs,D.wide(S.cell(S.row_at(xs,w),8n)),x,S.sum(64n,e,1n),False{},W.shared(K.ready(H.owner(a,xs),w,x,e,S.cell(S.row_at(xs,w),2n),H.columns(S.row_at(xs,w),H.address(a,w)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),False{},W.shared(ls))),blank(),0n,m),
          answers(q,0n,links,a,xs,D.wide(S.cell(S.row_at(xs,w),9n)),x,S.sum(64n,e,1n),False{},W.shared(K.ready(H.owner(a,xs),w,x,e,S.cell(S.row_at(xs,w),2n),H.columns(S.row_at(xs,w),H.address(a,w)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),False{},W.shared(ls))),blank(),0n,m),
          answers(q,1n+links,links,a,xs,w,x,e,False{},W.shared(ls),K.Opened{S.cell(S.row_at(xs,w),2n),H.columns(S.row_at(xs,w),H.address(a,w)),H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),False{},W.shared(ls)},S.cell(S.row_at(xs,w),4n),m)),
        answers(1n+q,1n+j,links,a,xs,i,x,d,top,base,K.stepped(a,xs,c,K.locals(s,H.owner(a,xs),i,x,d,c)),S.cell(S.row_at(xs,D.wide(c)),6n),m))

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
