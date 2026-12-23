import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./NestFlow.bend as N
import ./BINDINGS.bend as B
import ./IntervalSpec.bend as I
import ./IntervalFrame.bend as H
import ./IntervalWasm.bend as X
import ./EffectSpec.bend as E
import ./EffectCode.bend as C
import ./EffectFrame.bend as P

def route(more: Cmp, +inside: Cmp, stop: W.Flow, go: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(more),stop,Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),go,W.Trap{})))

# One visit, up to the call of the search. The search is not opened.
def visit(+c: P.Tables, +s: P.Inner, +search: W.Code, +frame: Nat, +i: Nat, +root: Nat, +j: Nat, +next: W.Code, +m: Nat) ->
  {F.path(W.nested_exec(W.rewind(C.paced(C.step(),0n,0n,search),next),P.run(P.inner(s,c,frame,i,root,j)),m)) ==
   route(Z.compare(j,0n),Nat.cmp(j,S.rows(P.cells(c))),P.stopped(P.inner(s,c,frame,i,root,j)),
     F.path(P.answered(search,P.called(search,c,root,j,W.shared(P.inner(s,c,frame,i,root,j)),m),P.looked(c,j,P.inner(s,c,frame,i,root,j)),next,m))) : W.Flow}:
  match c s:
    case P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Back{s1,s3,s7,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Enter{P.First{s8,t5,s1}}: {==}
    case P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Enter{P.Again{s1,s3,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}}: {==}

# The caller only sees the value the search leaves.
def resuming(+f: W.Flow, +ls: W.Locals) -> {F.path(W.resume(f,ls)) == F.path(W.resume(F.path(f),ls)) : W.Flow}:
  match f:
    case W.Fork{True{},yes,no}: resuming(yes,ls)
    case W.Fork{False{},yes,no}: resuming(no,ls)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

def stripped(+f: W.Flow, +ls: W.Locals) -> {W.resume(f,ls) == W.resume(H.project(f),ls) : W.Flow}:
  match f:
    case W.Fork{b,yes,no}: {==}
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

def resumed(+f: W.Flow, +g: W.Flow, +ls: W.Locals, ok: {H.finish(f) == g : W.Flow}) -> {F.path(W.resume(f,ls)) == F.path(W.resume(g,ls)) : W.Flow}:
  %ok : {F.path(W.resume(f,ls)) == F.path(W.resume(_,ls)) : W.Flow}
  %stripped(F.path(f),ls) : {F.path(W.resume(f,ls)) == F.path(_) : W.Flow}
  resuming(f,ls)

def replied(+search: W.Code, +f: W.Flow, +g: W.Flow, +ls: W.Locals, +next: W.Code, +m: Nat, ok: {H.finish(f) == g : W.Flow}) ->
  {F.path(P.answered(search,f,ls,next,m)) == F.path(P.answered(search,g,ls,next,m)) : W.Flow}:
  +tail = A.after(15n,C.paced(C.query(),0n,0n,search))
  +a = W.nested_exec(tail,W.resume(f,ls),m)
  +b = W.nested_exec(tail,W.resume(g,ls),m)
  N.exec(W.rewind(A.after(33n,C.paced(C.step(),0n,0n,search)),next),W.leave(a),W.leave(b),m,N.leave(a,b,N.exec(tail,W.resume(f,ls),W.resume(g,ls),m,resumed(f,g,ls,ok))))

# What the walk does with each answer of the search.
def judged(r: I.Reply, +yes: W.Flow, +no: W.Flow) -> W.Flow:
  match r:
    case I.Broken{}: W.Trap{}
    case I.Missing{}: no
    case I.At{k}: Bool.pick(W.Flow,Bool.not(Cmp.is_ge(Z.compare(k,0n))),no,yes)

def decided(+c: P.Tables, +s: P.Inner, +search: W.Code, +frame: Nat, +i: Nat, +root: Nat, +j: Nat, +next: W.Code, +m: Nat, +r: I.Reply) ->
  {F.path(P.answered(search,H.end(r),P.looked(c,j,P.inner(s,c,frame,i,root,j)),next,m)) ==
   judged(r,P.hit(P.looked(c,j,P.inner(s,c,frame,i,root,j))),
     F.path(W.nested_exec(next,P.run(P.inner(P.beyond(c,j,P.inner(s,c,frame,i,root,j)),c,frame,i,root,P.there(c,j))),m))) : W.Flow}:
  match c s r:
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} _ I.Broken{}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Back{s1,s3,s7,s9,s10,s11,s12,s13,s14,s15,base} I.Missing{}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Back{s1,s3,s7,s9,s10,s11,s12,s13,s14,s15,base} I.At{k}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Enter{P.First{s8,t5,s1}} I.Missing{}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Enter{P.First{s8,t5,s1}} I.At{k}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Enter{P.Again{s1,s3,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}} I.Missing{}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Enter{P.Again{s1,s3,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}} I.At{k}: {==}

# The inner loop ends in some visit, in the way its walk answers.
def Ends(+f: W.Flow, +r: E.Answer(), +c: P.Tables, +frame: Nat, +i: Nat, +root: Nat) -> Type:
  (&s:P.Inner -> (&j:Nat -> {f == P.ended(r,c,s,frame,i,root,j) : W.Flow}))

def ends(+f: W.Flow, +r: E.Answer(), +c: P.Tables, +frame: Nat, +i: Nat, +root: Nat, +s: P.Inner, +j: Nat, ok: {f == P.ended(r,c,s,frame,i,root,j) : W.Flow}) -> Ends(f,r,c,frame,i,root):
  (s,(j,ok))

def taken(b: Bool, +s: P.Inner, +j: Nat, +c: P.Tables, +frame: Nat, +i: Nat, +root: Nat, +no: W.Flow, +q: E.Answer(), go: Ends(no,q,c,frame,i,root)) ->
  Ends(Bool.pick(W.Flow,Bool.not(b),no,P.hit(P.looked(c,j,P.inner(s,c,frame,i,root,j)))),Bool.pick(E.Answer(),b,Some{True{}},q),c,frame,i,root):
  match b:
    case True{}: ends(P.hit(P.looked(c,j,P.inner(s,c,frame,i,root,j))),Some{True{}},c,frame,i,root,s,j,{==})
    case False{}: go

def answers(+r: I.Reply, +s: P.Inner, +j: Nat, +c: P.Tables, +frame: Nat, +i: Nat, +root: Nat, +no: W.Flow, +q: E.Answer(), go: Ends(no,q,c,frame,i,root)) ->
  Ends(judged(r,P.hit(P.looked(c,j,P.inner(s,c,frame,i,root,j))),no),E.found(r,q),c,frame,i,root):
  match r:
    case I.Broken{}: ends(W.Trap{},None{},c,frame,i,root,s,j,{==})
    case I.Missing{}: go
    case I.At{k}: taken(Cmp.is_ge(Z.compare(k,0n)),s,j,c,frame,i,root,no,q,go)

def routed(more: Cmp, inside: Cmp, +s: P.Inner, +j: Nat, +c: P.Tables, +frame: Nat, +i: Nat, +root: Nat, +go: W.Flow, +q: E.Answer(), ok: Ends(go,q,c,frame,i,root)) ->
  Ends(route(more,inside,P.stopped(P.inner(s,c,frame,i,root,j)),go),Bool.pick(E.Answer(),Cmp.is_ge(more),E.need(Cmp.is_lt(inside),q),Some{False{}}),c,frame,i,root):
  match more inside:
    case LT{} _: ends(P.stopped(P.inner(s,c,frame,i,root,j)),Some{False{}},c,frame,i,root,s,j,{==})
    case EQ{} LT{}: ok
    case EQ{} EQ{}: ends(W.Trap{},None{},c,frame,i,root,s,j,{==})
    case EQ{} GT{}: ends(W.Trap{},None{},c,frame,i,root,s,j,{==})
    case GT{} LT{}: ok
    case GT{} EQ{}: ends(W.Trap{},None{},c,frame,i,root,s,j,{==})
    case GT{} GT{}: ends(W.Trap{},None{},c,frame,i,root,s,j,{==})

def same(+f: W.Flow, +g: W.Flow, +r: E.Answer(), +c: P.Tables, +frame: Nat, +i: Nat, +root: Nat, eq: {f == g : W.Flow}, go: Ends(g,r,c,frame,i,root)) -> Ends(f,r,c,frame,i,root):
  %Equal.sym(W.Flow,f,g,eq) : Ends(_,r,c,frame,i,root)
  go

def find(+c: P.Tables, +n: Nat, +m: Nat, +root: Nat, +j: Nat) -> I.Reply:
  I.find(n,S.Modulo{m},P.sets(c),P.alternatives(c),D.wide(S.cell(S.row_at(P.cells(c),j),4n)),D.wide(root))

# The search gives its specified answer, whatever locals its caller has.
def finds(+c: P.Tables, +n: Nat, +m: Nat, +root: Nat, +j: Nat, +base: W.Locals) ->
  {H.finish(P.called(W.budgeted(B.quote(),n,0n,[]),c,root,j,base,m)) == H.end(find(c,n,m,root,j)) : W.Flow}:
  match c:
    case P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}:
      X.answers(n,P.abi(P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}),sets,xs,D.wide(S.cell(S.row_at(cs,j),4n)),D.wide(root),m,False{},base)

def cells(k: Nat, +c: P.Tables, +s: P.Inner, +n: Nat, +frame: Nat, +i: Nat, +root: Nat, +j: Nat, +m: Nat) ->
  Ends(F.path(W.nested_exec(W.unroll(k,C.paced(C.step(),0n,0n,W.budgeted(B.quote(),n,0n,[]))),P.run(P.inner(s,c,frame,i,root,j)),m)),
    E.cells(k,n,S.Modulo{m},P.sets(c),P.alternatives(c),P.cells(c),D.wide(root),j),c,frame,i,root):
  match k:
    case 0n: ends(W.Trap{},None{},c,frame,i,root,s,j,{==})
    case 1n+ +h:
      +search = W.budgeted(B.quote(),n,0n,[])
      +code = C.paced(C.step(),0n,0n,search)
      +next = W.unroll(h,code)
      +ls = P.inner(s,c,frame,i,root,j)
      +seen = P.looked(c,j,ls)
      +s2 = P.beyond(c,j,ls)
      +j2 = P.there(c,j)
      +go = F.path(W.nested_exec(next,P.run(P.inner(s2,c,frame,i,root,j2)),m))
      +q = E.cells(h,n,S.Modulo{m},P.sets(c),P.alternatives(c),P.cells(c),D.wide(root),j2)
      +r = find(c,n,m,root,j)
      +f = P.called(search,c,root,j,W.shared(ls),m)
      +reply = F.path(P.answered(search,f,seen,next,m))
      same(F.path(W.nested_exec(W.rewind(code,next),P.run(ls),m)),route(Z.compare(j,0n),Nat.cmp(j,S.rows(P.cells(c))),P.stopped(ls),reply),
        E.cells(1n+h,n,S.Modulo{m},P.sets(c),P.alternatives(c),P.cells(c),D.wide(root),j),c,frame,i,root,visit(c,s,search,frame,i,root,j,next,m),
        routed(Z.compare(j,0n),Nat.cmp(j,S.rows(P.cells(c))),s,j,c,frame,i,root,reply,E.found(r,q),
          same(reply,judged(r,P.hit(seen),go),E.found(r,q),c,frame,i,root,
            Equal.trans(W.Flow,reply,F.path(P.answered(search,H.end(r),seen,next,m)),judged(r,P.hit(seen),go),
              replied(search,f,H.end(r),seen,next,m,finds(c,n,m,root,j,W.shared(ls))),decided(c,s,search,frame,i,root,j,next,m,r)),
            answers(r,s,j,c,frame,i,root,go,q,cells(h,c,s2,n,frame,i,root,j2,m)))))
