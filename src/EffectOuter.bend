import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./NestFlow.bend as N
import ./BINDINGS.bend as B
import ./EffectSpec.bend as E
import ./EffectCode.bend as C
import ./EffectFrame.bend as P
import ./EffectInner.bend as V

def within(inside: Cmp, go: W.Flow) -> W.Flow:
  +inside = inside
  Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),go,W.Trap{}))

# The alternative is skipped unless its root names the frame.
def matching(+none: Cmp, +there: Cmp, +same: Cmp, +seen: Cmp, +stay: W.Flow, skip: W.Flow, go: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Bool.not(Cmp.is_eq(none)),within(there,Bool.pick(W.Flow,Bool.not(Cmp.is_eq(same)),skip,within(seen,go))),stay)

def onward(+c: P.Tables, +frame: Nat, +i: Nat, +ls: W.Locals, +next: W.Code, +m: Nat) -> W.Flow:
  within(Nat.cmp(D.wide(i),S.rows(P.alternatives(c))),
    F.path(W.nested_exec(next,P.run(P.outer(P.outer_again(P.advanced(c,i,ls)),P.record(0n,c),frame,P.following(c,i))),m)))

def root(c: P.Tables, i: Nat) -> Nat:
  S.cell(S.row_at(P.alternatives(c),D.wide(i)),0n)

def first(c: P.Tables, frame: Nat) -> Nat:
  S.cell(S.row_at(P.frames(c),frame),16n)

# One visit, up to the inner loop. The loop is not opened.
def visit(+c: P.Tables, +s: P.Outer, +visits: Nat, +search: W.Code, +frame: Nat, +i: Nat, +next: W.Code, +m: Nat) ->
  {F.path(W.nested_exec(W.rewind(C.paced(C.turn(),visits,0n,search),next),P.run(P.outer(s,P.record(0n,c),frame,i)),m)) ==
   V.route(Z.compare32(i,0n),Nat.cmp(D.wide(i),S.rows(P.alternatives(c))),P.stopped(P.outer(s,P.record(0n,c),frame,i)),
     matching(Nat.cmp(root(c,i),0n),Nat.cmp(D.wide(root(c,i)),S.rows(P.roots(c))),Nat.cmp(E.wide(P.roots(c),D.wide(root(c,i)),1n),frame),
       Nat.cmp(frame,S.rows(P.frames(c))),
       onward(c,frame,i,P.chosen(c,i,root(c,i),P.outer(s,P.record(0n,c),frame,i)),next,m),
       onward(c,frame,i,P.rooted(c,root(c,i),P.chosen(c,i,root(c,i),P.outer(s,P.record(0n,c),frame,i))),next,m),
       F.path(P.left(visits,search,W.nested_exec(W.unroll(visits,C.paced(C.step(),0n,0n,search)),
         P.run(P.inner(P.Enter{s},c,frame,i,root(c,i),first(c,frame))),m),next,m)))) : W.Flow}:
  match c s:
    case P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.First{s8,t5,s1}: {==}
    case P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} P.Again{s1,s3,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}

def settled(+visits: Nat, +search: W.Code, +f: W.Flow, +next: W.Code, +m: Nat) ->
  {F.path(P.left(visits,search,f,next,m)) == F.path(P.left(visits,search,F.path(f),next,m)) : W.Flow}:
  +g = F.path(f)
  +a = W.nested_exec(W.End{},W.leave(f),m)
  +b = W.nested_exec(W.End{},W.leave(g),m)
  +t = A.after(44n,C.paced(C.choice(),visits,0n,search))
  +a1 = W.nested_exec(t,W.leave(a),m)
  +b1 = W.nested_exec(t,W.leave(b),m)
  N.exec(W.rewind(A.after(42n,C.paced(C.turn(),visits,0n,search)),next),W.leave(a1),W.leave(b1),m,N.leave(a1,b1,
    N.exec(t,W.leave(a),W.leave(b),m,N.leave(a,b,N.exec(W.End{},W.leave(f),W.leave(g),m,F.leaving(f))))))

# What an alternative does with the answer of its inner walk.
def closing(r: E.Answer(), +ls: W.Locals, go: W.Flow) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{True{}}: P.met(ls)
    case Some{False{}}: go

def closed(+c: P.Tables, +r: E.Answer(), +s: P.Inner, +visits: Nat, +search: W.Code, +frame: Nat, +i: Nat, +root: Nat, +j: Nat, +next: W.Code, +m: Nat) ->
  {F.path(P.left(visits,search,P.ended(r,c,s,frame,i,root,j),next,m)) ==
   closing(r,W.SetAt{3n,W.Flag{True{}},P.looked(c,j,P.inner(s,c,frame,i,root,j))},onward(c,frame,i,P.inner(s,c,frame,i,root,j),next,m)) : W.Flow}:
  match c r s:
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} None{} _: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{True{}} _: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{False{}} P.Back{s1,s3,s7,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{False{}} P.Enter{P.First{s8,t5,s1}}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{False{}} P.Enter{P.Again{s1,s3,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}}: {==}

# The outer loop ends in some visit, in the way its walk answers.
def Ends(+f: W.Flow, +r: E.Answer(), +c: P.Tables, +frame: Nat) -> Type:
  (&l:P.Last -> {f == P.over(r,c,frame,l) : W.Flow})

def failed(+c: P.Tables, +frame: Nat) -> Ends(W.Trap{},None{},c,frame):
  (P.Last{P.First{W.Unknown{},W.Unknown{},W.Unknown{}},0n,P.Enter{P.First{W.Unknown{},W.Unknown{},W.Unknown{}}},0n,0n,0n},{==})

def routed(more: Cmp, inside: Cmp, +s: P.Outer, +i: Nat, +c: P.Tables, +frame: Nat, +f: W.Flow, +q: E.Answer(), go: @yes: {inside == LT{} : Cmp} -> Ends(f,q,c,frame)) ->
  Ends(V.route(more,inside,P.stopped(P.outer(s,P.record(0n,c),frame,i)),f),Bool.pick(E.Answer(),Cmp.is_ge(more),E.need(Cmp.is_lt(inside),q),Some{False{}}),c,frame):
  match more inside:
    case LT{} _: (P.Last{s,i,P.Enter{s},0n,0n,0n},{==})
    case EQ{} LT{}: go({==})
    case EQ{} EQ{}: failed(c,frame)
    case EQ{} GT{}: failed(c,frame)
    case GT{} LT{}: go({==})
    case GT{} EQ{}: failed(c,frame)
    case GT{} GT{}: failed(c,frame)

def matched(none: Cmp, there: Cmp, same: Cmp, seen: Cmp, +stay: W.Flow, +skip: W.Flow, +go: W.Flow, +w: E.Answer(), +q: E.Answer(), +c: P.Tables, +frame: Nat,
            a: Ends(stay,q,c,frame), b: Ends(skip,q,c,frame), d: Ends(go,E.either(w,q),c,frame)) ->
  Ends(matching(none,there,same,seen,stay,skip,go),Bool.pick(E.Answer(),Bool.not(Cmp.is_eq(none)),E.need(Cmp.is_lt(there),
    Bool.pick(E.Answer(),Cmp.is_eq(same),E.either(E.need(Cmp.is_lt(seen),w),q),q)),q),c,frame):
  match none there same seen:
    case EQ{} _ _ _: a
    case LT{} EQ{} _ _: failed(c,frame)
    case LT{} GT{} _ _: failed(c,frame)
    case LT{} LT{} LT{} _: b
    case LT{} LT{} GT{} _: b
    case LT{} LT{} EQ{} LT{}: d
    case LT{} LT{} EQ{} EQ{}: failed(c,frame)
    case LT{} LT{} EQ{} GT{}: failed(c,frame)
    case GT{} EQ{} _ _: failed(c,frame)
    case GT{} GT{} _ _: failed(c,frame)
    case GT{} LT{} LT{} _: b
    case GT{} LT{} GT{} _: b
    case GT{} LT{} EQ{} LT{}: d
    case GT{} LT{} EQ{} EQ{}: failed(c,frame)
    case GT{} LT{} EQ{} GT{}: failed(c,frame)

def same(+f: W.Flow, +g: W.Flow, +r: E.Answer(), +c: P.Tables, +frame: Nat, eq: {f == g : W.Flow}, go: Ends(g,r,c,frame)) -> Ends(f,r,c,frame):
  %Equal.sym(W.Flow,f,g,eq) : Ends(_,r,c,frame)
  go

def proceeds(+c: P.Tables, +frame: Nat, +i: Nat, +ls: W.Locals, +next: W.Code, +m: Nat, +q: E.Answer(), yes: {Nat.cmp(D.wide(i),S.rows(P.alternatives(c))) == LT{} : Cmp},
             go: @s: P.Outer -> Ends(F.path(W.nested_exec(next,P.run(P.outer(s,P.record(0n,c),frame,P.following(c,i))),m)),q,c,frame)) ->
  Ends(onward(c,frame,i,ls,next,m),q,c,frame):
  %Equal.sym(Cmp,Nat.cmp(D.wide(i),S.rows(P.alternatives(c))),LT{},yes) :
    Ends(within(_,F.path(W.nested_exec(next,P.run(P.outer(P.outer_again(P.advanced(c,i,ls)),P.record(0n,c),frame,P.following(c,i))),m))),q,c,frame)
  go(P.outer_again(P.advanced(c,i,ls)))

def finished(w: E.Answer(), +c: P.Tables, +frame: Nat, +i: Nat, +t: P.Inner, +root: Nat, +j: Nat, +next: W.Code, +m: Nat, +q: E.Answer(),
             yes: {Nat.cmp(D.wide(i),S.rows(P.alternatives(c))) == LT{} : Cmp},
             go: @s: P.Outer -> Ends(F.path(W.nested_exec(next,P.run(P.outer(s,P.record(0n,c),frame,P.following(c,i))),m)),q,c,frame)) ->
  Ends(closing(w,W.SetAt{3n,W.Flag{True{}},P.looked(c,j,P.inner(t,c,frame,i,root,j))},onward(c,frame,i,P.inner(t,c,frame,i,root,j),next,m)),E.either(w,q),c,frame):
  match w:
    case None{}: failed(c,frame)
    case Some{True{}}: (P.Last{P.First{W.Unknown{},W.Unknown{},W.Unknown{}},0n,t,i,root,j},{==})
    case Some{False{}}: proceeds(c,frame,i,P.inner(t,c,frame,i,root,j),next,m,q,yes,go)

def located(+visits: Nat, +search: W.Code, +f: W.Flow, +w: E.Answer(), +c: P.Tables, +frame: Nat, +i: Nat, +root: Nat, +next: W.Code, +m: Nat, +q: E.Answer(),
            +t: P.Inner, +j: Nat, ok: {F.path(f) == P.ended(w,c,t,frame,i,root,j) : W.Flow}, yes: {Nat.cmp(D.wide(i),S.rows(P.alternatives(c))) == LT{} : Cmp},
            go: @s: P.Outer -> Ends(F.path(W.nested_exec(next,P.run(P.outer(s,P.record(0n,c),frame,P.following(c,i))),m)),q,c,frame)) ->
  Ends(F.path(P.left(visits,search,f,next,m)),E.either(w,q),c,frame):
  +e = P.ended(w,c,t,frame,i,root,j)
  +ls = P.inner(t,c,frame,i,root,j)
  +whole = F.path(P.left(visits,search,f,next,m))
  +g = closing(w,W.SetAt{3n,W.Flag{True{}},P.looked(c,j,ls)},onward(c,frame,i,ls,next,m))
  same(whole,g,E.either(w,q),c,frame,
    Equal.trans(W.Flow,whole,F.path(P.left(visits,search,e,next,m)),g,
      (%ok : {whole == F.path(P.left(visits,search,_,next,m)) : W.Flow} settled(visits,search,f,next,m)),closed(c,w,t,visits,search,frame,i,root,j,next,m)),
    finished(w,c,frame,i,t,root,j,next,m,q,yes,go))

# The answer of the inner walk, whichever visit gave it.
def nested(+visits: Nat, +search: W.Code, +f: W.Flow, +w: E.Answer(), +c: P.Tables, +frame: Nat, +i: Nat, +root: Nat, +next: W.Code, +m: Nat, +q: E.Answer(),
           inner: V.Ends(F.path(f),w,c,frame,i,root), yes: {Nat.cmp(D.wide(i),S.rows(P.alternatives(c))) == LT{} : Cmp},
           go: @s: P.Outer -> Ends(F.path(W.nested_exec(next,P.run(P.outer(s,P.record(0n,c),frame,P.following(c,i))),m)),q,c,frame)) ->
  Ends(F.path(P.left(visits,search,f,next,m)),E.either(w,q),c,frame):
  (t,rest) = inner
  (j,ok) = rest
  located(visits,search,f,w,c,frame,i,root,next,m,q,t,j,ok,yes,go)

def walked(k: Nat, +c: P.Tables, +visits: Nat, +n: Nat, +frame: Nat, +i: Nat, +m: Nat) -> E.Answer():
  E.alternatives(k,visits,n,S.Modulo{m},P.roots(c),P.sets(c),P.alternatives(c),P.cells(c),P.frames(c),frame,i)

def alternatives(k: Nat, +c: P.Tables, +s: P.Outer, +visits: Nat, +n: Nat, +frame: Nat, +i: Nat, +m: Nat) ->
  Ends(F.path(W.nested_exec(W.unroll(k,C.paced(C.turn(),visits,0n,W.budgeted(B.quote(),n,0n,[]))),P.run(P.outer(s,P.record(0n,c),frame,i)),m)),
    walked(k,c,visits,n,frame,i,m),c,frame):
  match k:
    case 0n: failed(c,frame)
    case 1n+ +h:
      +search = W.budgeted(B.quote(),n,0n,[])
      +code = C.paced(C.turn(),visits,0n,search)
      +next = W.unroll(h,code)
      +ls = P.outer(s,P.record(0n,c),frame,i)
      +x = root(c,i)
      +j = first(c,frame)
      +q = walked(h,c,visits,n,frame,P.following(c,i),m)
      +w = E.cells(visits,n,S.Modulo{m},P.sets(c),P.alternatives(c),P.cells(c),D.wide(x),j)
      +f = W.nested_exec(W.unroll(visits,C.paced(C.step(),0n,0n,search)),P.run(P.inner(P.Enter{s},c,frame,i,x,j)),m)
      +inside = Nat.cmp(D.wide(i),S.rows(P.alternatives(c)))
      +none = Nat.cmp(x,0n)
      +there = Nat.cmp(D.wide(x),S.rows(P.roots(c)))
      +names = Nat.cmp(E.wide(P.roots(c),D.wide(x),1n),frame)
      +seen = Nat.cmp(frame,S.rows(P.frames(c)))
      +near = P.chosen(c,i,x,ls)
      +far = P.rooted(c,x,near)
      +body = matching(none,there,names,seen,onward(c,frame,i,near,next,m),onward(c,frame,i,far,next,m),F.path(P.left(visits,search,f,next,m)))
      +r = Bool.pick(E.Answer(),Bool.not(Cmp.is_eq(none)),E.need(Cmp.is_lt(there),Bool.pick(E.Answer(),Cmp.is_eq(names),E.either(E.need(Cmp.is_lt(seen),w),q),q)),q)
      same(F.path(W.nested_exec(W.rewind(code,next),P.run(ls),m)),V.route(Z.compare32(i,0n),inside,P.stopped(ls),body),walked(1n+h,c,visits,n,frame,i,m),c,frame,
        visit(c,s,visits,search,frame,i,next,m),
        routed(Z.compare32(i,0n),inside,s,i,c,frame,body,r,+yes => matched(none,there,names,seen,onward(c,frame,i,near,next,m),onward(c,frame,i,far,next,m),
          F.path(P.left(visits,search,f,next,m)),w,q,c,frame,
          proceeds(c,frame,i,near,next,m,q,yes,+s2 => alternatives(h,c,s2,visits,n,frame,P.following(c,i),m)),
          proceeds(c,frame,i,far,next,m,q,yes,+s2 => alternatives(h,c,s2,visits,n,frame,P.following(c,i),m)),
          nested(visits,search,f,w,c,frame,i,x,next,m,q,V.cells(visits,c,P.Enter{s},n,frame,i,x,j,m),yes,
            +s2 => alternatives(h,c,s2,visits,n,frame,P.following(c,i),m)))))
