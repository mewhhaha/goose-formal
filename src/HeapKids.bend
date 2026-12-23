import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./HeapCode.bend as C
import ./NestFrame.bend as H
import ./HeapFrame.bend as K
import ./HeapStep.bend as E
import ./NestFlow.bend as N
import ./NestReply.bend as R
import ./SelectedFlow.bend as F
import ./NestSpec.bend as L
import ./HeapSpec.bend as Q

# An operand between the test of its link and the next statement.
def judged(+k: Nat, +child: W.Code, +links: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  W.nested_exec(C.from(1n+k,child,links),W.leave(W.nested_exec(C.judge(k),f,m)),m)

def onward(+k: Nat, +child: W.Code, +links: Nat, +ls: W.Locals, +m: Nat) -> W.Flow:
  W.nested_exec(C.from(k,child,links),H.run(ls),m)

def asked(+k: Nat, +child: W.Code, +links: Nat, +c: Nat, +f: W.Flow, +ls: W.Locals, +m: Nat) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(Z.compare32(c,0n)),F.path(onward(1n+k,child,links,ls,m)),F.path(judged(k,child,links,W.resume(f,ls),m)))

def closing(+f: W.Flow, +g: W.Flow, +m: Nat, same: {F.path(f) == F.path(g) : W.Flow}) -> {K.close(f,m) == K.close(g,m) : W.Flow}:
  +ok = N.exec(C.exit(),W.leave(f),W.leave(g),m,N.leave(f,g,same))
  %ok : {K.close(f,m) == H.project(_) : W.Flow}
  {==}

def still(+f: W.Flow) -> {F.path(F.path(f)) == F.path(f) : W.Flow}:
  match f:
    case W.Fork{True{},l,r}: still(l)
    case W.Fork{False{},l,r}: still(r)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def settled(+f: W.Flow, +m: Nat, +r: W.Flow, ok: {K.close(f,m) == r : W.Flow}) -> {K.close(F.path(f),m) == r : W.Flow}:
  %ok : {K.close(F.path(f),m) == _ : W.Flow}
  closing(F.path(f),f,m,still(f))

# Skipped when the link is negative, and otherwise the answer of the call.
def picked(c: Cmp, +yes: W.Flow, +no: W.Flow, +m: Nat, +rc: Maybe<&2,Bool>, +rest: Maybe<&2,Bool>,
           oy: {K.close(yes,m) == H.end(rest) : W.Flow}, on: {K.close(no,m) == H.end(L.either(rc,rest)) : W.Flow}) ->
  {K.close(Bool.pick(W.Flow,Cmp.is_lt(c),F.path(yes),F.path(no)),m) == H.end(L.either(Q.operand(Cmp.is_ge(c),rc),rest)) : W.Flow}:
  match c:
    case LT{}: settled(yes,m,H.end(rest),oy)
    case EQ{}: settled(no,m,H.end(L.either(rc,rest)),on)
    case GT{}: settled(no,m,H.end(L.either(rc,rest)),on)

# What is left to show for one operand: its test, and a yes that leaves.
def operand(+k: Nat, +child: W.Code, +links: Nat, +c: Nat, +f: W.Flow, +ls: W.Locals, +m: Nat, +rc: Maybe<&2,Bool>, +rest: Maybe<&2,Bool>,
            test: {F.path(onward(k,child,links,ls,m)) == asked(k,child,links,c,f,ls,m) : W.Flow},
            told: {K.close(judged(k,child,links,H.answer(ls,rc),m),m) == H.end(L.either(rc,rest)) : W.Flow},
            oc: {H.finish(f) == H.end(rc) : W.Flow}, ok: {K.close(onward(1n+k,child,links,ls,m),m) == H.end(rest) : W.Flow}) ->
  {K.close(onward(k,child,links,ls,m),m) == H.end(L.either(Q.operand(Q.linked(c),rc),rest)) : W.Flow}:
  +yes = onward(1n+k,child,links,ls,m)
  +no = judged(k,child,links,W.resume(f,ls),m)
  +g = W.nested_exec(C.judge(k),W.resume(f,ls),m)
  +h = W.nested_exec(C.judge(k),H.answer(ls,rc),m)
  +go = onward(k,child,links,ls,m)
  %picked(Z.compare32(c,0n),yes,no,m,rc,rest,ok,
     Equal.trans(W.Flow,K.close(no,m),K.close(judged(k,child,links,H.answer(ls,rc),m),m),H.end(L.either(rc,rest)),
       closing(no,judged(k,child,links,H.answer(ls,rc),m),m,N.exec(C.from(1n+k,child,links),W.leave(g),W.leave(h),m,
         N.leave(g,h,N.exec(C.judge(k),W.resume(f,ls),H.answer(ls,rc),m,R.call_path(f,ls,rc,oc))))),told)) :
    {K.close(go,m) == _ : W.Flow}
  %test : {K.close(go,m) == K.close(_,m) : W.Flow}
  closing(go,F.path(go),m,Equal.sym(W.Flow,F.path(F.path(go)),F.path(go),still(go)))

def left_test(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+q: Nat,+at: Nat,+r: List<&2,Nat>,+data: W.Slot,+header: W.Slot,+top: Bool,+base: W.Locals,+child: W.Code,+links: Nat) ->
  {F.path(onward(44n,child,links,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m)) == asked(44n,child,links,S.cell(r,7n),H.called(child,a,xs,D.wide(S.cell(r,7n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m) : W.Flow}:
  match a top:
    case H.Memory{e,p,h,more} True{}: {==}
    case H.Memory{e,p,h,more} False{}: {==}

def left_told(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+q: Nat,+at: Nat,+r: List<&2,Nat>,+data: W.Slot,+header: W.Slot,+top: Bool,+base: W.Locals,+child: W.Code,+links: Nat,rc: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>,
              ok: {K.close(onward(45n,child,links,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),m) == H.end(rest) : W.Flow}) ->
  {K.close(judged(44n,child,links,H.answer(K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),rc),m),m) == H.end(L.either(rc,rest)) : W.Flow}:
  match a top rc:
    case _ _ None{}: {==}
    case _ _ Some{False{}}: ok
    case H.Memory{e,p,h,more} True{} Some{True{}}: {==}
    case H.Memory{e,p,h,more} False{} Some{True{}}: {==}

def right_test(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+q: Nat,+at: Nat,+r: List<&2,Nat>,+data: W.Slot,+header: W.Slot,+top: Bool,+base: W.Locals,+child: W.Code,+links: Nat) ->
  {F.path(onward(45n,child,links,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m)) == asked(45n,child,links,S.cell(r,8n),H.called(child,a,xs,D.wide(S.cell(r,8n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m) : W.Flow}:
  match a top:
    case H.Memory{e,p,h,more} True{}: {==}
    case H.Memory{e,p,h,more} False{}: {==}

def right_told(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+q: Nat,+at: Nat,+r: List<&2,Nat>,+data: W.Slot,+header: W.Slot,+top: Bool,+base: W.Locals,+child: W.Code,+links: Nat,rc: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>,
              ok: {K.close(onward(46n,child,links,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),m) == H.end(rest) : W.Flow}) ->
  {K.close(judged(45n,child,links,H.answer(K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),rc),m),m) == H.end(L.either(rc,rest)) : W.Flow}:
  match a top rc:
    case _ _ None{}: {==}
    case _ _ Some{False{}}: ok
    case H.Memory{e,p,h,more} True{} Some{True{}}: {==}
    case H.Memory{e,p,h,more} False{} Some{True{}}: {==}

def third_test(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+q: Nat,+at: Nat,+r: List<&2,Nat>,+data: W.Slot,+header: W.Slot,+top: Bool,+base: W.Locals,+child: W.Code,+links: Nat) ->
  {F.path(onward(46n,child,links,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m)) == asked(46n,child,links,S.cell(r,9n),H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m) : W.Flow}:
  match a top:
    case H.Memory{e,p,h,more} True{}: {==}
    case H.Memory{e,p,h,more} False{}: {==}

def third_told(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+q: Nat,+at: Nat,+r: List<&2,Nat>,+data: W.Slot,+header: W.Slot,+top: Bool,+base: W.Locals,+child: W.Code,+links: Nat,rc: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>,
              ok: {K.close(onward(47n,child,links,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),m) == H.end(rest) : W.Flow}) ->
  {K.close(judged(46n,child,links,H.answer(K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),rc),m),m) == H.end(L.either(rc,rest)) : W.Flow}:
  match a top rc:
    case _ _ None{}: {==}
    case _ _ Some{False{}}: ok
    case H.Memory{e,p,h,more} True{} Some{True{}}: {==}
    case H.Memory{e,p,h,more} False{} Some{True{}}: {==}

# After the operands the walk starts at the first child.
def begins(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+q: Nat,+at: Nat,+r: List<&2,Nat>,+data: W.Slot,+header: W.Slot,+top: Bool,+base: W.Locals,+child: W.Code,+links: Nat) ->
  {F.path(onward(47n,child,links,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m)) ==
   F.path(K.leave(W.nested_exec(W.unroll(links,C.linked(child)),H.run(K.locals(K.Opened{q,H.columns(r,at),data,header,top,base},H.owner(a,xs),i,x,d,S.cell(r,4n))),m),m)) : W.Flow}:
  match a top:
    case H.Memory{e,p,h,more} True{}: {==}
    case H.Memory{e,p,h,more} False{}: {==}

# The operands and the walk of one call, once each has its answer.
def kids(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+q: Nat,+at: Nat,+r: List<&2,Nat>,+data: W.Slot,+header: W.Slot,+top: Bool,+base: W.Locals,+child: W.Code,+links: Nat,
         +r7: Maybe<&2,Bool>, +r8: Maybe<&2,Bool>, +r9: Maybe<&2,Bool>, +rw: Maybe<&2,Bool>,
         o7: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,7n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m)) == H.end(r7) : W.Flow},
         o8: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,8n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m)) == H.end(r8) : W.Flow},
         o9: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m)) == H.end(r9) : W.Flow},
         ow: {K.done(W.nested_exec(W.unroll(links,C.linked(child)),H.run(K.locals(K.Opened{q,H.columns(r,at),data,header,top,base},H.owner(a,xs),i,x,d,S.cell(r,4n))),m),m) == H.end(rw) : W.Flow}) ->
  {K.close(onward(44n,child,links,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),m) ==
   H.end(L.either(Q.operand(Q.linked(S.cell(r,7n)),r7),L.either(Q.operand(Q.linked(S.cell(r,8n)),r8),L.either(Q.operand(Q.linked(S.cell(r,9n)),r9),rw)))) : W.Flow}:
  +ls = K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base)
  +walk = W.nested_exec(W.unroll(links,C.linked(child)),H.run(K.locals(K.Opened{q,H.columns(r,at),data,header,top,base},H.owner(a,xs),i,x,d,S.cell(r,4n))),m)
  +t9 = L.either(Q.operand(Q.linked(S.cell(r,9n)),r9),rw)
  +t8 = L.either(Q.operand(Q.linked(S.cell(r,8n)),r8),t9)
  +w = Equal.trans(W.Flow,K.close(onward(47n,child,links,ls,m),m),K.done(walk,m),H.end(rw),
    closing(onward(47n,child,links,ls,m),K.leave(walk,m),m,begins(a,xs,i,x,d,m,q,at,r,data,header,top,base,child,links)),ow)
  +k9 = operand(46n,child,links,S.cell(r,9n),H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),ls,m,r9,rw,third_test(a,xs,i,x,d,m,q,at,r,data,header,top,base,child,links),third_told(a,xs,i,x,d,m,q,at,r,data,header,top,base,child,links,r9,rw,w),o9,w)
  +k8 = operand(45n,child,links,S.cell(r,8n),H.called(child,a,xs,D.wide(S.cell(r,8n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),ls,m,r8,t9,right_test(a,xs,i,x,d,m,q,at,r,data,header,top,base,child,links),right_told(a,xs,i,x,d,m,q,at,r,data,header,top,base,child,links,r8,t9,k9),o8,k9)
  operand(44n,child,links,S.cell(r,7n),H.called(child,a,xs,D.wide(S.cell(r,7n)),x,d,K.ready(H.owner(a,xs),i,x,d,q,H.columns(r,at),data,header,top,base),m),ls,m,r7,t8,left_test(a,xs,i,x,d,m,q,at,r,data,header,top,base,child,links),left_told(a,xs,i,x,d,m,q,at,r,data,header,top,base,child,links,r7,t8,k8),o7,k8)
