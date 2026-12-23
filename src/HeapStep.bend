import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./HeapCode.bend as C
import ./NestFrame.bend as H
import ./HeapFrame.bend as K
import ./NestFlow.bend as N
import ./NestReply.bend as R
import ./SelectedFlow.bend as F
import ./NestSpec.bend as L
import ./HeapSpec.bend as Q

# The visit after its call, up to the next one.
def after(child: W.Code, next: W.Code, f: W.Flow, ls: W.Locals, +m: Nat) -> W.Flow:
  F.path(W.nested_exec(C.move(child,next),W.leave(W.nested_exec(C.call_rest(),W.resume(f,ls),m)),m))

def visit(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+m: Nat,+child: W.Code,+next: W.Code,+s: K.Shape) ->
  {F.path(W.nested_exec(C.step(child,next),H.run(K.locals(s,H.owner(a,xs),i,x,d,c)),m)) ==
   Bool.pick(W.Flow,Cmp.is_lt(Z.compare32(c,0n)),W.Jump{1n,K.locals(s,H.owner(a,xs),i,x,d,c),W.Plain{W.Saved{}}},
     after(child,next,H.called(child,a,xs,D.wide(c),x,d,K.locals(s,H.owner(a,xs),i,x,d,c),m),K.locals(s,H.owner(a,xs),i,x,d,c),m)) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} K.Again{s1,s4,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} K.Opened{kind,row,data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} K.Opened{kind,row,data,header,False{},base}: {==}

def move(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+m: Nat,+child: W.Code,+next: W.Code,+s: K.Shape) ->
  {F.path(W.nested_exec(C.move(child,next),H.run(K.locals(s,H.owner(a,xs),i,x,d,c)),m)) ==
   Bool.pick(W.Flow,Cmp.is_ge(Nat.cmp(D.wide(c),S.rows(xs))),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),
     F.path(W.nested_exec(next,H.run(K.locals(K.stepped(a,xs,c,K.locals(s,H.owner(a,xs),i,x,d,c)),H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,D.wide(c)),6n))),m)),W.Trap{})) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} K.Again{s1,s4,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} K.Opened{kind,row,data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} K.Opened{kind,row,data,header,False{},base}: {==}

def followed(+f: W.Flow, +m: Nat) -> {F.path(W.nested_exec(C.exit(),W.leave(K.leave(f,m)),m)) == F.path(W.nested_exec(C.exit(),W.leave(K.leave(F.path(f),m)),m)) : W.Flow}:
  +a = W.nested_exec(W.End{},W.leave(f),m)
  +b = W.nested_exec(W.End{},W.leave(F.path(f)),m)
  N.exec(C.exit(),W.leave(K.leave(f,m)),W.leave(K.leave(F.path(f),m)),m,N.leave(K.leave(f,m),K.leave(F.path(f),m),
    N.exec(C.tail(),W.leave(a),W.leave(b),m,N.leave(a,b,N.exec(W.End{},W.leave(f),W.leave(F.path(f)),m,F.leaving(f))))))

def done(+f: W.Flow, +m: Nat, +g: W.Flow, same: {F.path(f) == g : W.Flow}) -> {K.done(f,m) == K.done(g,m) : W.Flow}:
  %same : {K.done(f,m) == K.done(_,m) : W.Flow}
  %followed(f,m) : {K.done(f,m) == H.project(_) : W.Flow}
  {==}

def hit(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+m: Nat,+s: K.Shape) ->
  {K.done(W.Jump{2n,W.SetAt{4n,W.Flag{True{}},K.locals(s,H.owner(a,xs),i,x,d,c)},W.Plain{W.Saved{}}},m) == H.end(Some{True{}}) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} K.Again{s1,s4,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} K.Opened{kind,row,data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} K.Opened{kind,row,data,header,False{},base}: {==}

def stop(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+m: Nat,+s: K.Shape) ->
  {K.done(W.Jump{1n,K.locals(s,H.owner(a,xs),i,x,d,c),W.Plain{W.Saved{}}},m) == H.end(Some{False{}}) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} K.Again{s1,s4,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} K.Opened{kind,row,data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} K.Opened{kind,row,data,header,False{},base}: {==}

def moved(+child: W.Code, +next: W.Code, +ls: W.Locals, +m: Nat, r: Maybe<&2,Bool>) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{True{}}: W.Jump{2n,W.SetAt{4n,W.Flag{True{}},ls},W.Plain{W.Saved{}}}
    case Some{False{}}: F.path(W.nested_exec(C.move(child,next),H.run(ls),m))

def answered(+child: W.Code, +next: W.Code, +ls: W.Locals, +m: Nat, r: Maybe<&2,Bool>) ->
  {F.path(W.nested_exec(C.move(child,next),W.leave(W.nested_exec(C.call_rest(),H.answer(ls,r),m)),m)) == moved(child,next,ls,m,r) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{True{}}: {==}
    case Some{False{}}: {==}

def after_is(+child: W.Code, +next: W.Code, +f: W.Flow, +ls: W.Locals, +m: Nat, +r: Maybe<&2,Bool>, ok: {H.finish(f) == H.end(r) : W.Flow}) ->
  {after(child,next,f,ls,m) == moved(child,next,ls,m,r) : W.Flow}:
  %answered(child,next,ls,m,r) : {after(child,next,f,ls,m) == _ : W.Flow}
  +g = H.answer(ls,r)
  N.exec(C.move(child,next),W.leave(W.nested_exec(C.call_rest(),W.resume(f,ls),m)),W.leave(W.nested_exec(C.call_rest(),g,m)),m,
    N.leave(W.nested_exec(C.call_rest(),W.resume(f,ls),m),W.nested_exec(C.call_rest(),g,m),
      N.exec(C.call_rest(),W.resume(f,ls),g,m,R.call_path(f,ls,r,ok))))

# The rest of a visit, which reads the row that its call has searched.
def onward(+inside: Cmp, +next: W.Flow, +m: Nat, +rn: Maybe<&2,Bool>, ok: {K.done(next,m) == H.end(rn) : W.Flow}) ->
  {K.done(Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),F.path(next),W.Trap{})),m) ==
   H.end(L.within(Cmp.is_lt(inside),rn)) : W.Flow}:
  match inside:
    case LT{}:
      %ok : {K.done(F.path(next),m) == _ : W.Flow}
      Equal.sym(W.Flow,K.done(next,m),K.done(F.path(next),m),done(next,m,F.path(next),{==}))
    case EQ{}: {==}
    case GT{}: {==}

def went(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+m: Nat,+child: W.Code,+next: W.Code,+s: K.Shape, +rc: Maybe<&2,Bool>, +rn: Maybe<&2,Bool>,
         ok: {K.done(W.nested_exec(next,H.run(K.locals(K.stepped(a,xs,c,K.locals(s,H.owner(a,xs),i,x,d,c)),H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,D.wide(c)),6n))),m),m) == H.end(rn) : W.Flow}) ->
  {K.done(moved(child,next,K.locals(s,H.owner(a,xs),i,x,d,c),m,rc),m) == H.end(L.either(rc,L.within(Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),rn))) : W.Flow}:
  match rc:
    case None{}: {==}
    case Some{True{}}: hit(a,xs,i,x,d,c,m,s)
    case Some{False{}}:
      +ls = K.locals(s,H.owner(a,xs),i,x,d,c)
      +go = W.nested_exec(next,H.run(K.locals(K.stepped(a,xs,c,ls),H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,D.wide(c)),6n))),m)
      %onward(Nat.cmp(D.wide(c),S.rows(xs)),go,m,rn,ok) : {K.done(F.path(W.nested_exec(C.move(child,next),H.run(ls),m)),m) == _ : W.Flow}
      %move(a,xs,i,x,d,c,m,child,next,s) : {K.done(F.path(W.nested_exec(C.move(child,next),H.run(ls),m)),m) == K.done(_,m) : W.Flow}
      {==}

def choose(more: Cmp, +stop: W.Flow, +go: W.Flow, +m: Nat, +inside: Bool, +rc: Maybe<&2,Bool>, +rn: Maybe<&2,Bool>,
           os: {K.done(stop,m) == H.end(Some{False{}}) : W.Flow}, og: {K.done(go,m) == H.end(L.either(rc,L.within(inside,rn))) : W.Flow}) ->
  {K.done(Bool.pick(W.Flow,Cmp.is_lt(more),stop,go),m) == H.end(Q.visit(Cmp.is_ge(more),inside,rc,rn)) : W.Flow}:
  match more:
    case LT{}: os
    case EQ{}: og
    case GT{}: og

# One visit, once its call and the next visit are known.
def turn(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+m: Nat,+child: W.Code,+next: W.Code,+s: K.Shape, +rc: Maybe<&2,Bool>, +rn: Maybe<&2,Bool>,
         oc: {H.finish(H.called(child,a,xs,D.wide(c),x,d,K.locals(s,H.owner(a,xs),i,x,d,c),m)) == H.end(rc) : W.Flow},
         on: {K.done(W.nested_exec(next,H.run(K.locals(K.stepped(a,xs,c,K.locals(s,H.owner(a,xs),i,x,d,c)),H.owner(a,xs),i,x,d,S.cell(S.row_at(xs,D.wide(c)),6n))),m),m) == H.end(rn) : W.Flow}) ->
  {K.done(W.nested_exec(C.step(child,next),H.run(K.locals(s,H.owner(a,xs),i,x,d,c)),m),m) ==
   H.end(Q.visit(Q.linked(c),Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),rc,rn)) : W.Flow}:
  +ls = K.locals(s,H.owner(a,xs),i,x,d,c)
  +f = W.nested_exec(C.step(child,next),H.run(ls),m)
  +stop1 : W.Flow = W.Jump{1n,ls,W.Plain{W.Saved{}}}
  +call = H.called(child,a,xs,D.wide(c),x,d,ls,m)
  +go = after(child,next,call,ls,m)
  %choose(Z.compare32(c,0n),stop1,go,m,Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),rc,rn,stop(a,xs,i,x,d,c,m,s),
    %Equal.sym(W.Flow,go,moved(child,next,ls,m,rc),after_is(child,next,call,ls,m,rc,oc)) :
      {K.done(_,m) == H.end(L.either(rc,L.within(Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),rn))) : W.Flow}
    went(a,xs,i,x,d,c,m,child,next,s,rc,rn,on)) : {K.done(f,m) == _ : W.Flow}
  done(f,m,Bool.pick(W.Flow,Cmp.is_lt(Z.compare32(c,0n)),stop1,go),visit(a,xs,i,x,d,c,m,child,next,s))
