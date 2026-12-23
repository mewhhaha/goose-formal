import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./NestCode.bend as C
import ./NestFrame.bend as H
import ./NestFlow.bend as N
import ./NestReply.bend as R
import ./SelectedFlow.bend as F
import ./NestSpec.bend as L

def route(neg: Bool, +inside: Cmp, name: Bool, tag: Bool, stop: W.Flow, +hit: W.Flow, +go: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,neg,stop,Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),
    Bool.pick(W.Flow,name,Bool.pick(W.Flow,Bool.not(tag),go,hit),go),W.Trap{})))

# The visit after its call, up to the next one.
def after(child: W.Code, next: W.Code, f: W.Flow, ls: W.Locals, +m: Nat) -> W.Flow:
  F.path(W.nested_exec(C.move(child,next),W.leave(W.nested_exec(C.call_rest(),W.resume(f,ls),m)),m))

def visit(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+next: W.Code,+s: H.Shape) ->
  {F.path(W.nested_exec(C.step(child,next),H.run(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m)) ==
   route(Cmp.is_lt(Z.compare32(c,0n)),Nat.cmp(D.wide(c),S.rows(xs)),L.names(S.row_at(xs,D.wide(c)),x),L.is_kind(r,10n),
     W.Jump{1n,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),W.Plain{W.Saved{}}},
     W.Jump{2n,W.SetAt{4n,W.Flag{True{}},H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))},W.Plain{W.Saved{}}},
     after(child,next,H.called(child,a,xs,D.wide(c),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m),
       H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m)) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

def followed(+child: W.Code, +f: W.Flow, +m: Nat) ->
  {F.path(H.leave(child,f,m)) == F.path(H.leave(child,F.path(f),m)) : W.Flow}:
  +t = C.tail(child)
  +a = W.nested_exec(W.End{},W.leave(f),m)
  +b = W.nested_exec(W.End{},W.leave(F.path(f)),m)
  N.exec(C.exit(),W.leave(W.nested_exec(t,W.leave(a),m)),W.leave(W.nested_exec(t,W.leave(b),m)),m,
    N.leave(W.nested_exec(t,W.leave(a),m),W.nested_exec(t,W.leave(b),m),
      N.exec(t,W.leave(a),W.leave(b),m,N.leave(a,b,N.exec(W.End{},W.leave(f),W.leave(F.path(f)),m,F.leaving(f))))))

def done(+child: W.Code, +f: W.Flow, +m: Nat, +g: W.Flow, same: {F.path(f) == g : W.Flow}) ->
  {H.done(child,f,m) == H.done(child,g,m) : W.Flow}:
  %same : {H.done(child,f,m) == H.done(child,_,m) : W.Flow}
  %followed(child,f,m) : {H.done(child,f,m) == H.project(_) : W.Flow}
  {==}

def hit(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+row: W.Slot,+m: Nat,+child: W.Code,+s: H.Shape) ->
  {H.done(child,W.Jump{2n,W.SetAt{4n,W.Flag{True{}},H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,row,c))},W.Plain{W.Saved{}}},m) ==
   H.end(Some{True{}}) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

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
