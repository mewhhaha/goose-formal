import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./NestCode.bend as C
import ./NestFrame.bend as H
import ./NestFlow.bend as N
import ./NestReply.bend as R
import ./SelectedFlow.bend as F
import ./NestSpec.bend as L

# The locals a backedge starts from. Only the cursor has a new value.
def again(+ls: W.Locals) -> H.Shape:
  H.Again{W.get(ls,1n),W.get(ls,4n),W.get(ls,8n),W.get(ls,9n),W.get(ls,10n),W.get(ls,11n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n),W.get(ls,15n),ls}

def stepped(+a: H.ABI, +xs: List<&2,List<&2,Nat>>, +c: Nat, ls: W.Locals) -> H.Shape:
  again(W.SetAt{7n,W.Full32{S.cell(S.row_at(xs,D.wide(c)),6n)},H.looked(a,xs,c,H.looked(a,xs,c,ls))})

def move(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape, +next: W.Code) ->
  {F.path(W.nested_exec(C.move(child,next),H.run(H.looked(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c))),m)) ==
   Bool.pick(W.Flow,Cmp.is_ge(Nat.cmp(D.wide(c),S.rows(xs))),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(Nat.cmp(D.wide(c),S.rows(xs))),
     F.path(W.nested_exec(next,H.run(H.locals(stepped(a,xs,c,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),H.owner(a,xs),i,x,d,H.columns(r,at),S.cell(S.row_at(xs,D.wide(c)),6n))),m)),W.Trap{})) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

# The three calls after the walk. Each runs only after a no.
def first(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape) ->
  {F.path(W.nested_exec(C.tail(child),H.run(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m)) == F.path(W.nested_exec(A.after(17n,C.tail(child)),W.resume(H.called(child,a,xs,D.wide(S.cell(r,7n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m),H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m)) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

def second(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape) ->
  {F.path(W.nested_exec(A.after(17n,C.tail(child)),H.answer(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),Some{False{}}),m)) == F.path(W.nested_exec(A.after(18n,C.tail(child)),W.leave(W.nested_exec(W.End{},W.resume(H.called(child,a,xs,D.wide(S.cell(r,8n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m),H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m)),m)) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

def third(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape) ->
  {F.path(W.nested_exec(A.after(18n,C.tail(child)),H.answer(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),Some{False{}}),m)) == F.path(W.nested_exec(A.after(19n,C.tail(child)),W.leave(W.nested_exec(W.End{},W.resume(H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m),H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)),m)),m)) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

def close(f: W.Flow, +m: Nat) -> W.Flow:
  H.finish(W.nested_exec(C.exit(),W.leave(f),m))

def last(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape, b: Bool) ->
  {close(W.nested_exec(A.after(19n,C.tail(child)),H.answer(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),Some{b}),m),m) == H.end(Some{b}) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

def yes(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape) ->
  {close(W.nested_exec(A.after(17n,C.tail(child)),H.answer(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),Some{True{}}),m),m) == H.end(Some{True{}}) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

def also(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape) ->
  {close(W.nested_exec(A.after(18n,C.tail(child)),H.answer(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),Some{True{}}),m),m) == H.end(Some{True{}}) : W.Flow}:
  match a s:
    case H.Memory{e,q,h,more} H.Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,True{},base}: {==}
    case H.Memory{e,q,h,more} H.Opened{data,header,False{},base}: {==}

def closed(+f: W.Flow, +g: W.Flow, +m: Nat, same: {F.path(f) == F.path(g) : W.Flow}) -> {close(f,m) == close(g,m) : W.Flow}:
  +ok = N.exec(C.exit(),W.leave(f),W.leave(g),m,N.leave(f,g,same))
  %ok : {close(f,m) == H.project(_) : W.Flow}
  {==}

def left(+m: Nat, +ls: W.Locals, r: Maybe<&2,Bool>) -> {F.path(W.leave(W.nested_exec(W.End{},H.answer(ls,r),m))) == F.path(H.answer(ls,r)) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

# An arm that ends in a call leaves its answer on the stack.
def arm(+f: W.Flow, +ls: W.Locals, +m: Nat, +r: Maybe<&2,Bool>, ok: {H.finish(f) == H.end(r) : W.Flow}) ->
  {F.path(W.leave(W.nested_exec(W.End{},W.resume(f,ls),m))) == F.path(H.answer(ls,r)) : W.Flow}:
  %left(m,ls,r) : {F.path(W.leave(W.nested_exec(W.End{},W.resume(f,ls),m))) == _ : W.Flow}
  N.leave(W.nested_exec(W.End{},W.resume(f,ls),m),W.nested_exec(W.End{},H.answer(ls,r),m),
    N.exec(W.End{},W.resume(f,ls),H.answer(ls,r),m,R.call_path(f,ls,r,ok)))

def ends(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape, r9: Maybe<&2,Bool>) ->
  {close(W.nested_exec(A.after(19n,C.tail(child)),H.answer(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),r9),m),m) == H.end(r9) : W.Flow}:
  match r9:
    case None{}: {==}
    case Some{b}: last(a,xs,i,x,d,c,at,r,m,child,s,b)

def one(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape, +r8: Maybe<&2,Bool>, +r9: Maybe<&2,Bool>,
        o9: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r9) : W.Flow}) ->
  {close(W.nested_exec(A.after(18n,C.tail(child)),H.answer(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),r8),m),m) == H.end(L.either(r8,r9)) : W.Flow}:
  match r8:
    case None{}: {==}
    case Some{True{}}: also(a,xs,i,x,d,c,at,r,m,child,s)
    case Some{False{}}:
      +ls = H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)
      +f = H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)
      +g = W.leave(W.nested_exec(W.End{},W.resume(f,ls),m))
      %ends(a,xs,i,x,d,c,at,r,m,child,s,r9) : {close(W.nested_exec(A.after(18n,C.tail(child)),H.answer(ls,Some{False{}}),m),m) == _ : W.Flow}
      Equal.trans(W.Flow,close(W.nested_exec(A.after(18n,C.tail(child)),H.answer(ls,Some{False{}}),m),m),close(W.nested_exec(A.after(19n,C.tail(child)),g,m),m),
        close(W.nested_exec(A.after(19n,C.tail(child)),H.answer(ls,r9),m),m),
        closed(W.nested_exec(A.after(18n,C.tail(child)),H.answer(ls,Some{False{}}),m),W.nested_exec(A.after(19n,C.tail(child)),g,m),m,third(a,xs,i,x,d,c,at,r,m,child,s)),
        closed(W.nested_exec(A.after(19n,C.tail(child)),g,m),W.nested_exec(A.after(19n,C.tail(child)),H.answer(ls,r9),m),m,
          N.exec(A.after(19n,C.tail(child)),g,H.answer(ls,r9),m,arm(f,ls,m,r9,o9))))

def two(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape, +r7: Maybe<&2,Bool>, +r8: Maybe<&2,Bool>, +r9: Maybe<&2,Bool>,
        o8: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,8n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r8) : W.Flow}, o9: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r9) : W.Flow}) ->
  {close(W.nested_exec(A.after(17n,C.tail(child)),H.answer(H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),r7),m),m) == H.end(L.either(L.either(r7,r8),r9)) : W.Flow}:
  match r7:
    case None{}: {==}
    case Some{True{}}: yes(a,xs,i,x,d,c,at,r,m,child,s)
    case Some{False{}}:
      +ls = H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)
      +f = H.called(child,a,xs,D.wide(S.cell(r,8n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)
      +g = W.leave(W.nested_exec(W.End{},W.resume(f,ls),m))
      %one(a,xs,i,x,d,c,at,r,m,child,s,r8,r9,o9) : {close(W.nested_exec(A.after(17n,C.tail(child)),H.answer(ls,Some{False{}}),m),m) == _ : W.Flow}
      Equal.trans(W.Flow,close(W.nested_exec(A.after(17n,C.tail(child)),H.answer(ls,Some{False{}}),m),m),close(W.nested_exec(A.after(18n,C.tail(child)),g,m),m),
        close(W.nested_exec(A.after(18n,C.tail(child)),H.answer(ls,r8),m),m),
        closed(W.nested_exec(A.after(17n,C.tail(child)),H.answer(ls,Some{False{}}),m),W.nested_exec(A.after(18n,C.tail(child)),g,m),m,second(a,xs,i,x,d,c,at,r,m,child,s)),
        closed(W.nested_exec(A.after(18n,C.tail(child)),g,m),W.nested_exec(A.after(18n,C.tail(child)),H.answer(ls,r8),m),m,
          N.exec(A.after(18n,C.tail(child)),g,H.answer(ls,r8),m,arm(f,ls,m,r8,o8))))

# Leaving the walk by its own test asks the three children of the row.
def stop(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+c: Nat,+at: Nat,+r: List<&2,Nat>,+m: Nat,+child: W.Code,+s: H.Shape, +r7: Maybe<&2,Bool>, +r8: Maybe<&2,Bool>, +r9: Maybe<&2,Bool>,
        o7: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,7n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r7) : W.Flow}, o8: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,8n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r8) : W.Flow}, o9: {H.finish(H.called(child,a,xs,D.wide(S.cell(r,9n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)) == H.end(r9) : W.Flow}) ->
  {H.done(child,W.Jump{1n,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),W.Plain{W.Saved{}}},m) == H.end(L.either(L.either(r7,r8),r9)) : W.Flow}:
  +ls = H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c)
  +f = H.called(child,a,xs,D.wide(S.cell(r,7n)),x,d,H.locals(s,H.owner(a,xs),i,x,d,H.columns(r,at),c),m)
  +start = W.nested_exec(C.tail(child),H.run(ls),m)
  +g = W.resume(f,ls)
  %two(a,xs,i,x,d,c,at,r,m,child,s,r7,r8,r9,o8,o9) : {close(start,m) == _ : W.Flow}
  Equal.trans(W.Flow,close(start,m),close(W.nested_exec(A.after(17n,C.tail(child)),g,m),m),close(W.nested_exec(A.after(17n,C.tail(child)),H.answer(ls,r7),m),m),
    closed(start,W.nested_exec(A.after(17n,C.tail(child)),g,m),m,first(a,xs,i,x,d,c,at,r,m,child,s)),
    closed(W.nested_exec(A.after(17n,C.tail(child)),g,m),W.nested_exec(A.after(17n,C.tail(child)),H.answer(ls,r7),m),m,
      N.exec(A.after(17n,C.tail(child)),g,H.answer(ls,r7),m,R.call_path(f,ls,r7,o7))))
