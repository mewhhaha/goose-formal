import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./NestFlow.bend as N
import ./BINDINGS.bend as B
import ./IntervalSpec.bend as L
import ./IntervalCode.bend as C
import ./IntervalFrame.bend as H

def stopped(ls: W.Locals) -> W.Flow:
  W.Jump{1n,ls,W.Plain{W.Saved{}}}

def hit(d: Nat, j: Nat, ls: W.Locals) -> W.Flow:
  W.Jump{d,W.SetAt{3n,W.Long{j},ls},W.Plain{W.Saved{}}}

def route(more: Cmp, +inside: Cmp, found: Bool, stop: W.Flow, +yes: W.Flow, +no: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(more),stop,Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),
    Bool.pick(W.Flow,Bool.not(found),no,yes),W.Trap{})))

# One visit of the loop in order.
def visit(+a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +x: Nat, +f: Nat, +c: Nat, +i: Nat, +m: Nat, +next: W.Code, +s: H.Shape) ->
  {F.path(W.nested_exec(W.rewind(C.linked(C.turn()),next),H.run(H.scanning(s,H.owner(a,sets,xs),x,f,c,i)),m)) ==
   route(Z.compare(i,c),Nat.cmp(L.plus(f,i),S.rows(xs)),Nat.is_eq(L.key(xs,L.plus(f,i)),x),stopped(H.scanning(s,H.owner(a,sets,xs),x,f,c,i)),
     hit(3n,L.plus(f,i),H.looked(a,sets,xs,L.plus(f,i),i,H.scanning(s,H.owner(a,sets,xs),x,f,c,i))),
     F.path(W.nested_exec(next,H.run(H.scanning(H.again(W.SetAt{6n,W.Long{L.plus(i,1n)},H.looked(a,sets,xs,L.plus(f,i),i,H.scanning(s,H.owner(a,sets,xs),x,f,c,i))}),
       H.owner(a,sets,xs),x,f,c,L.plus(i,1n))),m))) : W.Flow}:
  match a s:
    case B.Memory{r,d,e,first,columns,more} H.Again{s1,s3,s5,s7,s8,s9,s10,s12,s13,s14,s15,base}: {==}
    case B.Memory{r,d,e,first,columns,more} H.Opened{s4,s5,s6,s12,t12,set,True{},base}: {==}
    case B.Memory{r,d,e,first,columns,more} H.Opened{s4,s5,s6,s12,t12,set,False{},base}: {==}

def scanned(+n: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  H.finish(H.scanned(n,f,m))

def after(+n: Nat, +f: W.Flow, +m: Nat) -> {F.path(H.scanned(n,f,m)) == F.path(H.scanned(n,F.path(f),m)) : W.Flow}:
  +g = F.path(f)
  +a = W.nested_exec(W.End{},W.leave(f),m)
  +b = W.nested_exec(W.End{},W.leave(g),m)
  +t = C.rest(n,9n,C.short())
  +a1 = W.nested_exec(t,W.leave(a),m)
  +b1 = W.nested_exec(t,W.leave(b),m)
  +u = C.rest(n,72n,C.main())
  N.exec(C.rest(n,3n,B.quote()),W.leave(W.nested_exec(u,W.leave(a1),m)),W.leave(W.nested_exec(u,W.leave(b1),m)),m,
    N.leave(W.nested_exec(u,W.leave(a1),m),W.nested_exec(u,W.leave(b1),m),N.exec(u,W.leave(a1),W.leave(b1),m,N.leave(a1,b1,
      N.exec(t,W.leave(a),W.leave(b),m,N.leave(a,b,N.exec(W.End{},W.leave(f),W.leave(g),m,F.leaving(f))))))))

def settled(+n: Nat, +f: W.Flow, +m: Nat) -> {scanned(n,f,m) == scanned(n,F.path(f),m) : W.Flow}:
  %after(n,f,m) : {scanned(n,f,m) == H.project(_) : W.Flow}
  {==}

def stop(+n: Nat, +m: Nat, +s: H.Shape, +p: W.Slot, +x: Nat, +f: Nat, +c: Nat, +i: Nat) ->
  {scanned(n,stopped(H.scanning(s,p,x,f,c,i)),m) == H.end(L.Missing{}) : W.Flow}:
  match s:
    case H.Again{s1,s3,s5,s7,s8,s9,s10,s12,s13,s14,s15,base}: {==}
    case H.Opened{s4,s5,s6,s12,t12,set,top,base}: {==}

def found(+n: Nat, +m: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat, +s: H.Shape, +p: W.Slot, +x: Nat, +f: Nat, +c: Nat, +i: Nat) ->
  {scanned(n,hit(3n,j,H.looked(a,sets,xs,j,i,H.scanning(s,p,x,f,c,i))),m) == H.end(L.At{j}) : W.Flow}:
  match s:
    case H.Again{s1,s3,s5,s7,s8,s9,s10,s12,s13,s14,s15,base}: {==}
    case H.Opened{s4,s5,s6,s12,t12,set,top,base}: {==}

def chosen(+n: Nat, +m: Nat, more: Cmp, +inside: Cmp, +same: Bool, +stop: W.Flow, +yes: W.Flow, +no: W.Flow, +j: Nat, +r: L.Reply,
           os: {scanned(n,stop,m) == H.end(L.Missing{}) : W.Flow}, oy: {scanned(n,yes,m) == H.end(L.At{j}) : W.Flow}, on: {scanned(n,no,m) == H.end(r) : W.Flow}) ->
  {scanned(n,route(more,inside,same,stop,yes,no),m) == H.end(L.looked(Cmp.is_lt(more),True{},Cmp.is_lt(inside),same,True{},j,r)) : W.Flow}:
  match more inside same:
    case EQ{} _ _: os
    case GT{} _ _: os
    case LT{} EQ{} _: {==}
    case LT{} GT{} _: {==}
    case LT{} LT{} True{}: oy
    case LT{} LT{} False{}: on

# Every number of visits left gives the answer of as many rounds.
def scan(q: Nat, +n: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +x: Nat, +f: Nat, +c: Nat, +i: Nat, +m: Nat, +s: H.Shape) ->
  {scanned(n,W.nested_exec(W.unroll(q,C.linked(C.turn())),H.run(H.scanning(s,H.owner(a,sets,xs),x,f,c,i)),m),m) == H.end(L.scan(q,S.Modulo{m},xs,x,f,c,i)) : W.Flow}:
  match q:
    case 0n: {==}
    case 1n+ +k:
      +p = H.owner(a,sets,xs)
      +j = L.plus(f,i)
      +ls = H.scanning(s,p,x,f,c,i)
      +next = W.unroll(k,C.linked(C.turn()))
      +i2 = L.plus(i,1n)
      +s2 = H.again(W.SetAt{6n,W.Long{i2},H.looked(a,sets,xs,j,i,ls)})
      +go = W.nested_exec(next,H.run(H.scanning(s2,p,x,f,c,i2)),m)
      +r = L.scan(k,S.Modulo{m},xs,x,f,c,i2)
      +start = W.nested_exec(W.rewind(C.linked(C.turn()),next),H.run(ls),m)
      %chosen(n,m,Z.compare(i,c),Nat.cmp(j,S.rows(xs)),Nat.is_eq(L.key(xs,j),x),stopped(ls),hit(3n,j,H.looked(a,sets,xs,j,i,ls)),F.path(go),j,r,
          stop(n,m,s,p,x,f,c,i),found(n,m,a,sets,xs,j,s,p,x,f,c,i),
          Equal.trans(W.Flow,scanned(n,F.path(go),m),scanned(n,go,m),H.end(r),Equal.sym(W.Flow,scanned(n,go,m),scanned(n,F.path(go),m),settled(n,go,m)),scan(k,n,a,sets,xs,x,f,c,i2,m,s2))) :
        {scanned(n,start,m) == _ : W.Flow}
      %visit(a,sets,xs,x,f,c,i,m,next,s) : {scanned(n,start,m) == scanned(n,_,m) : W.Flow}
      settled(n,start,m)

def turned(more: Cmp, +inside: Cmp, found: Bool, +below: Cmp, stop: W.Flow, +yes: W.Flow, +upper: W.Flow, +lower: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(more),stop,Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),
    Bool.pick(W.Flow,Bool.not(found),Bool.pick(W.Flow,Cmp.is_ge(below),lower,upper),yes),W.Trap{})))

# One visit of the halving loop.
def cut(+a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +x: Nat, +f: Nat, +c: Nat, +low: Nat, +high: Nat, +m: Nat, +next: W.Code, +s: H.Shape) ->
  {F.path(W.nested_exec(W.rewind(C.linked(C.cut()),next),H.run(H.halving(s,H.owner(a,sets,xs),x,f,c,low,high)),m)) ==
   turned(Z.compare(low,high),Nat.cmp(L.middle(low,high),S.rows(xs)),Nat.is_eq(L.key(xs,L.middle(low,high)),x),Z.compare(L.key(xs,L.middle(low,high)),x),
     stopped(H.halving(s,H.owner(a,sets,xs),x,f,c,low,high)),
     hit(2n,L.middle(low,high),H.probed(a,sets,xs,L.middle(low,high),H.halving(s,H.owner(a,sets,xs),x,f,c,low,high))),
     F.path(W.nested_exec(next,H.run(H.halving(H.again(W.SetAt{6n,W.Long{L.plus(L.middle(low,high),1n)},H.probed(a,sets,xs,L.middle(low,high),H.halving(s,H.owner(a,sets,xs),x,f,c,low,high))}),
       H.owner(a,sets,xs),x,f,c,L.plus(L.middle(low,high),1n),high)),m)),
     F.path(W.nested_exec(next,H.run(H.halving(H.again(W.SetAt{4n,W.Long{L.middle(low,high)},H.probed(a,sets,xs,L.middle(low,high),H.halving(s,H.owner(a,sets,xs),x,f,c,low,high))}),
       H.owner(a,sets,xs),x,f,c,low,L.middle(low,high))),m))) : W.Flow}:
  match a s:
    case B.Memory{r,d,e,first,columns,more} H.Again{s1,s3,s5,s7,s8,s9,s10,s12,s13,s14,s15,base}: {==}
    case B.Memory{r,d,e,first,columns,more} H.Opened{s4,s5,s6,s12,t12,set,True{},base}: {==}
    case B.Memory{r,d,e,first,columns,more} H.Opened{s4,s5,s6,s12,t12,set,False{},base}: {==}

def halved(+n: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  H.finish(H.halved(n,f,m))

def leaving(+n: Nat, +f: W.Flow, +m: Nat) -> {F.path(H.halved(n,f,m)) == F.path(H.halved(n,F.path(f),m)) : W.Flow}:
  +g = F.path(f)
  +a = W.nested_exec(W.End{},W.leave(f),m)
  +b = W.nested_exec(W.End{},W.leave(g),m)
  +u = C.rest(n,79n,C.main())
  N.exec(C.rest(n,3n,B.quote()),W.leave(W.nested_exec(u,W.leave(a),m)),W.leave(W.nested_exec(u,W.leave(b),m)),m,
    N.leave(W.nested_exec(u,W.leave(a),m),W.nested_exec(u,W.leave(b),m),N.exec(u,W.leave(a),W.leave(b),m,N.leave(a,b,
      N.exec(W.End{},W.leave(f),W.leave(g),m,F.leaving(f))))))

def closed(+n: Nat, +f: W.Flow, +m: Nat) -> {halved(n,f,m) == halved(n,F.path(f),m) : W.Flow}:
  %leaving(n,f,m) : {halved(n,f,m) == H.project(_) : W.Flow}
  {==}

def met(+n: Nat, +m: Nat, +s: H.Shape, +p: W.Slot, +x: Nat, +f: Nat, +c: Nat, +low: Nat, +high: Nat) ->
  {halved(n,stopped(H.halving(s,p,x,f,c,low,high)),m) == H.end(L.Missing{}) : W.Flow}:
  match s:
    case H.Again{s1,s3,s5,s7,s8,s9,s10,s12,s13,s14,s15,base}: {==}
    case H.Opened{s4,s5,s6,s12,t12,set,top,base}: {==}

def struck(+n: Nat, +m: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat, +s: H.Shape, +p: W.Slot, +x: Nat, +f: Nat, +c: Nat, +low: Nat, +high: Nat) ->
  {halved(n,hit(2n,j,H.probed(a,sets,xs,j,H.halving(s,p,x,f,c,low,high))),m) == H.end(L.At{j}) : W.Flow}:
  match s:
    case H.Again{s1,s3,s5,s7,s8,s9,s10,s12,s13,s14,s15,base}: {==}
    case H.Opened{s4,s5,s6,s12,t12,set,top,base}: {==}

def sided(+n: Nat, +m: Nat, more: Cmp, +inside: Cmp, +same: Bool, +below: Cmp, +stop: W.Flow, +yes: W.Flow, +upper: W.Flow, +lower: W.Flow, +j: Nat, +u: L.Reply, +l: L.Reply,
          os: {halved(n,stop,m) == H.end(L.Missing{}) : W.Flow}, oy: {halved(n,yes,m) == H.end(L.At{j}) : W.Flow},
          ou: {halved(n,upper,m) == H.end(u) : W.Flow}, ol: {halved(n,lower,m) == H.end(l) : W.Flow}) ->
  {halved(n,turned(more,inside,same,below,stop,yes,upper,lower),m) ==
   H.end(L.halved(Cmp.is_lt(more),True{},True{},Cmp.is_lt(inside),same,Cmp.is_lt(below),True{},j,u,l)) : W.Flow}:
  match more inside same below:
    case EQ{} _ _ _: os
    case GT{} _ _ _: os
    case LT{} EQ{} _ _: {==}
    case LT{} GT{} _ _: {==}
    case LT{} LT{} True{} _: oy
    case LT{} LT{} False{} LT{}: ou
    case LT{} LT{} False{} EQ{}: ol
    case LT{} LT{} False{} GT{}: ol

def through(+n: Nat, +go: W.Flow, +m: Nat, +r: L.Reply, ok: {halved(n,go,m) == H.end(r) : W.Flow}) -> {halved(n,F.path(go),m) == H.end(r) : W.Flow}:
  Equal.trans(W.Flow,halved(n,F.path(go),m),halved(n,go,m),H.end(r),Equal.sym(W.Flow,halved(n,go,m),halved(n,F.path(go),m),closed(n,go,m)),ok)

def halve(q: Nat, +n: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +x: Nat, +f: Nat, +c: Nat, +low: Nat, +high: Nat, +m: Nat, +s: H.Shape) ->
  {halved(n,W.nested_exec(W.unroll(q,C.linked(C.cut())),H.run(H.halving(s,H.owner(a,sets,xs),x,f,c,low,high)),m),m) == H.end(L.halve(q,S.Modulo{m},xs,x,low,high)) : W.Flow}:
  match q:
    case 0n: {==}
    case 1n+ +k:
      +p = H.owner(a,sets,xs)
      +j = L.middle(low,high)
      +ls = H.halving(s,p,x,f,c,low,high)
      +seen = H.probed(a,sets,xs,j,ls)
      +next = W.unroll(k,C.linked(C.cut()))
      +j2 = L.plus(j,1n)
      +su = H.again(W.SetAt{6n,W.Long{j2},seen})
      +sl = H.again(W.SetAt{4n,W.Long{j},seen})
      +up = W.nested_exec(next,H.run(H.halving(su,p,x,f,c,j2,high)),m)
      +down = W.nested_exec(next,H.run(H.halving(sl,p,x,f,c,low,j)),m)
      +u = L.halve(k,S.Modulo{m},xs,x,j2,high)
      +l = L.halve(k,S.Modulo{m},xs,x,low,j)
      +start = W.nested_exec(W.rewind(C.linked(C.cut()),next),H.run(ls),m)
      %sided(n,m,Z.compare(low,high),Nat.cmp(j,S.rows(xs)),Nat.is_eq(L.key(xs,j),x),Z.compare(L.key(xs,j),x),stopped(ls),hit(2n,j,seen),F.path(up),F.path(down),j,u,l,
          met(n,m,s,p,x,f,c,low,high),struck(n,m,a,sets,xs,j,s,p,x,f,c,low,high),
          through(n,up,m,u,halve(k,n,a,sets,xs,x,f,c,j2,high,m,su)),through(n,down,m,l,halve(k,n,a,sets,xs,x,f,c,low,j,m,sl))) :
        {halved(n,start,m) == _ : W.Flow}
      %cut(a,sets,xs,x,f,c,low,high,m,next,s) : {halved(n,start,m) == halved(n,_,m) : W.Flow}
      closed(n,start,m)

# The whole function, from its first instruction to either loop.
def routed(+inside: Cmp, +none: Bool, +few: Cmp, +zero: W.Flow, +scan: W.Flow, +halve: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),Bool.pick(W.Flow,Cmp.is_lt(inside),
    Bool.pick(W.Flow,Bool.not(none),Bool.pick(W.Flow,Cmp.is_ge(few),halve,scan),zero),W.Trap{}),W.Trap{}))

def framed(+a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, top: Bool, base: W.Locals) -> H.Shape:
  +at = B.record(160n,a,sets,xs)
  +rows = H.sets(a,sets)
  H.Opened{rows,rows,W.Long{i},at,at,W.Long{i},top,base}

# An empty set is answered before either loop.
def empty(+a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, f: Nat, c: Nat, top: Bool, base: W.Locals) -> W.Flow:
  +at = B.record(160n,a,sets,xs)
  +rows = H.sets(a,sets)
  W.Run{W.SetAt{3n,W.Limit{True{},0n},H.opened(rows,rows,W.Long{i},at,at,W.Long{i},top,base,H.owner(a,sets,xs),x,f,c)},
    W.Push{W.Limit{True{},0n},W.EmptyStack{}},W.Plain{W.Saved{}}}

def begun(+n: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +f: Nat, +c: Nat, +m: Nat, +top: Bool, +base: W.Locals) -> W.Flow:
  H.scanned(n,W.nested_exec(W.unroll(n,C.linked(C.turn())),H.run(H.scanning(framed(a,sets,xs,i,top,base),H.owner(a,sets,xs),x,f,c,0n)),m),m)

def split(+n: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +f: Nat, +c: Nat, +m: Nat, +top: Bool, +base: W.Locals) -> W.Flow:
  H.halved(n,W.nested_exec(W.unroll(n,C.linked(C.cut())),H.run(H.halving(framed(a,sets,xs,i,top,base),H.owner(a,sets,xs),x,f,c,f,L.plus(f,c))),m),m)

def first(+sets: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(S.cell(S.row_at(sets,i),0n))

def count(+sets: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(S.cell(S.row_at(sets,i),1n))

def whole(+n: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +m: Nat, +top: Bool, +base: W.Locals) -> W.Flow:
  W.nested_exec(W.budgeted(B.quote(),n,0n,[]),H.run(H.params(top,H.owner(a,sets,xs),W.Long{i},W.Long{x},base)),m)

def entered(+n: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +m: Nat, +top: Bool, +base: W.Locals) ->
  {F.path(whole(n,a,sets,xs,i,x,m,top,base)) ==
   routed(Nat.cmp(i,S.rows(sets)),Nat.is_eq(count(sets,i),0n),Z.compare(count(sets,i),8n),
     empty(a,sets,xs,i,x,first(sets,i),count(sets,i),top,base),
     F.path(begun(n,a,sets,xs,i,x,first(sets,i),count(sets,i),m,top,base)),F.path(split(n,a,sets,xs,i,x,first(sets,i),count(sets,i),m,top,base))) : W.Flow}:
  match a top:
    case B.Memory{r,d,e,g,columns,more} True{}: {==}
    case B.Memory{r,d,e,g,columns,more} False{}: {==}

def picked(inside: Cmp, +none: Bool, +few: Cmp, +zero: W.Flow, +one: W.Flow, +two: W.Flow, +r1: L.Reply, +r2: L.Reply,
           o0: {H.project(zero) == H.end(L.Missing{}) : W.Flow}, o1: {H.project(one) == H.end(r1) : W.Flow}, o2: {H.project(two) == H.end(r2) : W.Flow}) ->
  {H.project(routed(inside,none,few,zero,one,two)) ==
   H.end(L.need(Cmp.is_lt(inside),Bool.pick(L.Reply,none,L.Missing{},Bool.pick(L.Reply,Cmp.is_lt(few),r1,r2)))) : W.Flow}:
  match inside none few:
    case EQ{} _ _: {==}
    case GT{} _ _: {==}
    case LT{} True{} _: o0
    case LT{} False{} LT{}: o1
    case LT{} False{} EQ{}: o2
    case LT{} False{} GT{}: o2

def zero(+a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +f: Nat, +c: Nat, +top: Bool, +base: W.Locals) ->
  {H.project(empty(a,sets,xs,i,x,f,c,top,base)) == H.end(L.Missing{}) : W.Flow}:
  {==}

# The function gives the answer of the specification, for any number of
# rounds and either order of the caller's assignments.
def answers(+n: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +m: Nat, +top: Bool, +base: W.Locals) ->
  {H.finish(whole(n,a,sets,xs,i,x,m,top,base)) == H.end(L.find(n,S.Modulo{m},sets,xs,i,x)) : W.Flow}:
  +f = first(sets,i)
  +c = count(sets,i)
  +s = framed(a,sets,xs,i,top,base)
  %picked(Nat.cmp(i,S.rows(sets)),Nat.is_eq(c,0n),Z.compare(c,8n),empty(a,sets,xs,i,x,f,c,top,base),
      F.path(begun(n,a,sets,xs,i,x,f,c,m,top,base)),F.path(split(n,a,sets,xs,i,x,f,c,m,top,base)),
      L.scan(n,S.Modulo{m},xs,x,f,c,0n),L.halve(n,S.Modulo{m},xs,x,f,L.plus(f,c)),
      zero(a,sets,xs,i,x,f,c,top,base),scan(n,n,a,sets,xs,x,f,c,0n,m,s),halve(n,n,a,sets,xs,x,f,c,f,L.plus(f,c),m,s)) :
    {H.finish(whole(n,a,sets,xs,i,x,m,top,base)) == _ : W.Flow}
  %entered(n,a,sets,xs,i,x,m,top,base) : {H.finish(whole(n,a,sets,xs,i,x,m,top,base)) == H.project(_) : W.Flow}
  {==}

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

def value(+ls: W.Locals, r: L.Reply) -> {W.observe(restore(H.end(r),ls)) == L.value(r) : S.Value}:
  match r:
    case L.Broken{}: {==}
    case L.Missing{}: {==}
    case L.At{i}: {==}

def observed(+f: W.Flow, +r: L.Reply, ok: {H.finish(f) == H.end(r) : W.Flow}) -> {W.observe(f) == L.value(r) : S.Value}:
  +g = F.path(f)
  %value(live(g),r) : {W.observe(f) == _ : S.Value}
  %ok : {W.observe(f) == W.observe(restore(_,live(g))) : S.Value}
  %kept(g) : {W.observe(f) == _ : S.Value}
  F.observe(f)
