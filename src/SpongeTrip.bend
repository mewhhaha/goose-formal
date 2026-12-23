import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./Signed.bend as Z
import ./SpongeBytes.bend as Y
import ./SpongeCode.bend as O
import ./SpongeMix.bend as X
import ./SpongePath.bend as P
import ./SpongeRound.bend as N
import ./SpongeRun.bend as R
import ./SpongeSeat.bend as E
import ./SpongeText.bend as T
import ./Wasm.bend as W

# One whole trip: the test, the eight loads and the round.
def join(c: Cmp, +yes: W.Flow, +no: W.Flow) ->
  {F.path(W.Fork{Cmp.is_gt(c),yes,no}) == Bool.pick(W.Flow,Cmp.is_gt(c),F.path(yes),F.path(no)) : W.Flow}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def skipped(code: W.Code, +d: Nat, +ls: W.Locals, +st: W.State, +m: Nat) -> {P.step(code,W.Jump{d,ls,st},m) == W.Jump{d,ls,st} : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{x,c,t}: {==}
    case W.If64{x,c,t}: {==}
    case W.IfVoid{x,c}: {==}
    case W.IfElse{x,c,t}: {==}
    case W.Call{i,n,f,t}: {==}

def head(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {F.path(P.step(O.front(4n,O.ops(),rest),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) ==
    Bool.pick(W.Flow,Cmp.is_gt(Z.compare(pos,lim)),W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st},F.path(P.step(rest,W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m))) : W.Flow}:
  +cond = Cmp.is_gt(Z.compare(pos,lim))
  +off : W.Flow = W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st}
  +on : W.Flow = W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st}
  %Equal.sym(W.Flow,P.step(rest,W.Fork{cond,off,on},m),W.Fork{cond,P.step(rest,off,m),P.step(rest,on,m)},P.split(rest,cond,off,on,m)) :
    {F.path(_) == Bool.pick(W.Flow,cond,off,F.path(P.step(rest,on,m))) : W.Flow}
  %Equal.sym(W.Flow,P.step(rest,off,m),off,skipped(rest,1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st,m)) :
    {F.path(W.Fork{cond,_,P.step(rest,on,m)}) == Bool.pick(W.Flow,cond,off,F.path(P.step(rest,on,m))) : W.Flow}
  join(Z.compare(pos,lim),off,P.step(rest,on,m))

def gate(h: Bool, x: W.Flow) -> W.Flow: Bool.pick(W.Flow,h,x,W.Trap{})

def back(+v: Nat, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State) -> W.Flow: W.Jump{0n,N.end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v),st}

def round(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +m: Nat) ->
  {F.path(P.step(N.tail1(),W.Run{Y.temps(7n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(v),st},m)) == back(v,r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st) : W.Flow}:
  %Equal.sym(W.Flow,P.step(N.tail1(),W.Run{X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),Y.word(v),st},m),W.Jump{0n,N.end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v),st},N.mixed(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,v,m)) :
    {F.path(_) == back(v,r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st) : W.Flow}
  {==}

def from7(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(N.load7(),W.Run{Y.temps(6n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) ==
    gate(R.held(xs,S.sum(64n,pos,7n)),back(R.place(56n,acc,W.byte(xs,S.sum(64n,pos,7n))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st)) : W.Flow}:
  %round(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,R.place(56n,acc,W.byte(xs,S.sum(64n,pos,7n))),m) : {F.path(P.step(N.load7(),W.Run{Y.temps(6n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) == gate(R.held(xs,S.sum(64n,pos,7n)),_) : W.Flow}
  Y.byte7(N.tail1(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,acc,m)

def from6(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(N.load6(),W.Run{Y.temps(5n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) ==
    gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(R.place(56n,R.place(48n,acc,W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st))) : W.Flow}:
  %from7(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,R.place(48n,acc,W.byte(xs,S.sum(64n,pos,6n))),m) : {F.path(P.step(N.load6(),W.Run{Y.temps(5n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) == gate(R.held(xs,S.sum(64n,pos,6n)),_) : W.Flow}
  Y.byte6(N.load7(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,acc,m)

def from5(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(N.load5(),W.Run{Y.temps(4n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) ==
    gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(R.place(56n,R.place(48n,R.place(40n,acc,W.byte(xs,S.sum(64n,pos,5n))),W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st)))) : W.Flow}:
  %from6(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,R.place(40n,acc,W.byte(xs,S.sum(64n,pos,5n))),m) : {F.path(P.step(N.load5(),W.Run{Y.temps(4n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) == gate(R.held(xs,S.sum(64n,pos,5n)),_) : W.Flow}
  Y.byte5(N.load6(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,acc,m)

def from4(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(N.load4(),W.Run{Y.temps(3n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) ==
    gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(R.place(56n,R.place(48n,R.place(40n,R.place(32n,acc,W.byte(xs,S.sum(64n,pos,4n))),W.byte(xs,S.sum(64n,pos,5n))),W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st))))) : W.Flow}:
  %from5(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,R.place(32n,acc,W.byte(xs,S.sum(64n,pos,4n))),m) : {F.path(P.step(N.load4(),W.Run{Y.temps(3n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) == gate(R.held(xs,S.sum(64n,pos,4n)),_) : W.Flow}
  Y.byte4(N.load5(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,acc,m)

def from3(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(N.load3(),W.Run{Y.temps(2n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) ==
    gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(R.place(56n,R.place(48n,R.place(40n,R.place(32n,R.place(24n,acc,W.byte(xs,S.sum(64n,pos,3n))),W.byte(xs,S.sum(64n,pos,4n))),W.byte(xs,S.sum(64n,pos,5n))),W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st)))))) : W.Flow}:
  %from4(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,R.place(24n,acc,W.byte(xs,S.sum(64n,pos,3n))),m) : {F.path(P.step(N.load3(),W.Run{Y.temps(2n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) == gate(R.held(xs,S.sum(64n,pos,3n)),_) : W.Flow}
  Y.byte3(N.load4(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,acc,m)

def from2(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(N.load2(),W.Run{Y.temps(1n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) ==
    gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(R.place(56n,R.place(48n,R.place(40n,R.place(32n,R.place(24n,R.place(16n,acc,W.byte(xs,S.sum(64n,pos,2n))),W.byte(xs,S.sum(64n,pos,3n))),W.byte(xs,S.sum(64n,pos,4n))),W.byte(xs,S.sum(64n,pos,5n))),W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st))))))) : W.Flow}:
  %from3(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,R.place(16n,acc,W.byte(xs,S.sum(64n,pos,2n))),m) : {F.path(P.step(N.load2(),W.Run{Y.temps(1n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),Y.word(acc),st},m)) == gate(R.held(xs,S.sum(64n,pos,2n)),_) : W.Flow}
  Y.byte2(N.load3(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,acc,m)

def from1(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(N.load1(),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),Y.word(acc),st},m)) ==
    gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(R.place(56n,R.place(48n,R.place(40n,R.place(32n,R.place(24n,R.place(16n,R.place(8n,acc,W.byte(xs,S.sum(64n,pos,1n))),W.byte(xs,S.sum(64n,pos,2n))),W.byte(xs,S.sum(64n,pos,3n))),W.byte(xs,S.sum(64n,pos,4n))),W.byte(xs,S.sum(64n,pos,5n))),W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st)))))))) : W.Flow}:
  %from2(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,R.place(8n,acc,W.byte(xs,S.sum(64n,pos,1n))),m) : {F.path(P.step(N.load1(),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),Y.word(acc),st},m)) == gate(R.held(xs,S.sum(64n,pos,1n)),_) : W.Flow}
  Y.byte1(N.load2(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,acc,m)

def from0(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {F.path(P.step(N.load0(),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) ==
    gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(R.place(56n,R.place(48n,R.place(40n,R.place(32n,R.place(24n,R.place(16n,R.place(8n,W.byte(xs,pos),W.byte(xs,S.sum(64n,pos,1n))),W.byte(xs,S.sum(64n,pos,2n))),W.byte(xs,S.sum(64n,pos,3n))),W.byte(xs,S.sum(64n,pos,4n))),W.byte(xs,S.sum(64n,pos,5n))),W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st))))))))) : W.Flow}:
  %from1(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,W.byte(xs,pos),m) : {F.path(P.step(N.load0(),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) == gate(R.held(xs,pos),_) : W.Flow}
  Y.byte0(N.load1(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,m)

def text(+xs: List<&2,Nat>, +pos: Nat) -> Nat:
  R.place(56n,R.place(48n,R.place(40n,R.place(32n,R.place(24n,R.place(16n,R.place(8n,W.byte(xs,pos),W.byte(xs,S.sum(64n,pos,1n))),W.byte(xs,S.sum(64n,pos,2n))),W.byte(xs,S.sum(64n,pos,3n))),W.byte(xs,S.sum(64n,pos,4n))),W.byte(xs,S.sum(64n,pos,5n))),W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n)))

def chained(+rest: W.Code, +ops: W.Code, +inner: W.Flow, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat,
            cut: {O.front(4n,O.ops(),rest) == ops : W.Code}, eq: {F.path(P.step(rest,W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) == inner : W.Flow}) ->
  {F.path(P.step(ops,W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) == Bool.pick(W.Flow,Cmp.is_gt(Z.compare(pos,lim)),W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st},inner) : W.Flow}:
  %cut : {F.path(P.step(_,W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) == Bool.pick(W.Flow,Cmp.is_gt(Z.compare(pos,lim)),W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st},inner) : W.Flow}
  %eq : {F.path(P.step(O.front(4n,O.ops(),rest),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) == Bool.pick(W.Flow,Cmp.is_gt(Z.compare(pos,lim)),W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st},_) : W.Flow}
  head(rest,r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,m)

def spelled(+x: W.Flow, +u: Nat, +v: Nat, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, eq: {u == v : Nat}, same: {x == gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(u,r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st))))))))) : W.Flow}) ->
  {x == gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(v,r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st))))))))) : W.Flow}:
  %eq : {x == gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(_,r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st))))))))) : W.Flow}
  same

def trip(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {F.path(P.step(O.ops(),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) ==
    Bool.pick(W.Flow,Cmp.is_gt(Z.compare(pos,lim)),W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st},
      gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(text(xs,pos),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st)))))))))) : W.Flow}:
  chained(N.load0(),O.ops(),gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(text(xs,pos),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st))))))))),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,m,N.cut(),spelled(F.path(P.step(N.load0(),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)),R.place(56n,R.place(48n,R.place(40n,R.place(32n,R.place(24n,R.place(16n,R.place(8n,W.byte(xs,pos),W.byte(xs,S.sum(64n,pos,1n))),W.byte(xs,S.sum(64n,pos,2n))),W.byte(xs,S.sum(64n,pos,3n))),W.byte(xs,S.sum(64n,pos,4n))),W.byte(xs,S.sum(64n,pos,5n))),W.byte(xs,S.sum(64n,pos,6n))),W.byte(xs,S.sum(64n,pos,7n))),text(xs,pos),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,{==},from0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,m)))

# All trips on the numbers in the locals. A trap keeps nothing.
type Done is Data:
  Out{s: T.Sponge, at: Nat, ls: W.Locals}
  Stuck{}

def flow(st: W.State, x: Done) -> W.Flow:
  match x:
    case Out{s,at,ls}: W.Jump{0n,ls,st}
    case Stuck{}: W.Trap{}

def kept(h: Bool, x: Done) -> Done: Bool.pick(Done,h,x,Stuck{})

def trips(k: Nat, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +s: T.Sponge, +pos: Nat, +ls: W.Locals) -> Done:
  match k s:
    case 0n _: Stuck{}
    case 1n+n T.Lanes{+a,+b,+c,+d,+w}:
      Bool.pick(Done,Cmp.is_gt(Z.compare(pos,lim)),Out{T.Lanes{a,b,c,d,w},pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)},
        kept(R.held(xs,pos),kept(R.held(xs,S.sum(64n,pos,1n)),kept(R.held(xs,S.sum(64n,pos,2n)),kept(R.held(xs,S.sum(64n,pos,3n)),kept(R.held(xs,S.sum(64n,pos,4n)),kept(R.held(xs,S.sum(64n,pos,5n)),kept(R.held(xs,S.sum(64n,pos,6n)),kept(R.held(xs,S.sum(64n,pos,7n)),trips(n,r,h,xs,ptr,lim,T.feed(T.Lanes{a,b,c,d,w},text(xs,pos)),S.sum(64n,pos,8n),N.end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,text(xs,pos))))))))))))

def turn(k: Nat, +ops: W.Code, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {W.scheduled(k,ops,ls,st,m) == P.step(ops,W.Run{ls,W.EmptyStack{},st},m) : W.Flow}:
  match k:
    case 0n: {==}
    case 1n+n: {==}

def escaped(k: Nat, +ops: W.Code, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {F.path(W.rounds(k,ops,W.Jump{1n,ls,st},m)) == W.Jump{0n,ls,st} : W.Flow}:
  match k:
    case 0n: {==}
    case 1n+n: {==}

def trapped(k: Nat, +ops: W.Code, +m: Nat) -> {F.path(W.rounds(k,ops,W.Trap{},m)) == W.Trap{} : W.Flow}:
  match k:
    case 0n: {==}
    case 1n+n: {==}

def settle(out: Bool, h0: Bool, h1: Bool, h2: Bool, h3: Bool, h4: Bool, h5: Bool, h6: Bool, h7: Bool, +k: Nat, +ops: W.Code, +s: T.Sponge, +pos: Nat, +here: W.Locals, +next: W.Locals, +st: W.State, +m: Nat, +done: Done,
           +rest: {F.path(W.rounds(k,ops,W.Jump{0n,next,st},m)) == flow(st,done) : W.Flow}) ->
  {F.path(W.rounds(k,ops,Bool.pick(W.Flow,out,W.Jump{1n,here,st},gate(h0,gate(h1,gate(h2,gate(h3,gate(h4,gate(h5,gate(h6,gate(h7,W.Jump{0n,next,st}))))))))),m)) ==
    flow(st,Bool.pick(Done,out,Out{s,pos,here},kept(h0,kept(h1,kept(h2,kept(h3,kept(h4,kept(h5,kept(h6,kept(h7,done)))))))))) : W.Flow}:
  match out h0 h1 h2 h3 h4 h5 h6 h7:
    case True{} _ _ _ _ _ _ _ _: escaped(k,ops,here,st,m)
    case False{} False{} _ _ _ _ _ _ _: trapped(k,ops,m)
    case False{} True{} False{} _ _ _ _ _ _: trapped(k,ops,m)
    case False{} True{} True{} False{} _ _ _ _ _: trapped(k,ops,m)
    case False{} True{} True{} True{} False{} _ _ _ _: trapped(k,ops,m)
    case False{} True{} True{} True{} True{} False{} _ _ _: trapped(k,ops,m)
    case False{} True{} True{} True{} True{} True{} False{} _ _: trapped(k,ops,m)
    case False{} True{} True{} True{} True{} True{} True{} False{} _: trapped(k,ops,m)
    case False{} True{} True{} True{} True{} True{} True{} True{} False{}: trapped(k,ops,m)
    case False{} True{} True{} True{} True{} True{} True{} True{} True{}: rest

def once(k: Nat, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat, +same: {X.reads(ls) == X.values(r,h,xs,ptr,lim,a,b,c,d,w,pos) : List<&2,W.Slot>}) ->
  {F.path(W.rounds(1n+k,O.ops(),W.Jump{0n,ls,st},m)) ==
    F.path(W.rounds(k,O.ops(),Bool.pick(W.Flow,Cmp.is_gt(Z.compare(pos,lim)),W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st},gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(text(xs,pos),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st)))))))))),m)) : W.Flow}:
  +k = k
  +ops = O.ops()
  +goal : W.Flow = F.path(W.rounds(k,ops,Bool.pick(W.Flow,Cmp.is_gt(Z.compare(pos,lim)),W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st},gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(text(xs,pos),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st)))))))))),m))
  %Equal.sym(W.Flow,W.scheduled(k,ops,W.resume_locals(ops,ls),st,m),P.step(ops,W.Run{W.resume_locals(ops,ls),W.EmptyStack{},st},m),turn(k,ops,W.resume_locals(ops,ls),st,m)) :
    {F.path(W.rounds(k,ops,_,m)) == goal : W.Flow}
  %Equal.sym(W.Locals,W.resume_locals(ops,ls),O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),X.resume(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,same)) :
    {F.path(W.rounds(k,ops,P.step(ops,W.Run{_,W.EmptyStack{},st},m),m)) == goal : W.Flow}
  %trip(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,m) : {F.path(W.rounds(k,ops,P.step(ops,W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m),m)) == F.path(W.rounds(k,ops,_,m)) : W.Flow}
  P.rounds(k,ops,P.step(ops,W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m),m)

def looped(k: Nat, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +s: T.Sponge, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat, +same: N.Next(r,h,xs,ptr,lim,s,pos,ls)) ->
  {F.path(W.rounds(k,O.ops(),W.Jump{0n,ls,st},m)) == flow(st,trips(k,r,h,xs,ptr,lim,s,pos,ls)) : W.Flow}:
  match k s:
    case 0n _: {==}
    case 1n+ +n T.Lanes{+a,+b,+c,+d,+w}:
      +v = text(xs,pos)
      +to = S.sum(64n,pos,8n)
      +fed = T.feed(T.Lanes{a,b,c,d,w},v)
      +next = N.end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v)
      Equal.trans(W.Flow,F.path(W.rounds(1n+n,O.ops(),W.Jump{0n,ls,st},m)),
        F.path(W.rounds(n,O.ops(),Bool.pick(W.Flow,Cmp.is_gt(Z.compare(pos,lim)),W.Jump{1n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),st},gate(R.held(xs,pos),gate(R.held(xs,S.sum(64n,pos,1n)),gate(R.held(xs,S.sum(64n,pos,2n)),gate(R.held(xs,S.sum(64n,pos,3n)),gate(R.held(xs,S.sum(64n,pos,4n)),gate(R.held(xs,S.sum(64n,pos,5n)),gate(R.held(xs,S.sum(64n,pos,6n)),gate(R.held(xs,S.sum(64n,pos,7n)),back(text(xs,pos),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st)))))))))),m)),
        flow(st,trips(1n+n,r,h,xs,ptr,lim,T.Lanes{a,b,c,d,w},pos,ls)),
        once(n,r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,m,same),
        settle(Cmp.is_gt(Z.compare(pos,lim)),R.held(xs,pos),R.held(xs,S.sum(64n,pos,1n)),R.held(xs,S.sum(64n,pos,2n)),R.held(xs,S.sum(64n,pos,3n)),R.held(xs,S.sum(64n,pos,4n)),R.held(xs,S.sum(64n,pos,5n)),R.held(xs,S.sum(64n,pos,6n)),R.held(xs,S.sum(64n,pos,7n)),n,O.ops(),T.Lanes{a,b,c,d,w},pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),next,st,m,
          trips(n,r,h,xs,ptr,lim,fed,to,next),looped(n,r,h,xs,ptr,lim,fed,to,next,st,m,N.next(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v))))

# The locals at the end still hold the sponge and the cursor.
def Kept(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, x: Done) -> Data:
  match x:
    case Out{s,at,ls}: N.Next(r,h,xs,ptr,lim,s,at,ls)
    case Stuck{}: Unit

def held(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, out: Bool, h0: Bool, h1: Bool, h2: Bool, h3: Bool, h4: Bool, h5: Bool, h6: Bool, h7: Bool, +here: Done, +done: Done, first: Kept(r,h,xs,ptr,lim,here), rest: Kept(r,h,xs,ptr,lim,done)) ->
  Kept(r,h,xs,ptr,lim,Bool.pick(Done,out,here,kept(h0,kept(h1,kept(h2,kept(h3,kept(h4,kept(h5,kept(h6,kept(h7,done)))))))))):
  match out h0 h1 h2 h3 h4 h5 h6 h7:
    case True{} _ _ _ _ _ _ _ _: first
    case False{} False{} _ _ _ _ _ _ _: Unit{}
    case False{} True{} False{} _ _ _ _ _ _: Unit{}
    case False{} True{} True{} False{} _ _ _ _ _: Unit{}
    case False{} True{} True{} True{} False{} _ _ _ _: Unit{}
    case False{} True{} True{} True{} True{} False{} _ _ _: Unit{}
    case False{} True{} True{} True{} True{} True{} False{} _ _: Unit{}
    case False{} True{} True{} True{} True{} True{} True{} False{} _: Unit{}
    case False{} True{} True{} True{} True{} True{} True{} True{} False{}: Unit{}
    case False{} True{} True{} True{} True{} True{} True{} True{} True{}: rest

def stays(k: Nat, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +s: T.Sponge, +pos: Nat, +ls: W.Locals) -> Kept(r,h,xs,ptr,lim,trips(k,r,h,xs,ptr,lim,s,pos,ls)):
  match k s:
    case 0n _: Unit{}
    case 1n+n T.Lanes{+a,+b,+c,+d,+w}:
      +v = text(xs,pos)
      +to = S.sum(64n,pos,8n)
      +fed = T.feed(T.Lanes{a,b,c,d,w},v)
      +next = N.end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v)
      +n = n
      held(r,h,xs,ptr,lim,Cmp.is_gt(Z.compare(pos,lim)),R.held(xs,pos),R.held(xs,S.sum(64n,pos,1n)),R.held(xs,S.sum(64n,pos,2n)),R.held(xs,S.sum(64n,pos,3n)),R.held(xs,S.sum(64n,pos,4n)),R.held(xs,S.sum(64n,pos,5n)),R.held(xs,S.sum(64n,pos,6n)),R.held(xs,S.sum(64n,pos,7n)),Out{T.Lanes{a,b,c,d,w},pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)},trips(n,r,h,xs,ptr,lim,fed,to,next),
        {==},stays(n,r,h,xs,ptr,lim,fed,to,next))
