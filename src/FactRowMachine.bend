import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Wasm.bend as W
import ./Target.bend as T
import ./FactRow.bend as Q
import ./FactRowCells.bend as E
import ./FactRowProbe.bend as P
import ./FactRowVisit.bend as V
import ./FactRowRun.bend as N
import ./FactRowTree.bend as X
import ./Goose.bend as G
import ./Capture.bend as C

def args(+t: Q.Facts, +mem: P.Memory, k: Q.Sought) -> W.Locals:
  match k:
    case Q.Sought{a,f,d}: W.SetAt{3n,W.Full32{d},W.SetAt{2n,W.Full32{f},W.SetAt{1n,W.Long{a},W.SetAt{0n,P.owner(t,mem),W.BaseLocals{}}}}}

# The locals when the loop starts.
def frame(+t: Q.Facts, +mem: P.Memory, +k: Q.Sought) -> W.Locals:
  +m = Q.last(Q.slots(t))
  W.SetAt{10n,W.Long{Q.home(Q.key(k),m)},W.SetAt{9n,W.Long{m},W.SetAt{5n,W.Frame{16n},W.SetAt{4n,W.Frame{0n},args(t,mem,k)}}}}

def ended(+f: W.Flow, +m: Nat, +v: Nat) -> {P.run(W.End{},f,m,v) == f : W.Flow}:
  match f:
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Fork{_,_,_}: {==}
    case W.Trap{}: {==}

def direct(+t: Q.Facts, +k: Q.Sought) -> S.Value:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      +ts = E.marked(xs,a,0n,f)
      V.go(Nat.cmp(a,S.rows(xs)),E.checked(Nat.is_lt(a,S.rows(ts)),
        S.update(S.table(E.counted(ts,a,0n,d)),Q.record(Q.Facts{xs,ys,zs,n,o}),3n)))

def open(+t: Q.Facts, +mem: P.Memory, +k: Q.Sought, +m: Nat, +v: Nat) ->
  {W.run_mixed(T.code(),args(t,mem,k),m,v) ==
   S.choose(S.bit(Bool.not(Nat.is_eq(Q.slots(t),0n))),
     P.after(P.run(W.End{},W.mixed_rounds(v,P.ops(),W.Jump{0n,frame(t,mem,k),P.state(t,mem)},m),m,v),m,v),direct(t,k)) : S.Value}:
  match t mem k:
    case Q.Facts{xs,ys,zs,n,o} P.At{r,d0,d1,d2} Q.Sought{a,f,d}: {==}

def began(n: Nat, +t: Q.Facts, +mem: P.Memory, +k: Q.Sought, +m: Nat, +v: Nat) ->
  {P.spin(n,W.prefix(12n,frame(t,mem,k)),P.state(t,mem),m,v) ==
   P.rounds(n,t,mem,k,Q.last(Q.slots(t)),Q.home(Q.key(k),Q.last(Q.slots(t))),frame(t,mem,k),m,v) : S.Value}:
  match t mem k:
    case Q.Facts{xs,ys,zs,o,q} P.At{r,d0,d1,d2} Q.Sought{a,f,d}: {==}

def gone(past: Cmp, +v: S.Value) -> {V.go(past,v) == E.checked(Cmp.is_lt(past),v) : S.Value}:
  match past:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def updated(+t: Q.Facts, +k: Q.Sought, +m: Nat) -> {direct(t,k) == Q.direct(t,k,S.Modulo{m}) : S.Value}:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      +ts = E.marked(xs,a,0n,f)
      +r = Q.record(Q.Facts{xs,ys,zs,n,o})
      +v = S.table(E.counted(ts,a,0n,d))
      +now = direct(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d})
      %E.merged(xs,a,0n,f,d,m) : {now == S.update(_,r,3n) : S.Value}
      %E.lifted(Nat.is_lt(a,S.rows(xs)),Nat.is_lt(a,S.rows(ts)),v,r,3n) : {now == _ : S.Value}
      gone(Nat.cmp(a,S.rows(xs)),E.checked(Nat.is_lt(a,S.rows(ts)),S.update(v,r,3n)))

def swapped(b: Bool, +x: S.Value, +y: S.Value) -> {S.choose(S.bit(Bool.not(b)),x,y) == S.choose(S.bit(b),y,x) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The arguments are 32-bit words already.
def whole(+t: Q.Facts, +a: Nat, +f: Nat, +d: Nat, +p: S.Policy) ->
  {Q.probed(t,Q.Sought{a,S.bits32(f),S.bits32(d)},N.cut(Q.Sought{a,S.bits32(f),S.bits32(d)}),p) ==
   Q.probed(t,Q.Sought{a,S.bits32(f),S.bits32(d)},Q.Sought{a,S.bits32(f),S.bits32(d)},p) : S.Value}:
  +k : Q.Sought = Q.Sought{a,S.bits32(f),S.bits32(d)}
  +now = Q.probed(t,k,N.cut(k),p)
  %E.again(f) : {now == Q.probed(t,k,Q.Sought{a,_,S.bits32(d)},p) : S.Value}
  %E.again(d) : {now == Q.probed(t,k,Q.Sought{a,B.low(32n,S.bits32(f)),_},p) : S.Value}
  {==}

def compiled(+t: Q.Facts, +mem: P.Memory, +a: Nat, +f: Nat, +d: Nat, +m: Nat) ->
  {W.run_mixed(T.code(),args(t,mem,Q.Sought{a,S.bits32(f),S.bits32(d)}),m,1n+Q.slots(t)) ==
   Q.result(t,Q.Sought{a,S.bits32(f),S.bits32(d)},S.Modulo{m}) : S.Value}:
  +k : Q.Sought = Q.Sought{a,S.bits32(f),S.bits32(d)}
  +v : Nat = 1n+Q.slots(t)
  +mask = Q.last(Q.slots(t))
  +i = Q.home(a,mask)
  +ls = frame(t,mem,k)
  +st = P.state(t,mem)
  +now = W.run_mixed(T.code(),args(t,mem,k),m,v)
  +none = Nat.is_eq(Q.slots(t),0n)
  +flow = W.mixed_rounds(v,P.ops(),W.Jump{0n,ls,st},m)
  +low = Q.direct(t,k,S.Modulo{m})
  %whole(t,a,f,d,S.Modulo{m}) : {now == S.choose(S.bit(none),low,_) : S.Value}
  %N.run(v,t,mem,k,mask,i,ls,m,v) : {now == S.choose(S.bit(none),low,_) : S.Value}
  %began(v,t,mem,k,m,v) : {now == S.choose(S.bit(none),low,_) : S.Value}
  %P.jumped(v,ls,st,m,v) : {now == S.choose(S.bit(none),low,_) : S.Value}
  %updated(t,k,m) : {now == S.choose(S.bit(none),_,P.after(flow,m,v)) : S.Value}
  %swapped(none,P.after(flow,m,v),direct(t,k)) : {now == _ : S.Value}
  %ended(flow,m,v) : {now == S.choose(S.bit(Bool.not(none)),P.after(_,m,v),direct(t,k)) : S.Value}
  open(t,mem,k,m,v)

def execute(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat,
            +r: Nat, +d0: Nat, +d1: Nat, +d2: Nat, +m: Nat) ->
  {W.run_mixed(T.code(),T.inputs(xs,ys,zs,n,o,a,f,d,r,d0,d1,d2),m,1n+S.rows(zs)) == G.eval(C.tree(),C.inputs(xs,ys,zs,n,o,a,f,d),S.Modulo{m}) : S.Value}:
  +t : Q.Facts = Q.Facts{xs,ys,zs,n,o}
  +out = G.eval(C.tree(),C.inputs(xs,ys,zs,n,o,a,f,d),S.Modulo{m})
  %Equal.sym(S.Value,out,Q.result(t,X.words(a,f,d),S.Modulo{m}),X.source(xs,ys,zs,n,o,a,f,d,S.Modulo{m})) :
    {W.run_mixed(T.code(),T.inputs(xs,ys,zs,n,o,a,f,d,r,d0,d1,d2),m,1n+S.rows(zs)) == _ : S.Value}
  compiled(t,P.At{r,d0,d1,d2},S.bits64(a),f,d,m)
