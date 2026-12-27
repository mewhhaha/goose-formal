import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./PagedMachine.bend as N
import ./PagedMap.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The direct helper has two address arguments and its own fill-loop locals.
# The shared paged-map lemmas below apply once this loop stores -1.
def visit() -> W.Code:
  W.Step{W.Get{15n}, W.Step{W.Get{11n}, W.Step{W.Ge32{}, W.Step{W.BrIf{1n}, W.Step{W.Get{13n}, W.Step{W.Get{15n},
  W.Step{W.Small32{2n}, W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Set{16n}, W.Step{W.Get{8n}, W.Step{W.Set{17n},
  W.Step{W.Get{16n}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, N.resolver(), W.Step{W.Get{17n},
  W.Step{W.Store32{0n}, W.Step{W.Get{15n}, W.Step{W.True32{}, W.Step{W.Add32{}, W.Step{W.Set{15n}, W.Step{W.Br{0n},
  W.End{}}}}}}}}}}}}}}}}}}}}}}}

def frame(+at: Nat, +n: Nat, +t: Nat, +saved: W.Locals) -> W.Locals:
  +k = S.shortfall(n,B.low(32n,t))
  W.SetAt{17n,W.Unknown{},W.SetAt{16n,W.Unknown{},W.SetAt{11n,W.Enlarge{W.FillBound{}},W.SetAt{13n,W.Enlarge{W.FillBase{at,4n}},W.SetAt{15n,W.Flag{False{}},
  W.SetAt{14n,W.Enlarge{W.NewEdge{at,n,k}},W.SetAt{13n,W.Enlarge{W.Edge{at,4n,n}},W.SetAt{12n,W.Enlarge{W.Arena{at}},
  W.SetAt{4n,W.Enlarge{W.MissingBytes{k,4n}},W.SetAt{11n,W.Enlarge{W.Missing{k}},
  W.SetAt{10n,W.Offset{t},W.SetAt{9n,W.Full32{n},W.SetAt{8n,W.AllOnes32{},saved}}}}}}}}}}}}}

def turn(+k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) ->
  {W.fill_turn(1n+k,visit(),15n,frame(24n,n,t,saved),24n,4n,m) == W.FillOne{S.Ones{32n}} : W.FillStep}:
  {==}

def filling(+k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) -> S.Value:
  W.fill_steps(k,visit(),15n,frame(24n,n,t,saved),24n,4n,m)

def fill(+k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat, +cell: S.Cell,
         +one: {W.FillOne{S.Ones{32n}} == W.FillOne{cell} : W.FillStep}) ->
  {filling(k,n,t,saved,m) == S.table(S.repeated_cells(k,[cell])) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+j:
      +j = j
      N.onward(j,cell,W.fill_turn(1n+j,visit(),15n,frame(24n,n,t,saved),24n,4n,m),filling(j,n,t,saved,m),
        Equal.trans(W.FillStep,W.fill_turn(1n+j,visit(),15n,frame(24n,n,t,saved),24n,4n,m),
          W.FillOne{S.Ones{32n}},W.FillOne{cell},turn(j,n,t,saved,m),one),
        fill(j,n,t,saved,m,cell,one))

# The two headers stay separate in memory. Only the model places their
# entries next to each other, with keys 1 (directory) and 2 (pool).
def fields(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) -> W.Slot:
  W.Entry{0n,1n,W.Inline{W.Rows{p,4n,W.Growable{0n,N.cells()},xs}},
  W.Entry{24n,2n,W.Inline{W.Rows{q,4n,W.Growable{24n,N.cells()},ys}},W.Unknown{}}}

def inputs(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +s: Nat, +p: Nat, +q: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{v},W.SetAt{2n,W.Long{i},W.SetAt{1n,W.Mutable{s,24n,W.Unknown{}},
  W.SetAt{0n,W.Mutable{r,0n,fields(xs,ys,p,q)},W.BaseLocals{}}}}}

def saved(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +s: Nat, +p: Nat, +q: Nat) -> W.Locals:
  +n = S.rows(ys)
  +b = S.signed_shift(i,10n)
  +cols : W.Slot = W.Growable{0n,N.cells()}
  +dir : W.Slot = W.Mutable{r,0n,fields(xs,ys,p,q)}
  +pool : W.Slot = W.Mutable{s,24n,W.Unknown{}}
  +view : W.Slot = W.Rows{p,4n,cols,xs}
  W.SetAt{4n,W.Long{S.sum(64n,n,1024n)},W.SetAt{7n,pool,W.SetAt{8n,W.Offset{n},W.SetAt{7n,W.Existing{b,W.RowData{4n,cols},0n},
  W.SetAt{6n,view,W.SetAt{7n,dir,W.SetAt{5n,W.Long{n},W.SetAt{7n,pool,W.SetAt{5n,W.Long{P.offset(xs,b)},
  W.SetAt{5n,view,W.SetAt{7n,dir,W.SetAt{4n,W.Long{b},inputs(xs,ys,i,v,r,s,p,q)}}}}}}}}}}}}

def loop(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +s: Nat, +p: Nat, +q: Nat, +m: Nat) -> S.Value:
  +n = S.rows(ys)
  +t = S.sum(64n,n,1024n)
  filling(S.shortfall(n,B.low(32n,t)),n,t,saved(xs,ys,i,v,r,s,p,q),m)

def looped(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +s: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {loop(xs,ys,i,v,r,s,p,q,m) == S.table(N.filled(ys,S.sum(64n,S.rows(ys),1024n))) : S.Value}:
  +n = S.rows(ys)
  +t = S.sum(64n,n,1024n)
  fill(S.shortfall(n,B.low(32n,t)),n,t,saved(xs,ys,i,v,r,s,p,q),m,S.Ones{32n},{==})

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +s: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {W.run_resizes(Target.code(),inputs(xs,ys,i,v,r,s,p,q),m) ==
   N.machine(True{},xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n),B.low(32n,v),loop(xs,ys,i,v,r,s,p,q,m)) : S.Value}:
  {==}

def env(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> G.Env:
  G.Bind{3n,S.word(v),G.Bind{2n,S.word(i),G.Bind{1n,S.put(0n,S.table(ys),S.blank()),
    G.Bind{0n,S.put(0n,S.table(xs),S.blank()),G.EmptyEnv{}}}}}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +m: Nat) ->
  {P.source(1024n,S.Modulo{m},True{},xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n),S.word(B.low(32n,v))) ==
   G.eval(C.tree(),env(xs,ys,i,v),S.Modulo{m}) : S.Value}:
  {==}

# The machine and the source agree for a key and value of 64 bits. Both
# are cut at P.source, so the fill loop is replaced only once.
def executed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +s: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {W.run_resizes(Target.code(),inputs(xs,ys,i,v,r,s,p,q),m) == G.eval(C.tree(),env(xs,ys,i,v),S.Modulo{m}) : S.Value}:
  +b = S.signed_shift(i,10n)
  +o = B.masked(64n,i,1023n)
  +w = B.low(32n,v)
  +middle = P.source(1024n,S.Modulo{m},True{},xs,ys,b,o,S.word(w))
  +run = W.run_resizes(Target.code(),inputs(xs,ys,i,v,r,s,p,q),m)
  +rows = loop(xs,ys,i,v,r,s,p,q,m)
  Equal.trans(S.Value,run,middle,G.eval(C.tree(),env(xs,ys,i,v),S.Modulo{m}),
    Equal.trans(S.Value,run,N.machine(True{},xs,ys,b,o,w,rows),middle,machine(xs,ys,i,v,r,s,p,q,m),
      N.execution(m,True{},xs,ys,b,o,w,rows,looped(xs,ys,i,v,r,s,p,q,m))),
    source(xs,ys,i,v,m))

def Target.execution(xs,ys,key,value,dir,pool,data,pages,m):
  executed(xs,ys,S.bits64(key),S.bits64(value),dir,pool,data,pages,m)
