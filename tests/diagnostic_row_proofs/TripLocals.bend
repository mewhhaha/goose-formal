import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./TripSeedEntry.bend as H
import ./TripStart.bend as B
import ./TripPrior.bend as P

# Materialize the live registers just before round_start. All other
# registers and the shared environment retain their original values.
def inputs(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,i:Nat,ls:W.Locals) -> W.Locals:
  +regs : W.Locals = W.SetAt{26n,W.Pointer{p,xs},W.SetAt{27n,W.Pointer{q,ys},ls}}
  +bases = D.bases(W.SetAt{21n,W.Frame{0n},W.SetAt{22n,W.Saved{},regs}})
  +counts : W.Locals = W.SetAt{7n,W.Long{S.count(xs)},W.SetAt{8n,W.Long{S.count(ys)},bases}}
  +keys : W.Locals = W.SetAt{4n,W.Long{H.bound(xs)},W.SetAt{5n,W.Long{S.count(ys)},W.SetAt{6n,W.Long{i},counts}}}
  D.input(p,xs,W.SetAt{1n,W.Packed{q,S.count(ys),ys},W.SetAt{2n,W.Long{limit},keys}})

def caller(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,i:Nat,ls:W.Locals) -> W.Locals:
  W.new_round(32n,inputs(p,xs,q,ys,limit,i,ls))

def fresh(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,prior:W.Locals,j:Nat,ls:W.Locals) -> W.Locals:
  B.loaded(p,xs,q,ys,B.begun(xs,B.after(p,xs,q,ys,limit,prior,j,ls)))

def enter(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+prior:W.Locals,+j:Nat,+ls:W.Locals) ->
  {W.new_round(32n,fresh(p,xs,q,ys,limit,prior,j,ls)) ==
   caller(p,xs,q,ys,limit,1n,fresh(p,xs,q,ys,limit,prior,j,ls)) : W.Locals}:
  {==}

def cell(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,+i:Nat,j:Nat,
         best:Nat,first:Nat,prior:Nat,ls:W.Locals) -> W.Locals:
  +letters : W.Locals = W.SetAt{28n,W.Small{first},W.SetAt{29n,P.saved(i,prior),inputs(p,xs,q,ys,limit,i,ls)}}
  +cols : W.Locals = W.SetAt{11n,W.Long{j},W.SetAt{12n,W.Long{H.bound(ys)},letters}}
  W.new_round(32n,W.SetAt{9n,W.Long{i},W.SetAt{10n,W.Long{best},cols}})
