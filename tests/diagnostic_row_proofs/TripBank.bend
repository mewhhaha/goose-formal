import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z

# Exactly the registers that stay live across a cell update. The
# arithmetic uses slot 0 to select the addition rule. Slots 10 and 11
# are updated after the store, before the next iteration starts.
def copy(+src:W.Locals,ls:W.Locals) -> W.Locals:
  +tail : W.Locals = W.SetAt{29n,W.get(src,29n),W.SetAt{28n,W.get(src,28n),
    W.SetAt{27n,W.get(src,27n),W.SetAt{26n,W.get(src,26n),ls}}}}
  +bases : W.Locals = W.SetAt{25n,W.get(src,25n),W.SetAt{24n,W.get(src,24n),
    W.SetAt{23n,W.get(src,23n),W.SetAt{22n,W.get(src,22n),W.SetAt{21n,W.get(src,21n),tail}}}}}
  +counts : W.Locals = W.SetAt{12n,W.get(src,12n),W.SetAt{11n,W.get(src,11n),
    W.SetAt{10n,W.get(src,10n),W.SetAt{9n,W.get(src,9n),bases}}}}
  +bounds : W.Locals = W.SetAt{8n,W.get(src,8n),W.SetAt{7n,W.get(src,7n),
    W.SetAt{6n,W.get(src,6n),W.SetAt{5n,W.get(src,5n),W.SetAt{4n,W.get(src,4n),counts}}}}}
  W.SetAt{2n,W.get(src,2n),W.SetAt{1n,W.get(src,1n),W.SetAt{0n,W.get(src,0n),bounds}}}

def live(ls:W.Locals) -> W.Locals:
  copy(ls,W.BaseLocals{})

def read(+ls:W.Locals,+ref:W.Locals,+i:Nat,eq:{live(ls) == live(ref) : W.Locals}) ->
  {W.get(live(ls),i) == W.get(live(ref),i) : W.Slot}:
  %eq : {W.get(live(ls),i) == W.get(_,i) : W.Slot}
  {==}

def reset(+ls:W.Locals,+ref:W.Locals,eq:{live(ls) == live(ref) : W.Locals}) ->
  {W.new_round(32n,ls) == W.new_round(32n,copy(live(ref),ls)) : W.Locals}:
  %eq : {W.new_round(32n,ls) == W.new_round(32n,copy(_,ls)) : W.Locals}
  {==}

def advance(j:Nat,best:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{j},W.SetAt{10n,W.Long{best},ls}}

def updated(+ls:W.Locals,+ref:W.Locals,+j:Nat,+best:Nat,eq:{live(ls) == live(ref) : W.Locals}) ->
  {live(advance(j,best,ls)) == live(advance(j,best,live(ref))) : W.Locals}:
  %eq : {live(advance(j,best,ls)) == live(advance(j,best,_)) : W.Locals}
  {==}

def prior(+i:Nat,prev:Nat) -> W.Slot:
  Bool.pick(W.Slot,Cmp.is_le(Z.compare(i,1n)),W.Flag{False{}},W.Small{prev})

def cols(ys:List<&2,Nat>) -> Nat:
  S.sum(64n,S.count(ys),1n)

def row(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,+i:Nat) -> W.Locals:
  +ptrs : W.Locals = W.SetAt{27n,W.Pointer{q,ys},W.SetAt{26n,W.Pointer{p,xs},W.BaseLocals{}}}
  +bases : W.Locals = W.SetAt{25n,W.Frame{1040n},W.SetAt{24n,W.Frame{520n},
    W.SetAt{23n,W.Frame{0n},W.SetAt{22n,W.Saved{},W.SetAt{21n,W.Frame{0n},ptrs}}}}}
  +bounds : W.Locals = W.SetAt{8n,W.Long{S.count(ys)},W.SetAt{7n,W.Long{S.count(xs)},
    W.SetAt{6n,W.Long{i},W.SetAt{5n,W.Long{S.count(ys)},W.SetAt{4n,W.Long{cols(xs)},bases}}}}}
  W.SetAt{2n,W.Long{limit},W.SetAt{1n,W.Packed{q,S.count(ys),ys},W.SetAt{0n,W.DirectSlice{p,S.count(xs),xs},bounds}}}

def activate(+i:Nat,j:Nat,best:Nat,ca:Nat,old:W.Slot,end:Nat,ls:W.Locals) -> W.Locals:
  advance(j,best,W.SetAt{9n,W.Long{i},W.SetAt{12n,W.Long{end},W.SetAt{28n,W.Small{ca},W.SetAt{29n,old,ls}}}})

def cell(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,+i:Nat,j:Nat,best:Nat,ca:Nat,prev:Nat) -> W.Locals:
  activate(i,j,best,ca,prior(i,prev),cols(ys),row(p,xs,q,ys,limit,i))

def seen(bank:W.Locals,ls:W.Locals) -> W.Locals:
  W.new_round(32n,copy(live(bank),ls))

def begin(+ls:W.Locals,+ref:W.Locals) ->
  {live(seen(ref,ls)) == live(ref) : W.Locals}:
  {==}

def increment(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+best:Nat,+ca:Nat,+prev:Nat,
              +ls:W.Locals,+next:Nat,+minimum:Nat,eq:{live(ls) == live(cell(p,xs,q,ys,limit,i,j,best,ca,prev)) : W.Locals}) ->
  {W.new_round(32n,advance(next,minimum,ls)) ==
   seen(cell(p,xs,q,ys,limit,i,next,minimum,ca,prev),advance(next,minimum,ls)) : W.Locals}:
  reset(advance(next,minimum,ls),cell(p,xs,q,ys,limit,i,next,minimum,ca,prev),
    updated(ls,cell(p,xs,q,ys,limit,i,j,best,ca,prev),next,minimum,eq))
