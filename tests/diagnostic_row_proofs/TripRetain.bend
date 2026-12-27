import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Wasm.bend as W
import ./TripBank.bend as B
import ./TripPrice.bend as A
import ./TripMinimum.bend as M
import ./TripUp.bend as U
import ./TripFee.bend as H

# All three conditional loads retain the index needed by the final
# store. Before the swap test, the byte and price must also survive.
def short(+ls:W.Locals) -> W.Locals:
  W.SetAt{13n,W.get(ls,13n),B.live(ls)}

def before(+ls:W.Locals) -> W.Locals:
  W.SetAt{30n,W.get(ls,30n),W.SetAt{14n,W.get(ls,14n),short(ls)}}

def keep(+r:Rows.Row,ls:W.Locals) -> W.Locals:
  match r:
    case Rows.Prev2{}: short(ls)
    case Rows.Prev{}: before(ls)
    case Rows.Curr{}: before(ls)

def steps(+r:Rows.Row,+j:Nat,+ls:W.Locals,+v:Nat,+save:Bool) ->
  {keep(r,M.chosen(Cells.pins(r,j,ls),Cells.pins(r,j,Cells.pins(r,j,ls)),v,save)) == keep(r,ls) : W.Locals}:
  match r save:
    case Rows.Prev2{} True{}: {==}
    case Rows.Prev2{} False{}: {==}
    case Rows.Prev{} True{}: {==}
    case Rows.Prev{} False{}: {==}
    case Rows.Curr{} True{}: {==}
    case Rows.Curr{} False{}: {==}

def retained(+r:Rows.Row,+j:Nat,+ls:W.Locals,+v:Nat,+best:Nat,+ref:W.Locals,eq:{keep(r,ls) == ref : W.Locals}) ->
  {keep(r,M.updated(r,j,v,best,ls)) == ref : W.Locals}:
  Equal.trans(W.Locals,keep(r,M.updated(r,j,v,best,ls)),keep(r,ls),ref,
    steps(r,j,ls,v,A.keep(v,best)),eq)

def picked(+ls:W.Locals,+next:W.Locals,+v:Nat,+best:Nat,+save:Bool,
           eq:{W.get(ls,15n) == W.Long{best} : W.Slot}) ->
  {W.get(M.chosen(ls,next,v,save),15n) == W.Long{Bool.pick(Nat,save,best,v)} : W.Slot}:
  match save:
    case True{}: eq
    case False{}: {==}

def least(+best:Nat,+v:Nat) -> Nat:
  Bool.pick(Nat,A.keep(v,best),best,v)

def value(+r:Rows.Row,+j:Nat,+ls:W.Locals,+v:Nat,+best:Nat,
          eq:{W.get(ls,15n) == W.Long{best} : W.Slot}) ->
  {W.get(M.updated(r,j,v,best,ls),15n) == W.Long{least(best,v)} : W.Slot}:
  +once = Cells.pins(r,j,ls)
  picked(once,Cells.pins(r,j,once),v,best,A.keep(v,best),
    Equal.trans(W.Slot,W.get(once,15n),W.get(ls,15n),W.Long{best},M.current(r,j,ls),eq))

def record(j:Nat,cost:Nat,cb:Nat,bank:W.Locals) -> W.Locals:
  W.SetAt{30n,W.Small{cb},W.SetAt{14n,W.Long{cost},W.SetAt{13n,W.Long{j},B.live(bank)}}}

def read(+ls:W.Locals,+ref:W.Locals,+n:Nat,eq:{before(ls) == ref : W.Locals}) ->
  {W.get(before(ls),n) == W.get(ref,n) : W.Slot}:
  %eq : {W.get(before(ls),n) == W.get(_,n) : W.Slot}
  {==}

def required(+ls:W.Locals,+ref:W.Locals,+n:Nat,eq:{short(ls) == ref : W.Locals}) ->
  {W.get(short(ls),n) == W.get(ref,n) : W.Slot}:
  %eq : {W.get(short(ls),n) == W.get(_,n) : W.Slot}
  {==}

def forget(+ls:W.Locals,+ref:W.Locals,eq:{before(ls) == ref : W.Locals}) ->
  {short(ls) == short(ref) : W.Locals}:
  %eq : {short(ls) == short(_) : W.Locals}
  {==}

def restore(+ls:W.Locals,+ref:W.Locals,eq:{short(ls) == ref : W.Locals}) ->
  {B.live(ls) == B.live(ref) : W.Locals}:
  %eq : {B.live(ls) == B.live(_) : W.Locals}
  {==}

def local(j:Nat,x:Nat,n:Nat,cb:Nat,ls:W.Locals) -> W.Locals:
  H.stored(cb,H.history(x,n,W.SetAt{13n,W.Long{j},ls}))

def begin(+j:Nat,+x:Nat,+n:Nat,+cb:Nat,+ls:W.Locals,+fee:Bool,+v:Nat,+bank:W.Locals,
          ok:{B.live(ls) == B.live(bank) : W.Locals}) ->
  {before(U.applied(v,H.applied(fee,local(j,x,n,cb,ls)))) == record(j,H.price(fee),cb,bank) : W.Locals}:
  match fee:
    case False{}:
      %ok : {before(U.applied(v,H.free(local(j,x,n,cb,ls)))) ==
        W.SetAt{30n,W.Small{cb},W.SetAt{14n,W.Long{0n},W.SetAt{13n,W.Long{j},_}}} : W.Locals}
      {==}
    case True{}:
      %ok : {before(U.applied(v,H.full(local(j,x,n,cb,ls)))) ==
        W.SetAt{30n,W.Small{cb},W.SetAt{14n,W.Long{1n},W.SetAt{13n,W.Long{j},_}}} : W.Locals}
      {==}
