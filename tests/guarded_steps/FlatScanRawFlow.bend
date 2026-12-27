import Base
import ./FlatScanFlow.bend as C
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

# Keep the raw locals on the selected path. In particular a returned
# result must leave the saved alias and the next cursor available.
def see(ctx: C.Context,f: W.Flow,+m: Nat,+n: Nat) -> W.Flow:
  match ctx:
    case C.FlatDone{}: F.path(f)
    case C.FlatNext{body,rest}: see(rest,W.limited(body,f,m,n),m,n)
    case C.FlatClose{rest}: see(rest,W.leave(f),m,n)

def join(+f: W.Flow,+middle: W.Flow,+g: W.Flow,
         one: {f == middle : W.Flow},two: {g == middle : W.Flow}) ->
  {f == g : W.Flow}:
  Equal.trans(W.Flow,f,middle,g,one,Equal.sym(W.Flow,g,middle,two))

def selected(+ctx: C.Context,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,
             same: {F.path(f) == F.path(g) : W.Flow}) ->
  {see(ctx,f,m,n) == see(ctx,g,m,n) : W.Flow}:
  match ctx:
    case C.FlatDone{}: same
    case C.FlatClose{+rest}:
      selected(rest,W.leave(f),W.leave(g),m,n,
        join(F.path(W.leave(f)),F.path(W.leave(F.path(g))),F.path(W.leave(g)),
          F.leave(f,F.path(g),same),F.leaving(g)))
    case C.FlatNext{+body,+rest}:
      selected(rest,W.limited(body,f,m,n),W.limited(body,g,m,n),m,n,
        join(F.path(W.limited(body,f,m,n)),F.path(W.limited(body,F.path(g),m,n)),F.path(W.limited(body,g,m,n)),
          F.exec_at(body,f,m,n,F.path(g),same),F.through_limit(body,g,m,W.scratch(),n)))

def use(+ctx: C.Context,+f: W.Flow,+ls: W.Locals,+m: Nat,+n: Nat,+v: W.Slot,+zs: K.Rows(),
        ok: {R.finish(f) == C.result(v,zs) : W.Flow}) ->
  {see(ctx,W.resume(f,ls),m,n) == see(ctx,W.Run{ls,W.Push{v,W.EmptyStack{}},R.state(zs)},m,n) : W.Flow}:
  selected(ctx,W.resume(f,ls),W.Run{ls,W.Push{v,W.EmptyStack{}},R.state(zs)},m,n,
    Equal.trans(W.Flow,F.path(W.resume(f,ls)),R.bind(R.finish(f),ls),R.bind(C.result(v,zs),ls),
      R.resume(f,ls),Equal.cong(W.Flow,W.Flow,x => R.bind(x,ls),R.finish(f),C.result(v,zs),ok)))

def failed(+ctx: C.Context,+f: W.Flow,+ls: W.Locals,+m: Nat,+n: Nat,
           bad: {R.finish(f) == W.Trap{} : W.Flow}) ->
  {see(ctx,W.resume(f,ls),m,n) == see(ctx,W.Trap{},m,n) : W.Flow}:
  selected(ctx,W.resume(f,ls),W.Trap{},m,n,
    Equal.trans(W.Flow,F.path(W.resume(f,ls)),R.bind(R.finish(f),ls),W.Trap{},
      R.resume(f,ls),Equal.cong(W.Flow,W.Flow,x => R.bind(x,ls),R.finish(f),W.Trap{},bad)))
