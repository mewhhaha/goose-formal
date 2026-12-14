import Base
import ./Iteration.bend as I
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

# "pair" means that the second input is also a borrowed interval.
# Otherwise the second operand is a full packed byte slice.
def packed(pair: Bool, c: M.Context, +b: V.Range) -> W.Slot:
  match pair:
    case True{}:
      M.slot(M.right(c),b)
    case False{}:
      I.packed(M.right(c),V.data(b))

def ready(+pair: Bool, called: Bool, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals) -> W.Locals:
  match called:
    case True{}:
      W.SetAt{8n,W.Length{V.size(a)},W.SetAt{7n,W.Index{i,V.size(a)},W.SetAt{6n,W.get(ls,6n),
      W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,M.base(M.left(c),a),W.SetAt{3n,W.Saved{},
      W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,packed(pair,c,b),W.SetAt{0n,M.slot(M.left(c),a),ls}}}}}}}}}
    case False{}:
      +common : W.Locals = W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,M.base(M.left(c),a),
        W.SetAt{6n,W.Saved{},W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Flag{False{}},W.SetAt{3n,W.get(ls,3n),
        W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),ls}}}}}}}}}}
      Bool.pick(W.Locals,pair,
        W.SetAt{13n,W.Length{V.size(a)},W.SetAt{12n,W.Index{i,V.size(a)},W.SetAt{11n,packed(pair,c,b),
        W.SetAt{10n,W.get(ls,10n),common}}}},
        W.SetAt{12n,W.Length{V.size(a)},W.SetAt{11n,W.Index{i,V.size(a)},W.SetAt{10n,packed(pair,c,b),
        common}}})

def update(+pair: Bool, +called: Bool, i: Nat, a: V.Range, b: V.Range, c: M.Context, ls: W.Locals) -> W.Locals:
  +i = i
  +a = a
  +bound = V.size(a)
  +reg = ready(pair,called,i,a,b,c,ls)
  +x = M.load(a,i)
  Bool.pick(W.Locals,called,
    W.SetAt{7n,W.Index{1n+i,bound},W.SetAt{6n,W.Index{i,bound},W.SetAt{5n,W.Small{x},reg}}},
    Bool.pick(W.Locals,pair,
      W.SetAt{12n,W.Index{1n+i,bound},W.SetAt{10n,W.Index{i,bound},W.SetAt{8n,W.Small{x},reg}}},
      W.SetAt{11n,W.Index{1n+i,bound},W.SetAt{9n,W.Index{i,bound},W.SetAt{8n,W.Small{x},reg}}}))

def head(ls: W.Locals) -> W.Slot:
  match ls:
    case W.SetAt{i,v,old}:
      v
    case _:
      W.Unknown{}

def skip(ls: W.Locals) -> W.Locals:
  match ls:
    case W.SetAt{i,v,old}:
      old
    case _:
      W.BaseLocals{}

# Rebuild only the stack of writes over the saved stack pointer. The
# equality on entry checks the sequence and the saved value itself.
def saved(keys: List<&2,Nat>, +ls: W.Locals) -> W.Locals:
  match keys:
    case Nil{}:
      W.SetAt{4n,W.Saved{},skip(ls)}
    case x <> xs:
      W.SetAt{x,head(ls),saved(xs,skip(ls))}

def finish(+pair: Bool, called: Bool, f: W.Flow, +m: Nat, ls: W.Locals) -> S.Value:
  match called:
    case True{}:
      yes : W.Code = W.Step{W.True32{},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
      out : W.Code = W.Step{W.Get{3n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
      save : W.Code = W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}
      done = Bool.pick(W.Code,pair,W.Step{W.Get{3n},W.End{}},
        W.Step{W.Get{4n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}})
      +ls = ls
      frame = Bool.pick(W.Locals,pair,ls,saved([9n,8n,7n,6n,5n,7n,5n,5n],ls))
      compared = W.exec(out,W.leave(W.exec(yes,W.leave(f),m)),m)
      W.observe(W.exec(done,W.leave(W.exec(save,W.resume(compared,frame),m)),m))
    case False{}:
      yes : W.Code = W.Step{W.True32{},W.Step{W.Set{5n},W.Step{W.Get{4n},
        W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}}}}}
      save : W.Code = W.Step{W.Get{5n},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}
      done : W.Code = W.Step{W.Get{6n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}}
      W.observe(W.exec(done,W.leave(W.exec(save,W.leave(W.exec(yes,W.leave(f),m)),m)),m))

def initial(+pair: Bool, called: Bool, +a: V.Range, +b: V.Range, +c: M.Context) -> W.Locals:
  +n = V.size(a)
  +v = M.slot(M.left(c),a)
  +w = packed(pair,c,b)
  +ptr = M.base(M.left(c),a)
  Bool.pick(W.Locals,called,
    W.SetAt{7n,W.Index{0n,n},W.SetAt{4n,ptr,W.SetAt{8n,W.Length{n},W.SetAt{7n,W.Long{0n},
    W.SetAt{6n,v,W.SetAt{3n,W.Saved{},W.SetAt{0n,v,W.SetAt{1n,w,W.BaseLocals{}}}}}}}}},
    Bool.pick(W.Locals,pair,
      W.SetAt{12n,W.Index{0n,n},W.SetAt{7n,ptr,W.SetAt{13n,W.Length{n},W.SetAt{12n,W.Long{0n},
      W.SetAt{4n,W.Flag{False{}},W.SetAt{11n,w,M.saved(c)}}}}}},
      W.SetAt{11n,W.Index{0n,n},W.SetAt{7n,ptr,W.SetAt{12n,W.Length{n},W.SetAt{11n,W.Long{0n},
      W.SetAt{4n,W.Flag{False{}},W.SetAt{10n,w,W.SetAt{9n,v,M.saved(c)}}}}}}}))
