import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./RootLists.bend as L
import ./Wasm.bend as W
import ./Target.bend as Target

# The compiled body in three parts: the frame and the query for the old
# head, the search and the append, and the release of the frame.
def opening(tail: W.Code, last: W.Code) -> W.Code:
  W.Step{W.ReadFrame{}, W.Step{W.Tee{4n}, W.Step{W.Small32{16n}, W.Step{W.Add32{}, W.Step{W.Tee{5n},
  W.Step{W.Get{4n}, W.Step{W.Lt32{}, W.Step{W.Get{5n}, W.Step{W.ReadLimit{}, W.Step{W.Gt32{}, W.Step{W.Or32{},
  W.IfVoid{W.Step{W.Large32{W.Groups{14n, 7n}}, W.Step{W.Abort{W.Groups{8n, 24n}}, W.End{}}}, W.Step{W.Get{5n},
  W.Step{W.Pages{}, W.Step{W.Small32{16n}, W.Step{W.Shl32{}, W.Step{W.Gt32{}, W.IfVoid{W.Step{W.Get{5n},
  W.Step{W.Small32{16n}, W.Step{W.Shr32{}, W.Step{W.Get{5n}, W.Step{W.Mask16{}, W.Step{W.And32{}, W.Step{W.Eqz32{},
  W.Step{W.Eqz32{}, W.Step{W.Add32{}, W.Step{W.Pages{}, W.Step{W.Sub32{}, W.Step{W.Grow{}, W.Step{W.MinusOne{},
  W.Step{W.Eq32{}, W.IfVoid{W.Step{W.Large32{W.Groups{14n, 7n}}, W.Step{W.Abort{W.Groups{3n, 24n}}, W.End{}}},
  W.End{}}}}}}}}}}}}}}}}, W.Step{W.Get{5n}, W.Step{W.WriteFrame{}, W.Block{W.Step{W.Get{0n}, W.Step{W.Get{1n},
  W.Call{W.Groups{105n, 3n}, 2n, Target.callee489(), tail}}}, last}}}}}}}}}}}}}}}}}}}}}

def body() -> W.Code:
  W.Step{W.Tee{11n}, W.Step{W.Set{12n}, W.Step{W.Get{2n}, W.Step{W.Wrap64{}, W.Step{W.Set{5n}, W.Step{W.Get{3n},
  W.Step{W.Wrap64{}, W.Step{W.Set{6n}, W.Block{W.Loop{W.Step{W.Get{12n}, W.Step{W.Const64{0n}, W.Step{W.LtS64{},
  W.Step{W.BrIf{1n}, W.Step{W.Get{0n}, W.Step{W.Large32{W.Groups{8n, 20n}}, W.Call{W.Groups{125n, 23n}, 2n,
  Target.callee3069(), W.Step{W.Small32{140n}, W.Step{W.Add32{}, W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n},
  2n, Target.callee3069(), W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
  W.Step{W.Tee{7n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, W.If64{W.Step{W.Get{7n}, W.Step{W.Load64{}, W.End{}}},
  W.Step{W.Get{7n}, W.Step{W.Large32{W.Groups{17n, 7n}}, W.Step{W.DeadCall{W.Groups{127n, 23n}}, W.End{}}}},
  W.Step{W.Set{13n}, W.Step{W.Get{12n}, W.Step{W.Get{13n}, W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Ge64{},
  W.IfVoid{W.Step{W.Large32{W.Groups{17n, 7n}}, W.Step{W.Abort{W.Groups{4n, 24n}}, W.End{}}}, W.Step{W.Get{13n},
  W.Step{W.Wrap64{}, W.Step{W.Get{12n}, W.Step{W.Wrap64{}, W.Step{W.Small32{4n}, W.Step{W.Shl32{}, W.Step{W.Add32{},
  W.Step{W.Set{7n}, W.Block{W.Step{W.Get{7n}, W.Step{W.Small32{16n}, W.Call{W.Groups{125n, 23n}, 2n,
  Target.callee3069(), W.Step{W.Small32{4n}, W.Step{W.Add32{}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n,
  Target.callee3069(), W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
  W.Step{W.Load32{0n}, W.Step{W.Get{5n}, W.Step{W.Ne32{}, W.Step{W.BrIf{0n}, W.Step{W.Get{7n}, W.Step{W.Small32{16n},
  W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Small32{8n}, W.Step{W.Add32{}, W.Step{W.Small32{4n},
  W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n,
  Target.callee3069(), W.Step{W.Load32{0n}, W.Step{W.Get{6n}, W.Step{W.Ne32{}, W.Step{W.BrIf{0n}, W.Step{W.Br{3n},
  W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.Step{W.Get{7n}, W.Step{W.Small32{16n}, W.Call{W.Groups{125n, 23n}, 2n,
  Target.callee3069(), W.Step{W.Small32{12n}, W.Step{W.Add32{}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n,
  Target.callee3069(), W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
  W.Step{W.Load32{0n}, W.Step{W.ExtendS32{}, W.Step{W.Set{12n}, W.Step{W.Br{0n},
  W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.End{}}, W.Step{W.Get{0n}, W.Step{W.Large32{W.Groups{8n,
  20n}}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Small32{140n}, W.Step{W.Add32{},
  W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Small32{24n},
  W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Tee{7n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{},
  W.If64{W.Step{W.Get{7n}, W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{7n}, W.Step{W.Large32{W.Groups{18n, 7n}},
  W.Step{W.DeadCall{W.Groups{127n, 23n}}, W.End{}}}}, W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Set{12n},
  W.Step{W.Get{0n}, W.Step{W.Large32{W.Groups{8n, 20n}}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
  W.Step{W.Small32{140n}, W.Step{W.Add32{}, W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n,
  Target.callee3069(), W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Set{7n},
  W.Step{W.Get{4n}, W.Step{W.Tee{8n}, W.Step{W.Set{9n}, W.Step{W.Get{1n}, W.Step{W.Wrap64{}, W.Step{W.Set{10n},
  W.Step{W.Get{9n}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Get{10n},
  W.Step{W.Store32{0n}, W.Step{W.Get{8n}, W.Step{W.Small32{4n}, W.Step{W.Add32{}, W.Step{W.Set{9n}, W.Step{W.Get{9n},
  W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Get{5n}, W.Step{W.Store32{0n},
  W.Step{W.Get{8n}, W.Step{W.Small32{8n}, W.Step{W.Add32{}, W.Step{W.Set{5n}, W.Step{W.Get{5n}, W.Step{W.Small32{4n},
  W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Get{6n}, W.Step{W.Store32{0n}, W.Step{W.Get{8n},
  W.Step{W.Small32{12n}, W.Step{W.Add32{}, W.Step{W.Set{5n}, W.Step{W.Get{11n}, W.Step{W.Wrap64{}, W.Step{W.Set{6n},
  W.Step{W.Get{5n}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Get{6n},
  W.Step{W.Store32{0n}, W.Step{W.Get{8n}, W.Step{W.Set{5n}, W.Step{W.Get{7n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{},
  W.If32{W.Step{W.Get{7n}, W.Step{W.Load32{4n}, W.End{}}}, W.Step{W.Get{7n}, W.Step{W.Large32{W.Groups{18n, 7n}},
  W.Step{W.DeadCall{W.Groups{127n, 23n}}, W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Wrap64{}, W.End{}}}}}}},
  W.Step{W.True32{}, W.Step{W.Add32{}, W.Step{W.Set{6n}, W.Step{W.Const64{16n}, W.Step{W.Set{11n}, W.Step{W.Get{7n},
  W.Step{W.Load32{8n}, W.Step{W.Tee{8n}, W.Step{W.Load32{0n}, W.Step{W.Tee{9n}, W.Step{W.Get{8n},
  W.Step{W.Load32{8n}, W.Step{W.Lt32{}, W.Step{W.Get{9n}, W.Step{W.Get{8n}, W.Step{W.Gt32{}, W.Step{W.Or32{},
  W.Step{W.Get{11n}, W.Step{W.Get{8n}, W.Step{W.Get{9n}, W.Step{W.Sub32{}, W.Step{W.Extend32{}, W.Step{W.Gt64{},
  W.Step{W.Or32{}, W.IfVoid{W.Step{W.Large32{W.Groups{18n, 7n}}, W.Step{W.Abort{W.Groups{2n, 24n}}, W.End{}}},
  W.Step{W.Get{9n}, W.Step{W.Get{11n}, W.Step{W.Wrap64{}, W.Step{W.Add32{}, W.Step{W.Tee{10n}, W.Step{W.Pages{},
  W.Step{W.Small32{16n}, W.Step{W.Shl32{}, W.Step{W.Gt32{}, W.IfVoid{W.Step{W.Get{10n}, W.Step{W.Small32{16n},
  W.Step{W.Shr32{}, W.Step{W.Get{10n}, W.Step{W.Mask16{}, W.Step{W.And32{}, W.Step{W.Eqz32{}, W.Step{W.Eqz32{},
  W.Step{W.Add32{}, W.Step{W.Pages{}, W.Step{W.Sub32{}, W.Step{W.Grow{}, W.Step{W.MinusOne{}, W.Step{W.Eq32{},
  W.IfVoid{W.Step{W.Large32{W.Groups{18n, 7n}}, W.Step{W.Abort{W.Groups{3n, 24n}}, W.End{}}}, W.End{}}}}}}}}}}}}}}}},
  W.Step{W.Get{9n}, W.Step{W.Small32{16n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Get{5n},
  W.Step{W.Small32{16n}, W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(), W.Step{W.Small32{16n}, W.Step{W.Copy{},
  W.Step{W.Get{8n}, W.Step{W.Get{10n}, W.Step{W.Store32{0n}, W.Step{W.Get{7n}, W.Step{W.Get{6n},
  W.Step{W.Store32{4n}, W.Step{W.Get{7n}, W.Step{W.Small32{4n}, W.Call{W.Groups{124n, 23n}, 2n, Target.callee3068(),
  W.Block{W.Step{W.Get{7n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, W.Step{W.BrIf{0n}, W.Step{W.Get{7n},
  W.Step{W.Get{6n}, W.Step{W.Large32{W.Groups{18n, 7n}}, W.Step{W.DeadCall{W.Groups{0n, 24n}}, W.End{}}}}}}}}},
  W.Step{W.Get{9n}, W.Step{W.Drop{}, W.Step{W.Get{0n}, W.Step{W.Get{1n}, W.Step{W.Get{12n}, W.Call{W.Groups{106n,
  3n}, 3n, Target.callee490(),
  W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def closing() -> W.Code:
  W.Step{W.Get{4n}, W.Step{W.WriteFrame{}, W.End{}}}

def whole() -> W.Code: opening(body(),closing())

# The function runs on its own or as a call from a walk that ends its
# visit with the receiver. A nested loop may only search.
def drive(+inner: Bool, +code: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  match inner:
    case False{}: W.dispatch(~W.list_advance,~W.walk_loop,~W.receiver_call,code,f,m,140n,140n,48n)
    case True{}: W.dispatch(~W.list_advance,~W.list_loop,~W.receiver_call,code,f,m,140n,140n,48n)

def observe(+inner: Bool, +caller: W.Locals, f: W.Flow) -> S.Value:
  match inner:
    case False{}: W.observe_enlarged(f)
    case True{}: W.left_behind(W.Saved{},W.resume(f,caller))

def run(+inner: Bool, +caller: W.Locals, +code: W.Code, +owner: W.Slot, +fields: W.Slot, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> S.Value:
  observe(inner,caller,drive(inner,code,W.Run{L.entry(inner,owner,a,b,c),W.EmptyStack{},W.Editing{W.Saved{},fields}},m))

def locals(+inner: Bool, +owner: W.Slot, +a: Nat, +b: Nat, +c: Nat) -> W.Locals:
  W.SetAt{5n,W.Frame{16n},W.SetAt{4n,W.Frame{0n},L.entry(inner,owner,a,b,c)}}

def after(+inner: Bool, +caller: W.Locals, +tail: W.Code, +last: W.Code, +head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
          +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> S.Value:
  observe(inner,caller,drive(inner,last,W.leave(drive(inner,tail,W.query_result(head,locals(inner,W.Mutable{record,0n,old},a,b,c),L.active(rows,xs,ys,p,q,r)),m)),m))

# The rest of the code stays closed while the query runs.
def opened(+inner: Bool, +caller: W.Locals, +tail: W.Code, +last: W.Code, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {run(inner,caller,opening(tail,last),W.Mutable{record,0n,old},L.fields(rows,xs,ys,p,q,r),a,b,c,m) ==
   after(inner,caller,tail,last,L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,record,old,p,q,r,a,b,c,m) : S.Value}:
  match inner:
    case False{}: {==}
    case True{}: {==}

def at_word(+inner: Bool, +caller: W.Locals, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
            +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {after(inner,caller,body(),closing(),S.word(x),rows,xs,ys,record,old,p,q,r,a,b,c,m) ==
   L.adding(inner,S.word(x),rows,xs,ys,record,old,p,q,r,a,b,c,m) : S.Value}:
  match inner:
    case False{}: {==}
    case True{}: {==}

def at_end(+inner: Bool, +caller: W.Locals, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {after(inner,caller,body(),closing(),S.boundary(True{},0n),rows,xs,ys,record,old,p,q,r,a,b,c,m) ==
   L.adding(inner,S.boundary(True{},0n),rows,xs,ys,record,old,p,q,r,a,b,c,m) : S.Value}:
  match inner:
    case False{}: {==}
    case True{}: {==}

# The steps are joined with every program and state opaque.
def joined(+run: S.Value, +middle: S.Value, +answer: S.Value, one: {run == middle : S.Value}, two: {middle == answer : S.Value}) -> {run == answer : S.Value}:
  Equal.trans(S.Value,run,middle,answer,one,two)

def Holds(+inner: Bool, +caller: W.Locals, +head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Type:
  {after(inner,caller,body(),closing(),head,rows,xs,ys,record,old,p,q,r,a,b,c,m) == L.add_source(head,rows,xs,ys,a,b,c) : S.Value}

# Replace the head without running the machine on either form.
def replaced(+inner: Bool, +caller: W.Locals, +head: S.Value, +other: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat,
             same: {head == other : S.Value}, known: Holds(inner,caller,other,rows,xs,ys,record,old,p,q,r,a,b,c,m)) -> Holds(inner,caller,head,rows,xs,ys,record,old,p,q,r,a,b,c,m):
  %Equal.sym(S.Value,head,other,same) : Holds(inner,caller,_,rows,xs,ys,record,old,p,q,r,a,b,c,m)
    known

def word_head(+inner: Bool, +caller: W.Locals, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(inner,caller,S.word(x),rows,xs,ys,record,old,p,q,r,a,b,c,m):
  joined(after(inner,caller,body(),closing(),S.word(x),rows,xs,ys,record,old,p,q,r,a,b,c,m),L.adding(inner,S.word(x),rows,xs,ys,record,old,p,q,r,a,b,c,m),L.add_source(S.word(x),rows,xs,ys,a,b,c),
    at_word(inner,caller,x,rows,xs,ys,record,old,p,q,r,a,b,c,m),L.at_word(inner,x,rows,xs,ys,record,old,p,q,r,a,b,c,m))

def last_head(+inner: Bool, +caller: W.Locals, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(inner,caller,S.boundary(True{},0n),rows,xs,ys,record,old,p,q,r,a,b,c,m):
  joined(after(inner,caller,body(),closing(),S.boundary(True{},0n),rows,xs,ys,record,old,p,q,r,a,b,c,m),L.adding(inner,S.boundary(True{},0n),rows,xs,ys,record,old,p,q,r,a,b,c,m),
    L.add_source(S.boundary(True{},0n),rows,xs,ys,a,b,c),
    at_end(inner,caller,rows,xs,ys,record,old,p,q,r,a,b,c,m),L.at_end(inner,rows,xs,ys,record,old,p,q,r,a,b,c,m))

def no_head(+inner: Bool, +caller: W.Locals, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(inner,caller,S.Fault{},rows,xs,ys,record,old,p,q,r,a,b,c,m):
  match inner:
    case False{}: {==}
    case True{}: {==}

# The three outcomes of the query.
def loaded(+past: Bool, +inside: Bool, +v: Nat) -> S.Value:
  S.choose(S.bit(past),S.boundary(True{},0n),S.widen32(S.within(inside,S.word(v))))

def at_head(+inner: Bool, +caller: W.Locals, +past: Bool, +inside: Bool, +v: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(inner,caller,loaded(past,inside,v),rows,xs,ys,record,old,p,q,r,a,b,c,m):
  match past inside:
    case True{} _: replaced(inner,caller,loaded(True{},inside,v),S.boundary(True{},0n),rows,xs,ys,record,old,p,q,r,a,b,c,m,{==},last_head(inner,caller,rows,xs,ys,record,old,p,q,r,a,b,c,m))
    case False{} False{}: replaced(inner,caller,loaded(False{},False{},v),S.Fault{},rows,xs,ys,record,old,p,q,r,a,b,c,m,{==},no_head(inner,caller,rows,xs,ys,record,old,p,q,r,a,b,c,m))
    case False{} True{}: replaced(inner,caller,loaded(False{},True{},v),S.word(B.extend(31n,32n,v)),rows,xs,ys,record,old,p,q,r,a,b,c,m,{==},
      word_head(inner,caller,B.extend(31n,32n,v),rows,xs,ys,record,old,p,q,r,a,b,c,m))

def table_head(+inner: Bool, +caller: W.Locals, +zs: List<&2,List<&2,Nat>>, +i: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(inner,caller,L.source_head(zs,i),rows,xs,ys,record,old,p,q,r,a,b,c,m):
  +past = Cmp.is_ge(Z.compare(i,S.rows(zs)))
  +inside = Nat.is_lt(i,S.rows(zs))
  +v = S.cell(S.row_at(zs,i),0n)
  replaced(inner,caller,L.source_head(zs,i),loaded(past,inside,v),rows,xs,ys,record,old,p,q,r,a,b,c,m,{==},at_head(inner,caller,past,inside,v,rows,xs,ys,record,old,p,q,r,a,b,c,m))

def from_head(+inner: Bool, +caller: W.Locals, +sign: Cmp, +i: Nat, +j: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(inner,caller,L.first(xs,ys,i,j,sign),rows,xs,ys,record,old,p,q,r,a,b,c,m):
  match sign:
    case LT{}: replaced(inner,caller,L.first(xs,ys,i,j,LT{}),L.source_head(ys,j),rows,xs,ys,record,old,p,q,r,a,b,c,m,{==},table_head(inner,caller,ys,j,rows,xs,ys,record,old,p,q,r,a,b,c,m))
    case EQ{}: replaced(inner,caller,L.first(xs,ys,i,j,EQ{}),L.source_head(xs,i),rows,xs,ys,record,old,p,q,r,a,b,c,m,{==},table_head(inner,caller,xs,i,rows,xs,ys,record,old,p,q,r,a,b,c,m))
    case GT{}: replaced(inner,caller,L.first(xs,ys,i,j,GT{}),L.source_head(xs,i),rows,xs,ys,record,old,p,q,r,a,b,c,m,{==},table_head(inner,caller,xs,i,rows,xs,ys,record,old,p,q,r,a,b,c,m))

def finished(+inner: Bool, +caller: W.Locals, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {after(inner,caller,body(),closing(),L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,record,old,p,q,r,a,b,c,m) ==
   L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  +j = L.key_index(a)
  +sign = Z.compare(a,0n)
  %Equal.sym(S.Value,L.machine_first(xs,ys,a,j,sign),L.first(xs,ys,a,j,sign),L.same_first(xs,ys,a,j,sign)) :
    {after(inner,caller,body(),closing(),_,rows,xs,ys,record,old,p,q,r,a,b,c,m) == L.add_source(L.first(xs,ys,a,j,sign),rows,xs,ys,a,b,c) : S.Value}
    from_head(inner,caller,sign,a,j,rows,xs,ys,record,old,p,q,r,a,b,c,m)

def executed(+inner: Bool, +caller: W.Locals, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {run(inner,caller,opening(body(),closing()),W.Mutable{record,0n,old},L.fields(rows,xs,ys,p,q,r),a,b,c,m) ==
   L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  joined(run(inner,caller,opening(body(),closing()),W.Mutable{record,0n,old},L.fields(rows,xs,ys,p,q,r),a,b,c,m),
    after(inner,caller,body(),closing(),L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,record,old,p,q,r,a,b,c,m),
    L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c),
    opened(inner,caller,body(),closing(),rows,xs,ys,record,old,p,q,r,a,b,c,m),finished(inner,caller,rows,xs,ys,record,old,p,q,r,a,b,c,m))

def named() -> {opening(body(),closing()) == whole() : W.Code}:
  {==}

# The same with the body under its short name.
def nested(+caller: W.Locals, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {run(True{},caller,whole(),W.Mutable{record,0n,old},L.fields(rows,xs,ys,p,q,r),a,b,c,m) ==
   L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  %named() : {run(True{},caller,_,W.Mutable{record,0n,old},L.fields(rows,xs,ys,p,q,r),a,b,c,m) ==
      L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}
    executed(True{},caller,rows,xs,ys,record,old,p,q,r,a,b,c,m)
