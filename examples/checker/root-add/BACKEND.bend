import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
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

def parts() -> {Target.code() == opening(body(),closing()) : W.Code}:
  {==}

def drive(+code: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  W.dispatch(~W.list_advance,~W.list_loop,~W.receiver_call,code,f,m,140n,140n,48n)

def locals(+owner: W.Slot, +a: Nat, +b: Nat, +c: Nat) -> W.Locals:
  W.SetAt{5n,W.Frame{16n},W.SetAt{4n,W.Frame{0n},L.entry(owner,a,b,c)}}

def after(+tail: W.Code, +last: W.Code, +head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
          +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> S.Value:
  W.observe_enlarged(drive(last,W.leave(drive(tail,W.query_result(head,locals(W.Mutable{record,0n,old},a,b,c),L.active(rows,xs,ys,p,q,r)),m)),m))

# The rest of the code stays closed while the query runs.
def opened(+tail: W.Code, +last: W.Code, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {W.run_lists(opening(tail,last),L.entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,c),m,140n) ==
   after(tail,last,L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m) : S.Value}:
  {==}

def at_word(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
            +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {after(body(),closing(),S.word(x),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m) ==
   L.adding(S.word(x),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m) : S.Value}:
  {==}

def at_end(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {after(body(),closing(),S.boundary(True{},0n),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m) ==
   L.adding(S.boundary(True{},0n),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m) : S.Value}:
  {==}

# The steps are joined with every program and state opaque.
def joined(+run: S.Value, +middle: S.Value, +answer: S.Value, one: {run == middle : S.Value}, two: {middle == answer : S.Value}) -> {run == answer : S.Value}:
  Equal.trans(S.Value,run,middle,answer,one,two)

def Holds(+head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Type:
  {after(body(),closing(),head,rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m) == L.add_source(head,rows,xs,ys,a,b,c) : S.Value}

# Replace the head without running the machine on either form.
def replaced(+head: S.Value, +other: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat,
             same: {head == other : S.Value}, known: Holds(other,rows,xs,ys,record,p,q,r,a,b,c,m)) -> Holds(head,rows,xs,ys,record,p,q,r,a,b,c,m):
  %Equal.sym(S.Value,head,other,same) : Holds(_,rows,xs,ys,record,p,q,r,a,b,c,m)
    known

def word_head(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(S.word(x),rows,xs,ys,record,p,q,r,a,b,c,m):
  joined(after(body(),closing(),S.word(x),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m),L.adding(S.word(x),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m),L.add_source(S.word(x),rows,xs,ys,a,b,c),
    at_word(x,rows,xs,ys,record,p,q,r,a,b,c,m),L.at_word(x,rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m))

def last_head(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(S.boundary(True{},0n),rows,xs,ys,record,p,q,r,a,b,c,m):
  joined(after(body(),closing(),S.boundary(True{},0n),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m),L.adding(S.boundary(True{},0n),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m),
    L.add_source(S.boundary(True{},0n),rows,xs,ys,a,b,c),
    at_end(rows,xs,ys,record,p,q,r,a,b,c,m),L.at_end(rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m))

def no_head(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(S.Fault{},rows,xs,ys,record,p,q,r,a,b,c,m):
  {==}

# The three outcomes of the query.
def loaded(+past: Bool, +inside: Bool, +v: Nat) -> S.Value:
  S.choose(S.bit(past),S.boundary(True{},0n),S.widen32(S.within(inside,S.word(v))))

def at_head(+past: Bool, +inside: Bool, +v: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(loaded(past,inside,v),rows,xs,ys,record,p,q,r,a,b,c,m):
  match past inside:
    case True{} _: replaced(loaded(True{},inside,v),S.boundary(True{},0n),rows,xs,ys,record,p,q,r,a,b,c,m,{==},last_head(rows,xs,ys,record,p,q,r,a,b,c,m))
    case False{} False{}: replaced(loaded(False{},False{},v),S.Fault{},rows,xs,ys,record,p,q,r,a,b,c,m,{==},no_head(rows,xs,ys,record,p,q,r,a,b,c,m))
    case False{} True{}: replaced(loaded(False{},True{},v),S.word(B.extend(31n,32n,v)),rows,xs,ys,record,p,q,r,a,b,c,m,{==},
      word_head(B.extend(31n,32n,v),rows,xs,ys,record,p,q,r,a,b,c,m))

def table_head(+zs: List<&2,List<&2,Nat>>, +i: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(L.source_head(zs,i),rows,xs,ys,record,p,q,r,a,b,c,m):
  +past = Cmp.is_ge(Z.compare(i,S.rows(zs)))
  +inside = Nat.is_lt(i,S.rows(zs))
  +v = S.cell(S.row_at(zs,i),0n)
  replaced(L.source_head(zs,i),loaded(past,inside,v),rows,xs,ys,record,p,q,r,a,b,c,m,{==},at_head(past,inside,v,rows,xs,ys,record,p,q,r,a,b,c,m))

def from_head(+sign: Cmp, +i: Nat, +j: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> Holds(L.first(xs,ys,i,j,sign),rows,xs,ys,record,p,q,r,a,b,c,m):
  match sign:
    case LT{}: replaced(L.first(xs,ys,i,j,LT{}),L.source_head(ys,j),rows,xs,ys,record,p,q,r,a,b,c,m,{==},table_head(ys,j,rows,xs,ys,record,p,q,r,a,b,c,m))
    case EQ{}: replaced(L.first(xs,ys,i,j,EQ{}),L.source_head(xs,i),rows,xs,ys,record,p,q,r,a,b,c,m,{==},table_head(xs,i,rows,xs,ys,record,p,q,r,a,b,c,m))
    case GT{}: replaced(L.first(xs,ys,i,j,GT{}),L.source_head(xs,i),rows,xs,ys,record,p,q,r,a,b,c,m,{==},table_head(xs,i,rows,xs,ys,record,p,q,r,a,b,c,m))

def finished(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {after(body(),closing(),L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m) ==
   L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  +j = L.key_index(a)
  +sign = Z.compare(a,0n)
  %Equal.sym(S.Value,L.machine_first(xs,ys,a,j,sign),L.first(xs,ys,a,j,sign),L.same_first(xs,ys,a,j,sign)) :
    {after(body(),closing(),_,rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m) == L.add_source(L.first(xs,ys,a,j,sign),rows,xs,ys,a,b,c) : S.Value}
    from_head(sign,a,j,rows,xs,ys,record,p,q,r,a,b,c,m)

def executed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {W.run_lists(Target.code(),L.entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,c),m,140n) ==
   L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  +answer = L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c)
  %Equal.sym(W.Code,Target.code(),opening(body(),closing()),parts()) :
    {W.run_lists(_,L.entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,c),m,140n) == answer : S.Value}
    joined(W.run_lists(opening(body(),closing()),L.entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,c),m,140n),
      after(body(),closing(),L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m),answer,
      opened(body(),closing(),rows,xs,ys,record,p,q,r,a,b,c,m),finished(rows,xs,ys,record,p,q,r,a,b,c,m))

def source(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {G.eval(C.tree(),G.Bind{3n,S.word(c),G.Bind{2n,S.word(b),G.Bind{1n,S.word(a),
     G.Bind{0n,S.put(10n,S.table(rows),S.put(11n,S.table(xs),S.put(12n,S.table(ys),S.blank()))),G.EmptyEnv{}}}}},S.Modulo{m}) ==
   L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  {==}

# Exchange the spelling of the inputs before anything runs.
def arranged(+locals: W.Locals, +entry: W.Locals, +env: G.Env, +plain: G.Env, +m: Nat, +answer: S.Value,
             one: {locals == entry : W.Locals}, two: {env == plain : G.Env},
             run: {W.run_lists(Target.code(),entry,m,140n) == answer : S.Value},
             meant: {G.eval(C.tree(),plain,S.Modulo{m}) == answer : S.Value}) ->
  {W.run_lists(Target.code(),locals,m,140n) == G.eval(C.tree(),env,S.Modulo{m}) : S.Value}:
  %Equal.sym(W.Locals,locals,entry,one) : {W.run_lists(Target.code(),_,m,140n) == G.eval(C.tree(),env,S.Modulo{m}) : S.Value}
  %Equal.sym(G.Env,env,plain,two) : {W.run_lists(Target.code(),entry,m,140n) == G.eval(C.tree(),_,S.Modulo{m}) : S.Value}
    joined(W.run_lists(Target.code(),entry,m,140n),answer,G.eval(C.tree(),plain,S.Modulo{m}),run,
      Equal.sym(S.Value,G.eval(C.tree(),plain,S.Modulo{m}),answer,meant))

def Target.execution(rows,xs,ys,value,root,kind,record,p,q,r,m):
  +rows = rows
  +xs = xs
  +ys = ys
  +value = value
  +root = root
  +kind = kind
  +record = record
  +p = p
  +q = q
  +r = r
  +m = m
  +a = S.bits64(value)
  +b = S.bits64(root)
  +c = S.bits64(kind)
  arranged(Target.inputs(rows,xs,ys,value,root,kind,record,p,q,r),L.entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,c),
    C.inputs(rows,xs,ys,value,root,kind),
    G.Bind{3n,S.word(c),G.Bind{2n,S.word(b),G.Bind{1n,S.word(a),
      G.Bind{0n,S.put(10n,S.table(rows),S.put(11n,S.table(xs),S.put(12n,S.table(ys),S.blank()))),G.EmptyEnv{}}}}},m,
    L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c),{==},{==},
    executed(rows,xs,ys,record,p,q,r,a,b,c,m),source(rows,xs,ys,a,b,c,m))
