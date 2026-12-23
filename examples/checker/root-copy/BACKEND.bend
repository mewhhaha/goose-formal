import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
import ./RootMachine.bend as R
import ./RootLists.bend as L
import ./RootAdd.bend as A
import ./RootCopy.bend as P
import ./RootWalk.bend as N
import ./RootTree.bend as T
import ./RootEnter.bend as E
import ./Wasm.bend as W
import ./Target.bend as Target

# The compiled body around its calls.
def opening(+head: W.Code, tail: W.Code) -> W.Code:
  W.Block{W.Step{W.Get{0n}, W.Step{W.Get{2n}, W.Call{W.Groups{105n, 3n}, 2n, head, tail}}}, W.End{}}

def first_head(+head: W.Code, tail: W.Code) -> W.Code:
  W.Step{W.Set{3n}, W.Block{W.Step{W.Get{3n}, W.Step{W.Const64{0n}, W.Step{W.GeS64{}, W.Step{W.BrIf{0n},
  W.Step{W.Br{1n}, W.End{}}}}}}, W.Step{W.Get{0n}, W.Step{W.Get{1n}, W.Call{W.Groups{105n, 3n}, 2n,
  head, tail}}}}}

def second_head(+index: W.Code, tail: W.Code) -> W.Code:
  W.Step{W.Set{4n}, W.Block{W.Step{W.Get{4n}, W.Step{W.Get{3n}, W.Step{W.Ne64{}, W.Step{W.BrIf{0n},
  W.Step{W.Br{1n}, W.End{}}}}}}, W.Block{W.Step{W.Get{4n}, W.Step{W.Const64{0n}, W.Step{W.GeS64{},
  W.Step{W.BrIf{0n}, W.Step{W.Get{0n}, W.Step{W.Get{1n}, W.Step{W.Get{3n}, W.Call{W.Groups{106n, 3n}, 3n,
  index, W.Step{W.Br{1n}, W.End{}}}}}}}}}}, tail}}}

# One visit, up to the call for its row.
def visit(callee: W.Code, tail: W.Code) -> W.Code:
  W.Step{W.Get{3n}, W.Step{W.Const64{0n}, W.Step{W.LtS64{}, W.Step{W.BrIf{1n}, W.Step{W.Get{3n}, W.Step{W.Get{4n},
  W.Step{W.Eq64{}, W.Step{W.BrIf{1n}, W.Step{W.Get{0n}, W.Step{W.Large32{W.Groups{8n, 20n}}, W.Call{W.Groups{125n,
  23n}, 2n, R.resolver(), W.Step{W.Small32{140n}, W.Step{W.Add32{}, W.Step{W.Small32{24n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n,
  R.resolver(), W.Step{W.Tee{9n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, W.If64{W.Step{W.Get{9n},
  W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{9n}, W.Step{W.Large32{W.Groups{29n, 7n}},
  W.Step{W.DeadCall{W.Groups{127n, 23n}}, W.End{}}}}, W.Step{W.Set{5n}, W.Step{W.Get{3n}, W.Step{W.Get{5n},
  W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Ge64{}, W.IfVoid{W.Step{W.Large32{W.Groups{29n, 7n}},
  W.Step{W.Abort{W.Groups{4n, 24n}}, W.End{}}}, W.Step{W.Get{5n}, W.Step{W.Wrap64{}, W.Step{W.Get{3n},
  W.Step{W.Wrap64{}, W.Step{W.Small32{4n}, W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Small32{16n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{4n}, W.Step{W.Add32{},
  W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{4n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Load32{0n}, W.Step{W.ExtendS32{}, W.Step{W.Set{5n},
  W.Step{W.Get{0n}, W.Step{W.Large32{W.Groups{8n, 20n}}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(),
  W.Step{W.Small32{140n}, W.Step{W.Add32{}, W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n,
  R.resolver(), W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(),
  W.Step{W.Tee{9n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, W.If64{W.Step{W.Get{9n}, W.Step{W.Load64{}, W.End{}}},
  W.Step{W.Get{9n}, W.Step{W.Large32{W.Groups{29n, 7n}}, W.Step{W.DeadCall{W.Groups{127n, 23n}}, W.End{}}}},
  W.Step{W.Set{6n}, W.Step{W.Get{3n}, W.Step{W.Set{7n}, W.Step{W.Get{6n}, W.Step{W.Wrap64{}, W.Step{W.Get{7n},
  W.Step{W.Wrap64{}, W.Step{W.Small32{4n}, W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Small32{16n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{8n}, W.Step{W.Add32{},
  W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{4n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Load32{0n}, W.Step{W.ExtendS32{}, W.Step{W.Set{6n},
  W.Step{W.Get{0n}, W.Step{W.Large32{W.Groups{8n, 20n}}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(),
  W.Step{W.Small32{140n}, W.Step{W.Add32{}, W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n,
  R.resolver(), W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(),
  W.Step{W.Tee{9n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, W.If64{W.Step{W.Get{9n}, W.Step{W.Load64{}, W.End{}}},
  W.Step{W.Get{9n}, W.Step{W.Large32{W.Groups{30n, 7n}}, W.Step{W.DeadCall{W.Groups{127n, 23n}}, W.End{}}}},
  W.Step{W.Set{7n}, W.Step{W.Get{3n}, W.Step{W.Set{8n}, W.Step{W.Get{7n}, W.Step{W.Wrap64{}, W.Step{W.Get{8n},
  W.Step{W.Wrap64{}, W.Step{W.Small32{4n}, W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Small32{16n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{12n}, W.Step{W.Add32{},
  W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{4n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Load32{0n}, W.Step{W.ExtendS32{}, W.Step{W.Set{3n},
  W.Step{W.Get{0n}, W.Step{W.Get{1n}, W.Step{W.Get{5n}, W.Step{W.Get{6n}, W.Call{W.Groups{107n, 3n}, 4n,
  callee,
  tail}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def back() -> W.Code: W.Step{W.Br{0n}, W.End{}}

def walking(turn: W.Code) -> W.Code:
  W.Block{W.Loop{turn, W.End{}}, W.Step{W.Br{0n}, W.End{}}}

def scope(+ls: W.Locals) -> W.Locals:
  W.SetAt{8n, W.Unknown{}, W.SetAt{7n, W.Unknown{}, W.SetAt{9n, W.Unknown{}, W.SetAt{6n, W.Unknown{}, W.SetAt{7n,
  W.Unknown{}, W.SetAt{6n, W.Unknown{}, W.SetAt{9n, W.Unknown{}, W.SetAt{5n, W.Unknown{}, W.SetAt{5n, W.Unknown{},
  W.SetAt{9n, W.Unknown{},ls}}}}}}}}}}


def parts() ->
  {Target.code() == opening(Target.callee489(),first_head(Target.callee489(),second_head(Target.callee490(),walking(visit(A.whole(),back()))))) : W.Code}:
  {==}

def start(+owner: W.Slot, +a: Nat, +b: Nat, +first: Nat, +stop: Nat) -> W.Locals:
  W.SetAt{4n,W.Long{stop},W.SetAt{3n,W.Long{first},W.SetAt{2n,W.Long{b},W.SetAt{1n,W.Long{a},W.SetAt{0n,owner,W.BaseLocals{}}}}}}

def header(+rows: List<&2,List<&2,Nat>>, +p: Nat) -> W.Slot:
  W.Rows{p,16n,W.Growable{140n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Column{8n,2n,W.Dword{},W.Column{12n,3n,W.Dword{},W.Unknown{}}}}}},rows}

# The caller's locals at the call.
def caller(+rows: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot, +p: Nat, +at: Nat, +ls: W.Locals) -> W.Locals:
  +pointer : W.Slot = W.Mutable{record,140n,old}
  W.SetAt{3n,W.Long{P.column(rows,at,3n)},W.SetAt{8n,W.Long{at},W.SetAt{7n,header(rows,p),W.SetAt{9n,pointer,
  W.SetAt{6n,W.Long{P.column(rows,at,2n)},W.SetAt{7n,W.Long{at},W.SetAt{6n,header(rows,p),W.SetAt{9n,pointer,
  W.SetAt{5n,W.Long{P.column(rows,at,1n)},W.SetAt{5n,header(rows,p),W.SetAt{9n,pointer,W.SetAt{3n,W.Long{at},ls}}}}}}}}}}}}

def round(+past: Bool, +same: Bool, +order: Cmp, +next: Nat, +value: S.Value, +fields: W.Slot) -> W.Round:
  Bool.pick(W.Round,past,W.Rest{fields},Bool.pick(W.Round,same,W.Rest{fields},Bool.pick(W.Round,Cmp.is_ge(order),W.Astray{},
    Bool.pick(W.Round,Cmp.is_lt(order),Bool.pick(W.Round,Cmp.is_lt(order),Bool.pick(W.Round,Cmp.is_lt(order),
      Bool.pick(W.Round,W.completes(value),W.Again{W.Long{next},W.with_result(fields,value)},W.Astray{}),W.Astray{}),W.Astray{}),W.Astray{}))))

def held(+callee: W.Code, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
         +p: Nat, +q: Nat, +r: Nat, +a: Nat, +at: Nat, +ls: W.Locals, +m: Nat) -> S.Value:
  A.run(True{},caller(rows,record,old,p,at,ls),callee,W.Mutable{record,0n,old},L.fields(rows,xs,ys,p,q,r),a,P.column(rows,at,1n),P.column(rows,at,2n),m)

# The code of the callee stays closed while the visit loads its row.
def taken(+callee: W.Code, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
          +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +first: Nat, +at: Nat, +stop: Nat, +m: Nat) ->
  {W.take_round(visit(callee,back()),3n,W.Long{at},scope(start(W.Mutable{record,0n,old},a,b,first,stop)),L.fields(rows,xs,ys,p,q,r),m,140n) ==
   round(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop),Nat.cmp(at,S.rows(rows)),P.column(rows,at,3n),
     held(callee,rows,xs,ys,record,old,p,q,r,a,at,scope(start(W.Mutable{record,0n,old},a,b,first,stop)),m),L.fields(rows,xs,ys,p,q,r)) : W.Round}:
  {==}

def stepped(+code: W.Code, +n: Nat, +ls: W.Locals, +m: Nat, +one: W.Round, +two: W.Round, +goal: S.Value, same: {one == two : W.Round},
            rest: {W.after_round(two,W.relay(n,code,3n,W.round_cursor(two),ls,W.round_fields(two),m,140n)) == goal : S.Value}) ->
  {W.after_round(one,W.relay(n,code,3n,W.round_cursor(one),ls,W.round_fields(one),m,140n)) == goal : S.Value}:
  %Equal.sym(W.Round,one,two,same) : {W.after_round(_,W.relay(n,code,3n,W.round_cursor(_),ls,W.round_fields(_),m,140n)) == goal : S.Value}
    rest

# One visit against one step of the specification. The next visit reads
# the tables that the call left behind.
def turn(+code: W.Code, +n: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, +r: Nat, +ls: W.Locals, +m: Nat,
         +past: Bool, +same: Bool, +order: Cmp, +next: Nat, +value: S.Value, +later: S.Value,
         rest: {W.relay(n,code,3n,W.Long{next},ls,L.fields(P.table(value,10n),P.table(value,11n),P.table(value,12n),p,q,r),m,140n) == later : S.Value}) ->
  {W.after_round(round(past,same,order,next,value,L.fields(rows,xs,ys,p,q,r)),
     W.relay(n,code,3n,W.round_cursor(round(past,same,order,next,value,L.fields(rows,xs,ys,p,q,r))),ls,W.round_fields(round(past,same,order,next,value,L.fields(rows,xs,ys,p,q,r))),m,140n)) ==
   S.choose(S.bit(past),L.receiver(rows,xs,ys),S.choose(S.bit(same),L.receiver(rows,xs,ys),
     S.choose(S.bit(Cmp.is_lt(order)),S.seq(value,later),S.Fault{}))) : S.Value}:
  match past same order value:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} EQ{} _: {==}
    case False{} False{} GT{} _: {==}
    case False{} False{} LT{} S.Fault{}: {==}
    case False{} False{} LT{} S.Good{x}: rest

def filled(+past: Bool, +same: Bool, +order: Cmp, +next: Nat, +one: S.Value, +two: S.Value, +fields: W.Slot, equal: {one == two : S.Value}) ->
  {round(past,same,order,next,one,fields) == round(past,same,order,next,two,fields) : W.Round}:
  %equal : {round(past,same,order,next,one,fields) == round(past,same,order,next,_,fields) : W.Round}
    {==}

def visited(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
          +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +first: Nat, +at: Nat, +stop: Nat, +m: Nat,
          equal: {held(A.whole(),rows,xs,ys,record,old,p,q,r,a,at,scope(start(W.Mutable{record,0n,old},a,b,first,stop)),m) == P.added(rows,xs,ys,a,at) : S.Value}) ->
  {W.take_round(visit(A.whole(),back()),3n,W.Long{at},scope(start(W.Mutable{record,0n,old},a,b,first,stop)),L.fields(rows,xs,ys,p,q,r),m,140n) ==
   round(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop),Nat.cmp(at,S.rows(rows)),P.column(rows,at,3n),
     P.added(rows,xs,ys,a,at),L.fields(rows,xs,ys,p,q,r)) : W.Round}:
  +ls = scope(start(W.Mutable{record,0n,old},a,b,first,stop))
  +one = held(A.whole(),rows,xs,ys,record,old,p,q,r,a,at,ls,m)
  +two = P.added(rows,xs,ys,a,at)
  Equal.trans(W.Round,W.take_round(visit(A.whole(),back()),3n,W.Long{at},ls,L.fields(rows,xs,ys,p,q,r),m,140n),
    round(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop),Nat.cmp(at,S.rows(rows)),P.column(rows,at,3n),one,L.fields(rows,xs,ys,p,q,r)),
    round(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop),Nat.cmp(at,S.rows(rows)),P.column(rows,at,3n),two,L.fields(rows,xs,ys,p,q,r)),
    taken(A.whole(),rows,xs,ys,record,old,p,q,r,a,b,first,at,stop,m),
    filled(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop),Nat.cmp(at,S.rows(rows)),P.column(rows,at,3n),one,two,L.fields(rows,xs,ys,p,q,r),equal))

def walk(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot,
         +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +first: Nat, +at: Nat, +stop: Nat, +m: Nat) ->
  {W.relay(fuel,visit(A.whole(),back()),3n,W.Long{at},scope(start(W.Mutable{record,0n,old},a,b,first,stop)),L.fields(rows,xs,ys,p,q,r),m,140n) ==
   P.copying(fuel,rows,xs,ys,a,at,stop) : S.Value}:
  match fuel:
    case 0n: {==}
    case 1n+ +n:
      +ls = scope(start(W.Mutable{record,0n,old},a,b,first,stop))
      +code = visit(A.whole(),back())
      +value = P.added(rows,xs,ys,a,at)
      +next = P.column(rows,at,3n)
      +later = P.copying(n,P.table(value,10n),P.table(value,11n),P.table(value,12n),a,next,stop)
      stepped(code,n,ls,m,W.take_round(code,3n,W.Long{at},ls,L.fields(rows,xs,ys,p,q,r),m,140n),
        round(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop),Nat.cmp(at,S.rows(rows)),next,value,L.fields(rows,xs,ys,p,q,r)),
        S.choose(S.bit(Cmp.is_lt(Z.compare(at,0n))),L.receiver(rows,xs,ys),S.choose(S.bit(Nat.is_eq(at,stop)),L.receiver(rows,xs,ys),
          S.choose(S.bit(Cmp.is_lt(Nat.cmp(at,S.rows(rows)))),S.seq(value,later),S.Fault{}))),
        visited(rows,xs,ys,record,old,p,q,r,a,b,first,at,stop,m,
          A.nested(caller(rows,record,old,p,at,ls),rows,xs,ys,record,old,p,q,r,a,P.column(rows,at,1n),P.column(rows,at,2n),m)),
        turn(code,n,rows,xs,ys,p,q,r,ls,m,Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop),Nat.cmp(at,S.rows(rows)),next,value,later,
          walk(n,P.table(value,10n),P.table(value,11n),P.table(value,12n),record,old,p,q,r,a,b,first,next,stop,m)))

def entry(+owner: W.Slot, +a: Nat, +b: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{b},W.SetAt{1n,W.Long{a},W.SetAt{0n,owner,W.BaseLocals{}}}}

def drive(+code: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  W.dispatch(~W.list_advance,~W.walk_loop,~W.receiver_call,code,f,m,140n,140n,48n)

def rest(+tail: W.Code, f: W.Flow, +m: Nat) -> S.Value:
  W.observe_enlarged(drive(W.End{},W.leave(drive(tail,f,m)),m))

def last(+tail: W.Code, f: W.Flow, +m: Nat) -> S.Value:
  W.observe_enlarged(W.leave(drive(tail,f,m)))

def ended(f: W.Flow, +m: Nat) -> {W.observe_enlarged(drive(W.End{},f,m)) == W.observe_enlarged(f) : S.Value}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Fork{b,y,n}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Trap{}: {==}

def state(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, +r: Nat) -> W.State:
  W.Editing{W.Saved{},L.fields(rows,xs,ys,p,q,r)}

def budgeted(+code: W.Code, +ls: W.Locals, +m: Nat, +size: Nat) -> S.Value:
  W.observe_enlarged(W.dispatch(~W.list_advance,~W.walk_loop,~W.receiver_call,code,W.Run{ls,W.EmptyStack{},W.initial(W.get(ls,0n))},m,140n,140n,size))

def allowed() -> {W.allowance(Target.code()) == 48n : Nat}:
  {==}

def begun(+tail: W.Code, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {budgeted(opening(Target.callee489(),tail),entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),m,48n) ==
   rest(tail,W.query_result(L.machine_first(xs,ys,b,L.key_index(b),Z.compare(b,0n)),entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),state(rows,xs,ys,p,q,r)),m) : S.Value}:
  {==}

def one(+ls: W.Locals, +x: Nat) -> W.Locals: W.SetAt{3n,W.Long{x},ls}

def firsts(+tail: W.Code, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {last(first_head(Target.callee489(),tail),W.query_result(S.word(x),entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),state(rows,xs,ys,p,q,r)),m) ==
   S.choose(S.bit(Cmp.is_ge(Z.compare(x,0n))),
     last(tail,W.query_result(L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m),
     L.receiver(rows,xs,ys)) : S.Value}:
  {==}

def indexed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot, +a: Nat, +x: Nat, +m: Nat) -> S.Value:
  L.called(rows,xs,ys,record,old,a,x,m)

def seconds(+turn: W.Code, +x: Nat, +y: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {last(second_head(Target.callee490(),walking(turn)),W.query_result(S.word(y),one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m) ==
   S.choose(S.bit(Bool.not(Nat.is_eq(y,x))),S.choose(S.bit(Cmp.is_ge(Z.compare(y,0n))),
     last(walking(turn),W.Run{start(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,x,y),W.EmptyStack{},state(rows,xs,ys,p,q,r)},m),
     indexed(rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),a,x,m)),
     L.receiver(rows,xs,ys)) : S.Value}:
  {==}

def none(+turn: W.Code, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {last(second_head(Target.callee490(),walking(turn)),W.query_result(S.boundary(True{},0n),one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m) ==
   S.choose(S.bit(Bool.not(S.negative_equal(0n,x))),indexed(rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),a,x,m),L.receiver(rows,xs,ys)) : S.Value}:
  {==}

def walks(f: W.Flow, +m: Nat) -> S.Value:
  W.observe_enlarged(W.leave(drive(back(),W.leave(drive(W.End{},f,m)),m)))

def entered(+turn: W.Code, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {last(walking(turn),W.Run{ls,W.EmptyStack{},st},m) == walks(W.walk_loop(turn,ls,st,drive(turn,W.Run{ls,W.EmptyStack{},st},m),m,140n),m) : S.Value}:
  {==}

def picked(+turn: W.Code, +ls: W.Locals, +st: W.State, +first: W.Flow, +m: Nat, known: {W.relays(turn) == True{} : Bool}) ->
  {walks(W.walk_loop(turn,ls,st,first,m,140n),m) == walks(W.list_rounds(turn,ls,st,first,m,140n),m) : S.Value}:
  %Equal.sym(Bool,W.relays(turn),True{},known) :
    {walks(Bool.pick(W.Flow,_,W.list_rounds(turn,ls,st,first,m,140n),W.list_loop(turn,ls,st,first,m,140n)),m) == walks(W.list_rounds(turn,ls,st,first,m,140n),m) : S.Value}
    {==}

def rounds(+callee: W.Code, +first: W.Flow, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +x: Nat, +y: Nat, +m: Nat) ->
  {walks(W.list_rounds(visit(callee,back()),start(W.Mutable{record,0n,old},a,b,x,y),state(rows,xs,ys,p,q,r),first,m,140n),m) ==
   L.settled(W.relay(1n+S.rows(rows),visit(callee,back()),3n,W.Long{x},scope(start(W.Mutable{record,0n,old},a,b,x,y)),L.fields(rows,xs,ys,p,q,r),m,140n)) : S.Value}:
  {==}

def recognized() -> {W.relays(visit(A.whole(),back())) == True{} : Bool}:
  {==}

def joined(+a: S.Value, +b: S.Value, +c: S.Value, one: {a == b : S.Value}, two: {b == c : S.Value}) -> {a == c : S.Value}:
  Equal.trans(S.Value,a,b,c,one,two)

def looped(+turn: W.Code, +ls: W.Locals, +st: W.State, +m: Nat, +goal: S.Value, known: {W.relays(turn) == True{} : Bool},
           rest: {walks(W.list_rounds(turn,ls,st,drive(turn,W.Run{ls,W.EmptyStack{},st},m),m,140n),m) == goal : S.Value}) ->
  {last(walking(turn),W.Run{ls,W.EmptyStack{},st},m) == goal : S.Value}:
  +first = drive(turn,W.Run{ls,W.EmptyStack{},st},m)
  joined(last(walking(turn),W.Run{ls,W.EmptyStack{},st},m),walks(W.walk_loop(turn,ls,st,first,m,140n),m),goal,entered(turn,ls,st,m),
    joined(walks(W.walk_loop(turn,ls,st,first,m,140n),m),walks(W.list_rounds(turn,ls,st,first,m,140n),m),goal,picked(turn,ls,st,first,m,known),rest))

# Every table in the walk came from a call that returned a receiver.
def settles(+past: Bool, +same: Bool, +inside: Bool, +v: S.Value, +later: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, known: N.Whole(later)) ->
  N.Whole(S.choose(S.bit(past),L.receiver(rows,xs,ys),S.choose(S.bit(same),L.receiver(rows,xs,ys),S.choose(S.bit(inside),S.seq(v,later),S.Fault{})))):
  match past same inside v:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} False{} _: {==}
    case False{} False{} True{} S.Fault{}: {==}
    case False{} False{} True{} S.Good{x}: known

def settling(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +stop: Nat) -> N.Whole(P.copying(fuel,rows,xs,ys,a,at,stop)):
  match fuel:
    case 0n: {==}
    case 1n+ +n:
      +v = P.added(rows,xs,ys,a,at)
      +next = P.column(rows,at,3n)
      settles(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop),Cmp.is_lt(Nat.cmp(at,S.rows(rows))),v,P.copying(n,P.table(v,10n),P.table(v,11n),P.table(v,12n),a,next,stop),rows,xs,ys,
        settling(n,P.table(v,10n),P.table(v,11n),P.table(v,12n),a,next,stop))

def settled(+run: S.Value, +goal: S.Value, same: {run == goal : S.Value}, whole: N.Whole(goal)) -> {L.settled(run) == goal : S.Value}:
  %Equal.sym(S.Value,run,goal,same) : {L.settled(_) == goal : S.Value}
    whole

def copied(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +old: W.Slot, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +x: Nat, +y: Nat, +m: Nat) ->
  {last(walking(visit(A.whole(),back())),W.Run{start(W.Mutable{record,0n,old},a,b,x,y),W.EmptyStack{},state(rows,xs,ys,p,q,r)},m) ==
   P.copying(1n+S.rows(rows),rows,xs,ys,a,x,y) : S.Value}:
  +turn = visit(A.whole(),back())
  +ls = start(W.Mutable{record,0n,old},a,b,x,y)
  +st = state(rows,xs,ys,p,q,r)
  +first = drive(turn,W.Run{ls,W.EmptyStack{},st},m)
  +fuel : Nat = 1n+S.rows(rows)
  +goal = P.copying(fuel,rows,xs,ys,a,x,y)
  +run = W.relay(fuel,turn,3n,W.Long{x},scope(ls),L.fields(rows,xs,ys,p,q,r),m,140n)
  looped(turn,ls,st,m,goal,recognized(),
    joined(walks(W.list_rounds(turn,ls,st,first,m,140n),m),L.settled(run),goal,rounds(A.whole(),first,rows,xs,ys,record,old,p,q,r,a,b,x,y,m),
      settled(run,goal,walk(fuel,rows,xs,ys,record,old,p,q,r,a,b,x,x,y,m),settling(fuel,rows,xs,ys,a,x,y))))

def indexes(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +x: Nat, +m: Nat) -> {indexed(rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),a,x,m) == P.shared(rows,xs,ys,a,x) : S.Value}:
  +old = L.fields(rows,xs,ys,p,q,r)
  L.call(rows,xs,ys,a,L.key_index(a),B.low(32n,x),L.node_locals(record,old,a,x),L.symbol_locals(record,old,a,x),m,Z.compare(a,0n))

def second_arms(+other: Bool, +full: Bool, +walk: S.Value, +copy: S.Value, +call: S.Value, +index: S.Value, +same: S.Value,
                one: {walk == copy : S.Value}, two: {call == index : S.Value}) ->
  {S.choose(S.bit(other),S.choose(S.bit(full),walk,call),same) == S.choose(S.bit(other),S.choose(S.bit(full),copy,index),same) : S.Value}:
  %one : {S.choose(S.bit(other),S.choose(S.bit(full),walk,call),same) == S.choose(S.bit(other),S.choose(S.bit(full),_,index),same) : S.Value}
  %two : {S.choose(S.bit(other),S.choose(S.bit(full),walk,call),same) == S.choose(S.bit(other),S.choose(S.bit(full),walk,_),same) : S.Value}
    {==}

def limit_arm(+other: Bool, +call: S.Value, +index: S.Value, +same: S.Value, two: {call == index : S.Value}) ->
  {S.choose(S.bit(other),call,same) == S.choose(S.bit(other),index,same) : S.Value}:
  %two : {S.choose(S.bit(other),call,same) == S.choose(S.bit(other),_,same) : S.Value}
    {==}

# The rest of the function after the head of the destination's list.
def Second(+own: S.Value, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> Type:
  {last(second_head(Target.callee490(),walking(visit(A.whole(),back()))),W.query_result(own,one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m) ==
   P.opening(rows,xs,ys,a,x,own) : S.Value}

def second_arrives(+x: Nat, +y: Nat, +run: S.Value, +walk: S.Value, +copy: S.Value, +call: S.Value, +index: S.Value, +same: S.Value,
                   start: {run == S.choose(S.bit(Bool.not(Nat.is_eq(y,x))),S.choose(S.bit(Cmp.is_ge(Z.compare(y,0n))),walk,call),same) : S.Value},
                   one: {walk == copy : S.Value}, two: {call == index : S.Value}) -> {run == P.choice(x,S.word(y),copy,index,same) : S.Value}:
  joined(run,S.choose(S.bit(Bool.not(Nat.is_eq(y,x))),S.choose(S.bit(Cmp.is_ge(Z.compare(y,0n))),walk,call),same),P.choice(x,S.word(y),copy,index,same),start,
    second_arms(Bool.not(Nat.is_eq(y,x)),Cmp.is_ge(Z.compare(y,0n)),walk,copy,call,index,same,one,two))

# The result of a query is spelled as its own value.
def stops_at(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +x: Nat, +y: Nat, +z: Nat, +run: S.Value, same: {y == z : Nat},
             rest: {run == P.copying(1n+S.rows(rows),rows,xs,ys,a,x,y) : S.Value}) -> {run == P.copying(1n+S.rows(rows),rows,xs,ys,a,x,z) : S.Value}:
  %same : {run == P.copying(1n+S.rows(rows),rows,xs,ys,a,x,_) : S.Value}
    rest

def second_word(+y: Nat, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> Second(S.word(y),x,rows,xs,ys,record,p,q,r,a,b,m):
  second_arrives(x,y,last(second_head(Target.callee490(),walking(visit(A.whole(),back()))),W.query_result(S.word(y),one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m),
    last(walking(visit(A.whole(),back())),W.Run{start(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,x,y),W.EmptyStack{},state(rows,xs,ys,p,q,r)},m),
    P.copying(1n+S.rows(rows),rows,xs,ys,a,x,W.number_of(S.word(y))),indexed(rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),a,x,m),P.shared(rows,xs,ys,a,x),L.receiver(rows,xs,ys),
    seconds(visit(A.whole(),back()),x,y,rows,xs,ys,record,p,q,r,a,b,m),
    stops_at(rows,xs,ys,a,x,y,W.number_of(S.word(y)),last(walking(visit(A.whole(),back())),W.Run{start(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,x,y),W.EmptyStack{},state(rows,xs,ys,p,q,r)},m),{==},
      copied(rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,x,y,m)),indexes(rows,xs,ys,record,p,q,r,a,b,x,m))

def second_limit(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> Second(S.boundary(True{},0n),x,rows,xs,ys,record,p,q,r,a,b,m):
  +turn = visit(A.whole(),back())
  +call = indexed(rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),a,x,m)
  +same = L.receiver(rows,xs,ys)
  joined(last(second_head(Target.callee490(),walking(turn)),W.query_result(S.boundary(True{},0n),one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m),
    S.choose(S.bit(Bool.not(S.negative_equal(0n,x))),call,same),P.opening(rows,xs,ys,a,x,S.boundary(True{},0n)),
    none(turn,x,rows,xs,ys,record,p,q,r,a,b,m),limit_arm(Bool.not(S.negative_equal(0n,x)),call,P.shared(rows,xs,ys,a,x),same,indexes(rows,xs,ys,record,p,q,r,a,b,x,m)))

def second_fault(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> Second(S.Fault{},x,rows,xs,ys,record,p,q,r,a,b,m):
  {==}

def second_replaced(+one: S.Value, +two: S.Value, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat, same: {one == two : S.Value}, known: Second(two,x,rows,xs,ys,record,p,q,r,a,b,m)) -> Second(one,x,rows,xs,ys,record,p,q,r,a,b,m):
  %Equal.sym(S.Value,one,two,same) : Second(_,x,rows,xs,ys,record,p,q,r,a,b,m)
    known

def second_case(+past: Bool, +inside: Bool, +v: Nat, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> Second(A.loaded(past,inside,v),x,rows,xs,ys,record,p,q,r,a,b,m):
  match past inside:
    case True{} _: second_replaced(A.loaded(True{},inside,v),S.boundary(True{},0n),x,rows,xs,ys,record,p,q,r,a,b,m,{==},second_limit(x,rows,xs,ys,record,p,q,r,a,b,m))
    case False{} False{}: second_replaced(A.loaded(False{},False{},v),S.Fault{},x,rows,xs,ys,record,p,q,r,a,b,m,{==},second_fault(x,rows,xs,ys,record,p,q,r,a,b,m))
    case False{} True{}: second_replaced(A.loaded(False{},True{},v),S.word(B.extend(31n,32n,v)),x,rows,xs,ys,record,p,q,r,a,b,m,{==},second_word(B.extend(31n,32n,v),x,rows,xs,ys,record,p,q,r,a,b,m))

def second_table(+zs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> Second(L.source_head(zs,i),x,rows,xs,ys,record,p,q,r,a,b,m):
  +past = Cmp.is_ge(Z.compare(i,S.rows(zs)))
  +inside = Nat.is_lt(i,S.rows(zs))
  +v = S.cell(S.row_at(zs,i),0n)
  second_replaced(L.source_head(zs,i),A.loaded(past,inside,v),x,rows,xs,ys,record,p,q,r,a,b,m,{==},second_case(past,inside,v,x,rows,xs,ys,record,p,q,r,a,b,m))

def second_choice(+sign: Cmp, +i: Nat, +j: Nat, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> Second(L.first(xs,ys,i,j,sign),x,rows,xs,ys,record,p,q,r,a,b,m):
  match sign:
    case LT{}: second_replaced(L.first(xs,ys,i,j,LT{}),L.source_head(ys,j),x,rows,xs,ys,record,p,q,r,a,b,m,{==},second_table(ys,j,x,rows,xs,ys,record,p,q,r,a,b,m))
    case EQ{}: second_replaced(L.first(xs,ys,i,j,EQ{}),L.source_head(xs,i),x,rows,xs,ys,record,p,q,r,a,b,m,{==},second_table(xs,i,x,rows,xs,ys,record,p,q,r,a,b,m))
    case GT{}: second_replaced(L.first(xs,ys,i,j,GT{}),L.source_head(xs,i),x,rows,xs,ys,record,p,q,r,a,b,m,{==},second_table(xs,i,x,rows,xs,ys,record,p,q,r,a,b,m))

# The compiled lookup answers like its source.
def second(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +x: Nat, +m: Nat) ->
  {last(second_head(Target.callee490(),walking(visit(A.whole(),back()))),
     W.query_result(L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m) ==
   P.opening(rows,xs,ys,a,x,P.head(xs,ys,a)) : S.Value}:
  +j = L.key_index(a)
  +sign = Z.compare(a,0n)
  %Equal.sym(S.Value,L.machine_first(xs,ys,a,j,sign),L.first(xs,ys,a,j,sign),L.same_first(xs,ys,a,j,sign)) :
    {last(second_head(Target.callee490(),walking(visit(A.whole(),back()))),W.query_result(_,one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m) ==
     P.opening(rows,xs,ys,a,x,P.head(xs,ys,a)) : S.Value}
    second_choice(sign,a,j,x,rows,xs,ys,record,p,q,r,a,b,m)

# The whole function after the head of the source's list.
def First(+from: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> Type:
  {last(first_head(Target.callee489(),second_head(Target.callee490(),walking(visit(A.whole(),back())))),
     W.query_result(from,entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),state(rows,xs,ys,p,q,r)),m) == P.copied(rows,xs,ys,a,from,P.head(xs,ys,a)) : S.Value}

def first_trap(+tail: W.Code, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {last(first_head(Target.callee489(),tail),W.query_result(S.Fault{},entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),state(rows,xs,ys,p,q,r)),m) == S.Fault{} : S.Value}:
  {==}

def first_none(+tail: W.Code, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {last(first_head(Target.callee489(),tail),W.query_result(S.boundary(True{},0n),entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),state(rows,xs,ys,p,q,r)),m) ==
   L.receiver(rows,xs,ys) : S.Value}:
  {==}

def opens_at(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +x: Nat, +z: Nat, +own: S.Value, +run: S.Value, same: {x == z : Nat},
             rest: {run == P.opening(rows,xs,ys,a,x,own) : S.Value}) -> {run == P.opening(rows,xs,ys,a,z,own) : S.Value}:
  %same : {run == P.opening(rows,xs,ys,a,_,own) : S.Value}
    rest

def first_arrives(+x: Nat, +run: S.Value, +inner: S.Value, +open: S.Value, +same: S.Value,
                  start: {run == S.choose(S.bit(Cmp.is_ge(Z.compare(x,0n))),inner,same) : S.Value}, rest: {inner == open : S.Value}) -> {run == P.listed(S.word(x),open,same) : S.Value}:
  joined(run,S.choose(S.bit(Cmp.is_ge(Z.compare(x,0n))),inner,same),P.listed(S.word(x),open,same),start,
    %rest : {S.choose(S.bit(Cmp.is_ge(Z.compare(x,0n))),inner,same) == P.listed(S.word(x),_,same) : S.Value}
      {==})

def first_word(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> First(S.word(x),rows,xs,ys,record,p,q,r,a,b,m):
  first_arrives(x,last(first_head(Target.callee489(),second_head(Target.callee490(),walking(visit(A.whole(),back())))),W.query_result(S.word(x),entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),state(rows,xs,ys,p,q,r)),m),
    last(second_head(Target.callee490(),walking(visit(A.whole(),back()))),
      W.query_result(L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m),
    P.opening(rows,xs,ys,a,W.number_of(S.word(x)),P.head(xs,ys,a)),L.receiver(rows,xs,ys),
    firsts(second_head(Target.callee490(),walking(visit(A.whole(),back()))),x,rows,xs,ys,record,p,q,r,a,b,m),
    opens_at(rows,xs,ys,a,x,W.number_of(S.word(x)),P.head(xs,ys,a),
      last(second_head(Target.callee490(),walking(visit(A.whole(),back()))),
        W.query_result(L.machine_first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),one(entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),x),state(rows,xs,ys,p,q,r)),m),{==},
      second(rows,xs,ys,record,p,q,r,a,b,x,m)))

def first_limit(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> First(S.boundary(True{},0n),rows,xs,ys,record,p,q,r,a,b,m):
  first_none(second_head(Target.callee490(),walking(visit(A.whole(),back()))),rows,xs,ys,record,p,q,r,a,b,m)

def first_fault(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> First(S.Fault{},rows,xs,ys,record,p,q,r,a,b,m):
  first_trap(second_head(Target.callee490(),walking(visit(A.whole(),back()))),rows,xs,ys,record,p,q,r,a,b,m)

def first_replaced(+one: S.Value, +two: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat, same: {one == two : S.Value}, known: First(two,rows,xs,ys,record,p,q,r,a,b,m)) -> First(one,rows,xs,ys,record,p,q,r,a,b,m):
  %Equal.sym(S.Value,one,two,same) : First(_,rows,xs,ys,record,p,q,r,a,b,m)
    known

def first_case(+past: Bool, +inside: Bool, +v: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> First(A.loaded(past,inside,v),rows,xs,ys,record,p,q,r,a,b,m):
  match past inside:
    case True{} _: first_replaced(A.loaded(True{},inside,v),S.boundary(True{},0n),rows,xs,ys,record,p,q,r,a,b,m,{==},first_limit(rows,xs,ys,record,p,q,r,a,b,m))
    case False{} False{}: first_replaced(A.loaded(False{},False{},v),S.Fault{},rows,xs,ys,record,p,q,r,a,b,m,{==},first_fault(rows,xs,ys,record,p,q,r,a,b,m))
    case False{} True{}: first_replaced(A.loaded(False{},True{},v),S.word(B.extend(31n,32n,v)),rows,xs,ys,record,p,q,r,a,b,m,{==},first_word(B.extend(31n,32n,v),rows,xs,ys,record,p,q,r,a,b,m))

def first_table(+zs: List<&2,List<&2,Nat>>, +i: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> First(L.source_head(zs,i),rows,xs,ys,record,p,q,r,a,b,m):
  +past = Cmp.is_ge(Z.compare(i,S.rows(zs)))
  +inside = Nat.is_lt(i,S.rows(zs))
  +v = S.cell(S.row_at(zs,i),0n)
  first_replaced(L.source_head(zs,i),A.loaded(past,inside,v),rows,xs,ys,record,p,q,r,a,b,m,{==},first_case(past,inside,v,rows,xs,ys,record,p,q,r,a,b,m))

def first_choice(+sign: Cmp, +i: Nat, +j: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) -> First(L.first(xs,ys,i,j,sign),rows,xs,ys,record,p,q,r,a,b,m):
  match sign:
    case LT{}: first_replaced(L.first(xs,ys,i,j,LT{}),L.source_head(ys,j),rows,xs,ys,record,p,q,r,a,b,m,{==},first_table(ys,j,rows,xs,ys,record,p,q,r,a,b,m))
    case EQ{}: first_replaced(L.first(xs,ys,i,j,EQ{}),L.source_head(xs,i),rows,xs,ys,record,p,q,r,a,b,m,{==},first_table(xs,i,rows,xs,ys,record,p,q,r,a,b,m))
    case GT{}: first_replaced(L.first(xs,ys,i,j,GT{}),L.source_head(xs,i),rows,xs,ys,record,p,q,r,a,b,m,{==},first_table(xs,i,rows,xs,ys,record,p,q,r,a,b,m))

def first(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {last(first_head(Target.callee489(),second_head(Target.callee490(),walking(visit(A.whole(),back())))),
     W.query_result(L.machine_first(xs,ys,b,L.key_index(b),Z.compare(b,0n)),entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),state(rows,xs,ys,p,q,r)),m) ==
   P.copied(rows,xs,ys,a,P.head(xs,ys,b),P.head(xs,ys,a)) : S.Value}:
  +j = L.key_index(b)
  +sign = Z.compare(b,0n)
  %Equal.sym(S.Value,L.machine_first(xs,ys,b,j,sign),L.first(xs,ys,b,j,sign),L.same_first(xs,ys,b,j,sign)) :
    {last(first_head(Target.callee489(),second_head(Target.callee490(),walking(visit(A.whole(),back())))),
       W.query_result(_,entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),state(rows,xs,ys,p,q,r)),m) == P.copied(rows,xs,ys,a,P.head(xs,ys,b),P.head(xs,ys,a)) : S.Value}
    first_choice(sign,b,j,rows,xs,ys,record,p,q,r,a,b,m)

def spread(+code: W.Code, +ls: W.Locals, +m: Nat) -> {W.run_lists(code,ls,m,140n) == budgeted(code,ls,m,W.allowance(code)) : S.Value}:
  {==}

# The frame allowance is read off the whole body once.
def sized(+ls: W.Locals, +m: Nat, +goal: S.Value,
          rest: {budgeted(opening(Target.callee489(),first_head(Target.callee489(),second_head(Target.callee490(),walking(visit(A.whole(),back()))))),ls,m,48n) == goal : S.Value}) ->
  {W.run_lists(Target.code(),ls,m,140n) == goal : S.Value}:
  joined(W.run_lists(Target.code(),ls,m,140n),budgeted(Target.code(),ls,m,W.allowance(Target.code())),goal,spread(Target.code(),ls,m),
    %Equal.sym(Nat,W.allowance(Target.code()),48n,allowed()) : {budgeted(Target.code(),ls,m,_) == goal : S.Value}
    %Equal.sym(W.Code,Target.code(),opening(Target.callee489(),first_head(Target.callee489(),second_head(Target.callee490(),walking(visit(A.whole(),back()))))),parts()) :
      {budgeted(_,ls,m,48n) == goal : S.Value}
      rest)

def executed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat, +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {W.run_lists(Target.code(),entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),m,140n) == P.copied(rows,xs,ys,a,P.head(xs,ys,b),P.head(xs,ys,a)) : S.Value}:
  +owner : W.Slot = W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)}
  +tail = first_head(Target.callee489(),second_head(Target.callee490(),walking(visit(A.whole(),back()))))
  +goal = P.copied(rows,xs,ys,a,P.head(xs,ys,b),P.head(xs,ys,a))
  +j = L.key_index(b)
  +sign = Z.compare(b,0n)
  +loaded = W.query_result(L.machine_first(xs,ys,b,j,sign),entry(owner,a,b),state(rows,xs,ys,p,q,r))
  sized(entry(owner,a,b),m,goal,
    joined(budgeted(opening(Target.callee489(),tail),entry(owner,a,b),m,48n),rest(tail,loaded,m),goal,begun(tail,rows,xs,ys,record,p,q,r,a,b,m),
      joined(rest(tail,loaded,m),last(tail,loaded,m),goal,ended(W.leave(drive(tail,loaded,m)),m),
        first(rows,xs,ys,record,p,q,r,a,b,m))))

# Exchange the spelling of the inputs before anything runs.
def arranged(+locals: W.Locals, +given: W.Locals, +env: G.Env, +plain: G.Env, +m: Nat, +answer: S.Value,
             same: {locals == given : W.Locals}, equal: {env == plain : G.Env},
             run: {W.run_lists(Target.code(),given,m,140n) == answer : S.Value},
             meant: {G.eval(C.tree(),plain,S.Modulo{m}) == answer : S.Value}) ->
  {W.run_lists(Target.code(),locals,m,140n) == G.eval(C.tree(),env,S.Modulo{m}) : S.Value}:
  %Equal.sym(W.Locals,locals,given,same) : {W.run_lists(Target.code(),_,m,140n) == G.eval(C.tree(),env,S.Modulo{m}) : S.Value}
  %Equal.sym(G.Env,env,plain,equal) : {W.run_lists(Target.code(),given,m,140n) == G.eval(C.tree(),_,S.Modulo{m}) : S.Value}
    joined(W.run_lists(Target.code(),given,m,140n),answer,G.eval(C.tree(),plain,S.Modulo{m}),run,
      Equal.sym(S.Value,G.eval(C.tree(),plain,S.Modulo{m}),answer,meant))

def Target.execution(rows,xs,ys,to,from,record,p,q,r,m):
  +rows = rows
  +xs = xs
  +ys = ys
  +to = to
  +from = from
  +record = record
  +p = p
  +q = q
  +r = r
  +m = m
  +a = S.bits64(to)
  +b = S.bits64(from)
  arranged(Target.inputs(rows,xs,ys,to,from,record,p,q,r),entry(W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b),
    C.inputs(rows,xs,ys,to,from),T.plain(L.receiver(rows,xs,ys),S.word(a),S.word(b)),m,
    P.copied(rows,xs,ys,a,P.head(xs,ys,b),P.head(xs,ys,a)),{==},{==},
    executed(rows,xs,ys,record,p,q,r,a,b,m),E.source(rows,xs,ys,a,b,m))
