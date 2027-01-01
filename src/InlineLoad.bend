import Base
import ./CodeJoin.bend as J
import ./DecimalSite.bend as D
import ./InlineDigits.bend as I
import ./InlineStart.bend as F
import ./InlineTail.bend as T
import ./InlineText.bend as H
import ./Wasm.bend as W

# A nonzero scratch offset is added to the saved frame pointer. The
# arithmetic is checked separately for each concrete offset in the body.
def setters(+h: H.Layout) -> J.Prefix:
  J.prefix(W.Step{W.Set{H.end_slot(h)},W.Step{W.False32{},W.Step{W.Set{H.sign(h)},W.End{}}}})

def shift(h: H.Layout,a: Nat) -> J.Prefix:
  match a:
    case 0n: setters(h)
    case 1n+d: J.MorePrefix{J.PlainOp{W.Small32{1n+d}},J.MorePrefix{J.PlainOp{W.Add32{}},setters(h)}}

def Offset(+h: H.Layout,+a: Nat) -> Type:
  @+ls:W.Locals -> @+st:W.State -> @+m:Nat ->
    {I.path(D.proceed(H.site(h),J.emit(shift(h,a),W.End{}),W.push(W.Frame{0n},ls,W.EmptyStack{},st),m,10n)) ==
      T.run(W.SetAt{H.sign(h),W.Flag{False{}},W.SetAt{H.end_slot(h),W.Frame{a},ls}},st) : W.Flow}

def assign(+h: H.Layout,a: Nat) -> J.Prefix:
  J.MorePrefix{J.PlainOp{W.Set{H.digit(h)}},J.MorePrefix{J.PlainOp{W.Get{H.frame(h)}},shift(h,a)}}

def after_frame(+h: H.Layout,x: Nat,ls: W.Locals,st: W.State) -> W.Flow:
  +ns : W.Locals = W.SetAt{H.digit(h),I.slot(H.wide(h),x),ls}
  W.push(W.get(ns,H.frame(h)),ns,W.EmptyStack{},st)

def prepared(+h: H.Layout,+a: Nat,+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat) ->
  {I.path(D.proceed(H.site(h),J.emit(shift(h,a),W.End{}),after_frame(h,x,ls,st),m,10n)) ==
   I.path(D.proceed(H.site(h),J.emit(assign(h,a),W.End{}),W.Run{ls,W.Push{I.slot(H.wide(h),x),W.EmptyStack{}},st},m,10n)) : W.Flow}:
  match h:
    case H.Thread{}: {==}
    case H.Stage{}: {==}
    case H.Declarations{}: {==}

def loaded(+h: H.Layout,+a: Nat,+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat,
           pos: Offset(h,a),frame: {W.get(ls,H.frame(h)) == W.Frame{0n} : W.Slot},
           sep: F.different(H.frame(h),H.digit(h))) ->
  {I.path(D.proceed(H.site(h),J.emit(assign(h,a),W.End{}),W.Run{ls,W.Push{I.slot(H.wide(h),x),W.EmptyStack{}},st},m,10n)) ==
    T.run(H.ready(h,ls,a,x),st) : W.Flow}:
  +tail = J.emit(shift(h,a),W.End{})
  +ns : W.Locals = W.SetAt{H.digit(h),I.slot(H.wide(h),x),ls}
  +end = T.run(H.ready(h,ls,a,x),st)
  +value = I.slot(H.wide(h),x)
  %prepared(h,a,x,ls,st,m) : {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ns,H.frame(h)),W.Frame{0n},
    Equal.trans(W.Slot,W.get(ns,H.frame(h)),W.get(ls,H.frame(h)),W.Frame{0n},
      I.skip(H.digit(h),H.frame(h),ls,value,sep),frame)) :
    {I.path(D.proceed(H.site(h),tail,W.push(_,ns,W.EmptyStack{},st),m,10n)) == end : W.Flow}
  pos(ns,st,m)

def parameter(h: H.Layout,k: Nat,a: Nat) -> J.Prefix:
  J.MorePrefix{J.PlainOp{W.Get{k}},assign(h,a)}

def pushed(+wide: Bool,+x: Nat,+ls: W.Locals,+st: W.State) ->
  {W.Run{ls,W.Push{I.slot(wide,x),W.EmptyStack{}},st} ==
    W.push(I.slot(wide,x),ls,W.EmptyStack{},st) : W.Flow}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def parameter_at(+h: H.Layout,+k: Nat,+a: Nat,+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat,
                 pos: Offset(h,a),num: {W.get(ls,k) == I.slot(H.wide(h),x) : W.Slot},
                 frame: {W.get(ls,H.frame(h)) == W.Frame{0n} : W.Slot},
                 sep: F.different(H.frame(h),H.digit(h))) ->
  {I.path(D.proceed(H.site(h),J.emit(parameter(h,k,a),W.End{}),T.run(ls,st),m,10n)) ==
    T.run(H.ready(h,ls,a,x),st) : W.Flow}:
  +tail = J.emit(assign(h,a),W.End{})
  %Equal.sym(W.Slot,W.get(ls,k),I.slot(H.wide(h),x),num) :
    {I.path(D.proceed(H.site(h),tail,W.push(_,ls,W.EmptyStack{},st),m,10n)) ==
     T.run(H.ready(h,ls,a,x),st) : W.Flow}
  %pushed(H.wide(h),x,ls,st) :
    {I.path(D.proceed(H.site(h),tail,_,m,10n)) == T.run(H.ready(h,ls,a,x),st) : W.Flow}
  loaded(h,a,x,ls,st,m,pos,frame,sep)

# The stage writer reads the i64 at offset 204 of its borrowed record.
# The same forwarding body is called once for the receiver and twice
# for its field. The checked body proof supplies all three executions.
def off(+helper: W.Code,tail: J.Prefix) -> J.Prefix:
  +f : J.Item = J.DirectCall{W.Groups{125n,23n},2n,helper}
  +size : J.Item = J.PlainOp{W.Small32{8n}}
  J.MorePrefix{J.PlainOp{W.Small32{228n}},J.MorePrefix{f,J.MorePrefix{J.PlainOp{W.Small32{204n}},
    J.MorePrefix{J.PlainOp{W.Add32{}},J.MorePrefix{size,J.MorePrefix{f,J.MorePrefix{size,
    J.MorePrefix{f,J.MorePrefix{J.PlainOp{W.Load64{}},tail}}}}}}}}}

def marks(helper: W.Code,a: Nat) -> J.Prefix:
  J.MorePrefix{J.PlainOp{W.Get{0n}},off(helper,assign(H.Stage{},a))}

def record(ptr: Nat,x: Nat) -> W.Slot:
  W.Record{ptr,0n,W.Cell{204n,W.Long{x},W.Unknown{}}}

def Access(+helper: W.Code) -> Type:
  @+ls: W.Locals -> @+st: W.State -> @+ptr: Nat -> @+x: Nat -> @+m: Nat -> @+tail: J.Prefix ->
    {I.path(D.proceed(H.site(H.Stage{}),J.emit(off(helper,tail),W.End{}),W.push(record(ptr,x),ls,W.EmptyStack{},st),m,10n)) ==
     I.path(D.proceed(H.site(H.Stage{}),J.emit(tail,W.End{}),W.push(W.Long{x},ls,W.EmptyStack{},st),m,10n)) : W.Flow}

def marks_at(+helper: W.Code,+ptr: Nat,+a: Nat,+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat,
             read: Access(helper),pos: Offset(H.Stage{},a),arg: {W.get(ls,0n) == record(ptr,x) : W.Slot},
             frame: {W.get(ls,2n) == W.Frame{0n} : W.Slot}) ->
  {I.path(D.proceed(H.site(H.Stage{}),J.emit(marks(helper,a),W.End{}),T.run(ls,st),m,10n)) ==
   T.run(H.ready(H.Stage{},ls,a,x),st) : W.Flow}:
  +tail = assign(H.Stage{},a)
  +code = J.emit(off(helper,tail),W.End{})
  +p = H.site(H.Stage{})
  +end = T.run(H.ready(H.Stage{},ls,a,x),st)
  %Equal.sym(W.Slot,W.get(ls,0n),record(ptr,x),arg) :
    {I.path(D.proceed(p,code,W.push(_,ls,W.EmptyStack{},st),m,10n)) == end : W.Flow}
  Equal.trans(W.Flow,I.path(D.proceed(p,code,W.push(record(ptr,x),ls,W.EmptyStack{},st),m,10n)),
    I.path(D.proceed(p,J.emit(tail,W.End{}),W.push(W.Long{x},ls,W.EmptyStack{},st),m,10n)),end,
    read(ls,st,ptr,x,m,tail),loaded(H.Stage{},a,x,ls,st,m,pos,frame,{==}))
