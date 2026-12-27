import Base
import ./ArrayArgsFrame.bend as H
import ./ArrayArgsPrefix.bend as P
import ./ArrayArgsText.bend as Text
import ./CodeJoin.bend as J
import ./DecimalSite.bend as D
import ./InlineDigits.bend as I
import ./InlineRun.bend as R
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Wasm.bend as W

def columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Word{},W.Column{72n,9n,W.Word{},W.Column{88n,11n,W.Word{},W.Unknown{}}}}}

def rows(data: Nat,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{data,180n,columns(),xs}

def program(r: Nat,h: Nat,d: Nat,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Record{r,0n,W.Cell{20n,W.Header{h,rows(d,xs)},W.Unknown{}}}

def at(first: Bool) -> Nat:
  Bool.pick(Nat,first,212n,244n)

def shift(first: Bool) -> W.Code:
  W.Step{W.Small32{at(first)},W.Step{W.Add32{},W.Step{W.Set{9n},
    W.Step{W.False32{},W.Step{W.Set{11n},W.End{}}}}}}

def setup(first: Bool) -> J.Prefix:
  J.prefix(W.Step{W.Get{8n},shift(first)})

def point(+first: Bool,+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat) ->
  {I.path(D.proceed(H.site(),shift(first),
    W.push(W.Frame{0n},W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st),m,10n)) ==
    T.run(H.ready(False{},ls,at(first),x),st) : W.Flow}:
  match first:
    case True{}: {==}
    case False{}: {==}

def prepare(+first: Bool,+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat,
            frame: {W.get(ls,8n) == W.Frame{0n} : W.Slot}) ->
  {I.path(D.proceed(H.site(),J.emit(setup(first),W.End{}),P.put(ls,st,x),m,10n)) ==
    T.run(H.ready(False{},ls,at(first),x),st) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,8n),W.Frame{0n},frame) :
    {I.path(D.proceed(H.site(),shift(first),W.push(_,W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st),m,10n)) ==
      T.run(H.ready(False{},ls,at(first),x),st) : W.Flow}
  point(first,x,ls,st,m)

# In both loads the value arrives in local 3. Only the first one still
# needs the saved pointer in local 9, which setup then reuses.
def loaded(+first: Bool,+read: J.Prefix,+code: W.Code,+x: Nat,+ls: W.Locals,
           +pre: List<&2,Nat>,+ys: List<&2,Nat>,+mem: W.Locals,+m: Nat,
           value: {I.path(D.proceed(H.site(),J.emit(read,W.End{}),H.start(ls,pre,ys,mem),m,10n)) ==
             P.put(ls,H.buffer(pre,ys,mem),x) : W.Flow},
           frame: {W.get(ls,8n) == W.Frame{0n} : W.Slot}) ->
  {H.run(J.emit(read,J.emit(setup(first),code)),ls,pre,ys,mem,m) ==
   H.run(code,H.ready(False{},ls,at(first),x),pre,ys,mem,m) : S.Value}:
  +st = H.buffer(pre,ys,mem)
  +out = P.put(ls,st,x)
  +tail = J.emit(setup(first),code)
  +ns = H.ready(False{},ls,at(first),x)
  Equal.trans(S.Value,H.run(J.emit(read,tail),ls,pre,ys,mem,m),R.after(H.site(),H.rest(),tail,out,m),
    H.run(code,ns,pre,ys,mem,m),
    R.forward(H.site(),H.rest(),read,tail,H.start(ls,pre,ys,mem),out,m,value),
    R.forward(H.site(),H.rest(),setup(first),code,out,T.run(ns,st),m,prepare(first,x,ls,st,m,frame)))

def field(+helper: W.Code) -> W.Code:
  +id : W.Immediate = W.Groups{125n,23n}
  +size : W.Instr = W.Small32{8n}
  W.Step{W.Small32{180n},W.Call{id,2n,helper,W.Step{W.Small32{16n},W.Step{W.Add32{},
    W.Step{size,W.Call{id,2n,helper,W.Step{size,W.Call{id,2n,helper,
      W.Step{W.Load64{},W.Step{W.Set{3n},W.End{}}}}}}}}}}}

def count(helper: W.Code) -> J.Prefix:
  J.prefix(W.Step{W.Get{9n},field(helper)})

def saved(value: W.Slot,ls: W.Locals,st: W.State,m: Nat) -> W.Flow:
  +tail : W.Code = W.Step{W.Set{3n},W.End{}}
  I.path(D.proceed(H.site(),tail,W.saved_load(value,ls,W.EmptyStack{},st),m,10n))

def Access(+helper: W.Code) -> Type:
  @+ls:W.Locals -> @+pre:List<&2,Nat> -> @+ys:List<&2,Nat> -> @+mem:W.Locals -> @+m:Nat ->
    {I.path(D.proceed(H.site(),field(helper),W.push(W.Frame{0n},ls,W.EmptyStack{},H.buffer(pre,ys,mem)),m,10n)) ==
      saved(W.saved_word(16n,mem),ls,H.buffer(pre,ys,mem),m) : W.Flow}

def read_count(+helper: W.Code,+x: Nat,+ls: W.Locals,+pre: List<&2,Nat>,+ys: List<&2,Nat>,+mem: W.Locals,+m: Nat,
               read: Access(helper),row: {W.get(ls,9n) == W.Frame{0n} : W.Slot},
               prior: {W.saved_word(16n,mem) == W.Long{x} : W.Slot}) ->
  {I.path(D.proceed(H.site(),J.emit(count(helper),W.End{}),H.start(ls,pre,ys,mem),m,10n)) ==
    P.put(ls,H.buffer(pre,ys,mem),x) : W.Flow}:
  +st = H.buffer(pre,ys,mem)
  %Equal.sym(W.Slot,W.get(ls,9n),W.Frame{0n},row) :
    {I.path(D.proceed(H.site(),field(helper),W.push(_,ls,W.EmptyStack{},st),m,10n)) == P.put(ls,st,x) : W.Flow}
  Equal.trans(W.Flow,I.path(D.proceed(H.site(),field(helper),W.push(W.Frame{0n},ls,W.EmptyStack{},st),m,10n)),
    saved(W.saved_word(16n,mem),ls,st,m),P.put(ls,st,x),read(ls,pre,ys,mem,m),
    %Equal.sym(W.Slot,W.saved_word(16n,mem),W.Long{x},prior) :
      {saved(_,ls,st,m) == P.put(ls,st,x) : W.Flow}
    {==})

def invoke(helper: W.Code) -> W.Code:
  W.Call{W.Groups{12n,22n},2n,helper,W.Step{W.Set{3n},W.End{}}}

def prefix(helper: W.Code) -> J.Prefix:
  J.prefix(W.Step{W.Get{0n},W.Step{W.Get{2n},invoke(helper)}})

def called(helper: W.Code,r: Nat,h: Nat,d: Nat,xs: List<&2,List<&2,Nat>>,i: Nat,
           ls: W.Locals,st: W.State,m: Nat) -> W.Flow:
  stack : W.Stack = W.Push{W.Long{i},W.Push{program(r,h,d,xs),W.EmptyStack{}}}
  I.path(D.proceed(H.site(),invoke(helper),W.Run{ls,stack,st},m,10n))

def result(+xs: List<&2,List<&2,Nat>>,+i: Nat,ls: W.Locals,st: W.State) -> W.Flow:
  +t = S.row_at(xs,i)
  P.prefix(Nat.cmp(i,S.rows(xs)),S.cell(t,9n),S.cell(t,2n),S.cell(t,11n),ls,st)

def Call(+helper: W.Code) -> Type:
  @+r:Nat -> @+h:Nat -> @+d:Nat -> @+xs:List<&2,List<&2,Nat>> -> @+i:Nat ->
    @+ls:W.Locals -> @+pre:List<&2,Nat> -> @+ys:List<&2,Nat> -> @+mem:W.Locals -> @+m:Nat ->
      {called(helper,r,h,d,xs,i,ls,H.buffer(pre,ys,mem),m) == result(xs,i,ls,H.buffer(pre,ys,mem)) : W.Flow}

def size(xs: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  +t = S.row_at(xs,i)
  Text.prefix(S.cell(t,9n),S.cell(t,2n),S.cell(t,11n))

def read_prefix(+helper: W.Code,+r: Nat,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,
                +pre: List<&2,Nat>,+ys: List<&2,Nat>,+mem: W.Locals,+m: Nat,
                read: Call(helper),rec: {W.get(ls,0n) == program(r,h,d,xs) : W.Slot},
                idx: {W.get(ls,2n) == W.Long{i} : W.Slot},valid: {Nat.cmp(i,S.rows(xs)) == LT{} : Cmp}) ->
  {I.path(D.proceed(H.site(),J.emit(prefix(helper),W.End{}),H.start(ls,pre,ys,mem),m,10n)) ==
    P.put(ls,H.buffer(pre,ys,mem),size(xs,i)) : W.Flow}:
  +st = H.buffer(pre,ys,mem)
  +input = program(r,h,d,xs)
  +t = S.row_at(xs,i)
  +out = P.put(ls,st,size(xs,i))
  %Equal.sym(W.Slot,W.get(ls,0n),input,rec) :
    {I.path(D.proceed(H.site(),W.Step{W.Get{2n},invoke(helper)},W.push(_,ls,W.EmptyStack{},st),m,10n)) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Long{i},idx) :
    {I.path(D.proceed(H.site(),invoke(helper),W.push(_,ls,W.Push{input,W.EmptyStack{}},st),m,10n)) == out : W.Flow}
  Equal.trans(W.Flow,called(helper,r,h,d,xs,i,ls,st,m),result(xs,i,ls,st),out,
    read(r,h,d,xs,i,ls,pre,ys,mem,m),
    P.passed(Nat.cmp(i,S.rows(xs)),S.cell(t,9n),S.cell(t,2n),S.cell(t,11n),ls,st,valid))
