import Base
import ./ArrayArgsFrame.bend as H
import ./ArrayArgsLoad.bend as Load
import ./ArrayArgsPrefix.bend as P
import ./ArrayArgsText.bend as Text
import ./CodeJoin.bend as J
import ./DecimalSite.bend as D
import ./InlineAppend.bend as A
import ./InlineRun.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def frame(base: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Frame{0n},W.SetAt{9n,W.Frame{280n},W.SetAt{8n,W.Frame{0n},base}}}

def snapshot(row: List<&2,Nat>) -> W.Locals:
  W.SetAt{0n,W.RowData{180n,W.project(Load.columns(),row)},W.BaseLocals{}}

# All four exits from the inlined cc_array_kind keep the original
# program and index, the destination, and the address of the row copy.
def common(base: W.Locals,ptr: Nat,pre: List<&2,Nat>,+i: Nat,+rec: W.Slot,h: W.Slot,
           rows: W.Slot,row: W.Slot) -> W.Locals:
  +source : W.Locals = W.SetAt{5n,rows,W.SetAt{11n,h,W.SetAt{10n,W.Frame{0n},frame(base)}}}
  +copy : W.Locals = W.SetAt{10n,A.out(ptr,pre,194n),W.SetAt{11n,row,source}}
  +saved : W.Locals = W.SetAt{12n,W.Flag{False{}},W.SetAt{5n,W.Long{i},W.SetAt{11n,rec,copy}}}
  W.SetAt{14n,W.Flag{False{}},W.SetAt{6n,W.Long{i},W.SetAt{13n,rec,saved}}}

def fallback(ls: W.Locals,h: W.Slot,rows: W.Slot) -> W.Locals:
  W.SetAt{4n,rows,W.SetAt{11n,h,ls}}

def unknown(ls: W.Locals,h: W.Slot,rows: W.Slot) -> W.Locals:
  fallback(W.SetAt{4n,W.Long{0n},ls},h,rows)

def high(ls: W.Locals,+h: W.Slot,rows: W.Slot) -> W.Locals:
  unknown(W.SetAt{15n,h,ls},h,rows)

def known(ls: W.Locals,+h: W.Slot,rows: W.Slot,k: Nat) -> W.Locals:
  W.SetAt{4n,W.Long{k},W.SetAt{7n,rows,W.SetAt{13n,h,W.SetAt{15n,h,ls}}}}

def begin(ls: W.Locals,pre: List<&2,Nat>,mem: W.Locals,x: Nat) -> W.Flow:
  H.start(H.ready(True{},ls,180n,x),pre,[],mem)

# The unconditional copy validates the unsigned index before cc_kind
# tests the signed index. Keep even the repeated checks in the trace.
def paths(+order: Cmp,negative: Bool,past: Bool,slice: Bool,a: W.Flow,b: W.Flow,c: W.Flow,d: W.Flow) -> W.Flow:
  P.access(order,Bool.pick(W.Flow,negative,P.access(order,a),
    Bool.pick(W.Flow,Bool.not(past),
      Bool.pick(W.Flow,Cmp.is_lt(order),Bool.pick(W.Flow,Bool.not(slice),P.access(order,b),c),W.Trap{}),
      P.access(order,d))))

def output(pre: List<&2,Nat>,x: Nat,count: Nat,size: Nat) -> S.Value:
  S.Good{S.Buffer{pre,Text.output(x,count,size)}}

def answer(order: Cmp,negative: Bool,past: Bool,slice: Bool,pre: List<&2,Nat>,
           stored: Nat,count: Nat,size: Nat) -> S.Value:
  replace = Bool.and(Bool.not(negative),Bool.and(Bool.not(past),slice))
  S.within(Cmp.is_lt(order),output(pre,Bool.pick(Nat,replace,5n,stored),count,size))

def Writes(+order: Cmp,+base: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+count: Nat,+size: Nat,+mem: W.Locals,
           +code: W.Code,+m: Nat) -> Type:
  @+ls:W.Locals -> @+x:Nat -> {order == LT{} : Cmp} -> H.Stable(True{},base,ptr,pre,ls) ->
    {H.run(code,H.ready(True{},ls,180n,x),pre,[],mem,m) == output(pre,x,count,size) : S.Value}

def failed(+code: W.Code,+m: Nat) ->
  {R.after(H.site(),H.rest(),code,W.Trap{},m) == S.Fault{} : S.Value}:
  %J.stop_in(code,m,10n,280n) :
    {D.settle(H.site(),H.rest(),_,m,10n) == S.Fault{} : S.Value}
  {==}

def dispatch(+order: Cmp,+negative: Bool,+past: Bool,+slice: Bool,+base: W.Locals,+ptr: Nat,
             +pre: List<&2,Nat>,+stored: Nat,+count: Nat,+size: Nat,+mem: W.Locals,+code: W.Code,+m: Nat,
             +a: W.Locals,+b: W.Locals,+c: W.Locals,+d: W.Locals,
             low: H.Stable(True{},base,ptr,pre,a),normal: H.Stable(True{},base,ptr,pre,b),
             special: H.Stable(True{},base,ptr,pre,c),above: H.Stable(True{},base,ptr,pre,d),
             write: Writes(order,base,ptr,pre,count,size,mem,code,m)) ->
  {R.after(H.site(),H.rest(),code,paths(order,negative,past,slice,
     begin(a,pre,mem,stored),begin(b,pre,mem,stored),begin(c,pre,mem,5n),begin(d,pre,mem,stored)),m) ==
   answer(order,negative,past,slice,pre,stored,count,size) : S.Value}:
  match order negative past slice:
    case LT{} True{} _ _: write(a,stored,{==},low)
    case LT{} False{} False{} False{}: write(b,stored,{==},normal)
    case LT{} False{} False{} True{}: write(c,5n,{==},special)
    case LT{} False{} True{} _: write(d,stored,{==},above)
    case EQ{} _ _ _: failed(code,m)
    case GT{} _ _ _: failed(code,m)

def machine(+xs: List<&2,List<&2,Nat>>,+pre: List<&2,Nat>,+i: Nat,+base: W.Locals,+ptr: Nat,
            r: Nat,+h: Nat,+d: Nat) -> W.Flow:
  +t = S.row_at(xs,i)
  +rows = Load.rows(d,xs)
  +head : W.Slot = W.Header{h,rows}
  +ptr0 = W.row_pointer(d,180n,Load.columns(),xs,i)
  +ls = common(base,ptr,pre,i,Load.program(r,h,d,xs),head,rows,ptr0)
  +k = S.cell(t,0n)
  +stored = S.cell(t,9n)
  +mem = snapshot(t)
  +typed = known(ls,head,rows,k)
  paths(Nat.cmp(i,S.rows(xs)),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(xs))),Nat.is_eq(k,6n),
    begin(unknown(ls,head,rows),pre,mem,stored),begin(fallback(typed,head,rows),pre,mem,stored),
    begin(typed,pre,mem,5n),begin(high(ls,head,rows),pre,mem,stored))

def apply(+xs: List<&2,List<&2,Nat>>,+pre: List<&2,Nat>,+i: Nat,+base: W.Locals,+ptr: Nat,+r: Nat,+h: Nat,+d: Nat,
          +code: W.Code,+m: Nat,
          write: Writes(Nat.cmp(i,S.rows(xs)),base,ptr,pre,S.cell(S.row_at(xs,i),2n),Load.size(xs,i),
            snapshot(S.row_at(xs,i)),code,m)) ->
  {R.after(H.site(),H.rest(),code,machine(xs,pre,i,base,ptr,r,h,d),m) == Text.text(xs,pre,i) : S.Value}:
  +t = S.row_at(xs,i)
  +rows = Load.rows(d,xs)
  +head : W.Slot = W.Header{h,rows}
  +ptr0 = W.row_pointer(d,180n,Load.columns(),xs,i)
  +ls = common(base,ptr,pre,i,Load.program(r,h,d,xs),head,rows,ptr0)
  +k = S.cell(t,0n)
  +typed = known(ls,head,rows,k)
  dispatch(Nat.cmp(i,S.rows(xs)),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(xs))),Nat.is_eq(k,6n),
    base,ptr,pre,S.cell(t,9n),S.cell(t,2n),Load.size(xs,i),snapshot(t),code,m,
    unknown(ls,head,rows),fallback(typed,head,rows),typed,high(ls,head,rows),
    ({==},{==},{==},{==},{==},{==}),({==},{==},{==},{==},{==},{==}),
    ({==},{==},{==},{==},{==},{==}),({==},{==},{==},{==},{==},{==}),write)
