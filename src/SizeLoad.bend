import Base
import ./LayoutSchedule.bend as Q
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizePublish.bend as V

def header(r: W.Slot) -> W.Slot:
  match r:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,h,_}}}: h
    case _: W.Unknown{}

def table(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,x}: x
    case _: W.Unknown{}

def addr(t: W.Slot,i: Nat) -> W.Slot:
  match t:
    case W.Rows{_,stride,columns,_}: W.Existing{i,W.RowData{stride,columns},0n}
    case _: W.Unknown{}

def frame(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = header(p)
  W.SetAt{3n,table(h),W.SetAt{8n,h,ls}}

def ready(+p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{0n},W.SetAt{8n,addr(table(header(p)),i),frame(p,ls)}}

def load(+c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,slot: W.Slot,m: Nat) -> W.Flow:
  W.exec(c,W.push(slot,ls,W.EmptyStack{},R.state(ys)),m)

def run(+c: W.Code,p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  load(A.after(12n,c),ls,ys,p,m)

def main(branch: W.Code) -> W.Code:
  A.swap(44n,C.main(),branch)

def pre(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+code: W.Code) ->
  {F.path(run(main(code),R.owner(a,xs),ls,ys,m)) ==
   F.path(load(A.after(29n,main(code)),frame(R.owner(a,xs),ls),ys,W.get(ls,1n),m)) : W.Flow}:
  {==}

def base(t: W.Slot) -> W.Slot:
  match t:
    case W.Rows{b,n,c,xs}: W.RowBase{b,n,c,xs}
    case _: W.Unknown{}

def next(code: W.Code,+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,slot: W.Slot,m: Nat) -> W.Flow:
  +stack : W.Stack = W.Push{base(table(header(p))),W.EmptyStack{}}
  W.exec(A.after(37n,main(code)),W.push(slot,frame(p,ls),stack,R.state(ys)),m)

def run_class(+code: W.Code,p: W.Slot,i: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  W.exec(V.tail(),W.leave(W.exec(code,R.start(ready(p,i,ls),ys),m)),m)

def mid(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+code: W.Code,+i: Nat) ->
  {F.path(load(A.after(29n,main(code)),frame(R.owner(a,xs),ls),ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(R.initial(a))),W.Trap{},F.path(next(code,R.owner(a,xs),ls,ys,W.get(ls,1n),m))) : W.Flow}:
  {==}

def post(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+code: W.Code,+i: Nat) ->
  {F.path(next(code,R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(R.initial(a))),F.path(run_class(code,R.owner(a,xs),i,ls,ys,m)),W.Trap{}) : W.Flow}:
  {==}

def active(+o: Cmp,+step: W.Flow,ok: {Cmp.is_lt(o) == True{} : Bool}) ->
  {Bool.pick(W.Flow,Cmp.is_ge(o),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(o),step,W.Trap{})) == step : W.Flow}:
  match o:
    case LT{}: {==}
    case EQ{}:
      Q.absurd({W.Trap{} == step : W.Flow},Q.impossible(ok))
    case GT{}:
      Q.absurd({W.Trap{} == step : W.Flow},Q.impossible(ok))

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,
             +code: W.Code,+i: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
             +key: {W.get(ls,1n) == W.Long{i} : W.Slot},inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(A.after(11n,main(code)),R.start(ls,ys),m)) ==
   F.path(run_class(code,R.owner(a,xs),i,ls,ys,m)) : W.Flow}:
  +p = R.owner(a,xs)
  +c = main(code)
  +end = F.path(run_class(code,p,i,ls,ys,m))
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +g = F.path(next(code,p,ls,ys,W.get(ls,1n),m))
  +f = F.path(load(A.after(29n,c),frame(p,ls),ys,W.Long{i},m))
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {F.path(run(c,_,ls,ys,m)) == end : W.Flow}
  %Equal.sym(W.Flow,F.path(run(c,p,ls,ys,m)),F.path(load(A.after(29n,c),frame(p,ls),ys,W.get(ls,1n),m)),
    pre(a,xs,ys,ls,m,code)) : {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {F.path(load(A.after(29n,c),frame(p,ls),ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Flow,f,Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},g),mid(a,xs,ys,ls,m,code,i)) :
    {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},F.path(next(code,p,ls,ys,_,m))) == end : W.Flow}
  %Equal.sym(W.Flow,F.path(next(code,p,ls,ys,W.Long{i},m)),Bool.pick(W.Flow,Cmp.is_lt(order),end,W.Trap{}),
    post(a,xs,ys,ls,m,code,i)) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},_) == end : W.Flow}
  active(order,end,inside)
