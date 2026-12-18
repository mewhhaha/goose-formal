import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Iteration.bend as I
import ./Backedge.bend as B
import ./LinkFrame.bend as F
import ./Target.bend as T
import ./Bits.bend as Bit

def ops() -> W.Code:
  B.body(T.code())

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, p: Nat, a: Nat, h: Nat, b: Nat, g: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,p,a,h,b,g),0n)

def header(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,head,_}}: head
    case _: W.Unknown{}

def rows(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,data},_}}: data
    case _: W.Unknown{}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Long{j},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Saved{},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def miss() -> W.Code:
  W.Step{W.True32{},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.leave(limit,I.run(n,ops(),ready(p,j,ls),m),miss(),3n,2n,m)

def field(zero: Bool, small: Bool, more: S.Value) -> S.Value:
  S.choose(S.bit(zero),S.bit(False{}),S.choose(S.bit(small),more,S.bit(False{})))

def one(+xs: List<&2,List<&2,Nat>>, +j: Nat, more: S.Value) -> S.Value:
  +row = S.row_at(xs,j)
  S.choose(S.bit(Cmp.is_lt(Z.compare(j,0n))),S.bit(True{}),Q.load(1n,Nat.cmp(j,S.rows(xs)),
    field(Nat.is_eq(Bit.single(19n,S.cell(row,1n)),0n),Cmp.is_le(Z.compare32(S.cell(row,13n),0n)),more)))

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,a,h,b,g),j,ls,m) == one(xs,j,S.Fault{}) : S.Value}:
  {==}

def address(data: W.Slot, i: Nat) -> W.Slot:
  match data:
    case W.Rows{base,stride,cols,xs}: W.row_pointer(base,stride,cols,xs,i)
    case _: W.Unknown{}

def back(+xs: List<&2,List<&2,Nat>>, +r: W.Slot, +j: Nat, ls: W.Locals) -> W.Locals:
  +base = rows(r)
  loc : W.Locals = W.SetAt{7n,base,W.SetAt{4n,header(r),ready(r,j,ls)}}
  W.SetAt{6n,W.Long{L.link(xs,j)},W.SetAt{4n,address(base,j),loc}}

def next(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,record(xs,ys,p,a,h,b,g),j,ls,m) ==
   one(xs,j,run(limit,n,record(xs,ys,p,a,h,b,g),L.link(xs,j),back(xs,record(xs,ys,p,a,h,b,g),j,ls),m)) : S.Value}:
  {==}

def types(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,head,_}}}: head
    case _: W.Unknown{}

def data(head: W.Slot) -> W.Slot:
  match head:
    case W.Header{_,base}: base
    case _: W.Unknown{}

def entry(+r: W.Slot, +i: Nat, +t: List<&2,Nat>) -> W.Locals:
  +base = data(types(r))
  +ls : W.Locals = W.SetAt{3n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,r,W.BaseLocals{}}}}
  read : W.Locals = W.SetAt{4n,address(base,i),W.SetAt{6n,base,W.SetAt{4n,types(r),ls}}}
  body : W.Locals = W.SetAt{6n,rows(r),W.SetAt{5n,header(r),read}}
  W.SetAt{6n,W.Long{S.cell(t,4n)},W.SetAt{7n,W.Long{S.cell(t,3n)},body}}

def array(plain: Bool, fixed: Bool, limited: Bool, empty: Bool, +other: S.Value) -> S.Value:
  +v = S.choose(S.bit(Bool.not(empty)),other,S.bit(True{}))
  S.choose(S.bit(Bool.not(plain)),other,S.choose(S.bit(fixed),v,S.choose(S.bit(Bool.not(limited)),other,v)))

def variant(skip: Bool, neg: Bool, unknown: Bool, order: Cmp, ok: Bool, more: S.Value) -> S.Value:
  S.choose(S.bit(skip),S.bit(False{}),S.choose(S.bit(neg),S.bit(False{}),S.choose(S.bit(unknown),S.bit(False{}),
    Q.load(1n,order,S.choose(S.bit(Bool.not(Bool.not(ok))),more,S.bit(False{}))))))

def lookup(+xs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>, v: S.Value) -> S.Value:
  +kind = S.cell(t,0n)
  +decl = S.cell(t,3n)
  +mode = S.cell(t,9n)
  array(Nat.is_eq(kind,5n),Nat.is_eq(mode,0n),Nat.is_eq(mode,2n),Nat.is_eq(S.cell(t,2n),0n),
    variant(Nat.is_ne(kind,8n),Cmp.is_lt(Z.compare(decl,0n)),Cmp.is_lt(Z.compare(S.cell(t,7n),0n)),
      Nat.cmp(decl,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,decl,2n)),8n),v))

def start(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),Q.load(1n,Nat.cmp(i,S.rows(ys)),lookup(xs,S.row_at(ys,i),v)),S.bit(False{}))

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) ==
    start(xs,ys,i,run(1n+S.rows(xs),S.rows(xs),record(xs,ys,p,a,h,b,g),S.cell(S.row_at(ys,i),4n),
      entry(record(xs,ys,p,a,h,b,g),i,S.row_at(ys,i)),m)) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +t = S.row_at(ys,i)
  +ls = ready(r,S.cell(t,4n),entry(r,i,t))
  +limit : Nat = 1n+S.rows(xs)
  %I.ended_with(I.run(S.rows(xs),ops(),ls,m),m,limit) :
    {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) ==
     start(xs,ys,i,F.leave(limit,_,miss(),3n,2n,m)) : S.Value}
  {==}

def field_ok(+neg: Bool, +order: Cmp, +zero: Bool, +small: Bool, +v: S.Value) ->
  {S.choose(S.bit(neg),S.bit(True{}),Q.load(1n,order,field(zero,small,v))) ==
   L.step(neg,Cmp.is_lt(order),Bool.and(Bool.not(zero),small),v) : S.Value}:
  match neg order zero small:
    case True{} _ _ _: {==}
    case False{} LT{} True{} _: {==}
    case False{} LT{} False{} False{}: {==}
    case False{} LT{} False{} True{}: {==}
    case False{} EQ{} _ _: {==}
    case False{} GT{} _ _: {==}

def step(+xs: List<&2,List<&2,Nat>>, +j: Nat, +n: Nat, +v: S.Value, ok: {v == L.scan(n,xs,L.link(xs,j)) : S.Value}) ->
  {one(xs,j,v) == L.scan(1n+n,xs,j) : S.Value}:
  +row = S.row_at(xs,j)
  +out = L.scan(n,xs,L.link(xs,j))
  %Equal.sym(S.Value,v,out,ok) : {one(xs,j,_) == L.scan(1n+n,xs,j) : S.Value}
  field_ok(Cmp.is_lt(Z.compare(j,0n)),Nat.cmp(j,S.rows(xs)),Nat.is_eq(Bit.single(19n,S.cell(row,1n)),0n),
    Cmp.is_le(Z.compare32(S.cell(row,13n),0n)),out)

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,a,h,b,g),j,ls,m) == L.scan(1n+n,xs,j) : S.Value}:
  match n:
    case 0n:
      %step(xs,j,0n,S.Fault{},{==}) : {run(limit,0n,record(xs,ys,p,a,h,b,g),j,ls,m) == _ : S.Value}
      stop(limit,xs,ys,j,p,a,h,b,g,m,ls)
    case 1n+ +k:
      +r = record(xs,ys,p,a,h,b,g)
      +base = back(xs,r,j,ls)
      +link = L.link(xs,j)
      +v = run(limit,k,r,link,base,m)
      %step(xs,j,1n+k,v,simulate(k,limit,xs,ys,link,p,a,h,b,g,m,base)) :
        {run(limit,1n+k,r,j,ls,m) == _ : S.Value}
      next(limit,k,xs,ys,j,p,a,h,b,g,m,ls)

def check_variant(+a: Bool, +b: Bool, +c: Bool, +order: Cmp, +ok: Bool, +v: S.Value) ->
  {variant(a,b,c,order,ok,v) == L.classify(False{},Bool.or(a,Bool.or(b,c)),Cmp.is_lt(order),ok,v) : S.Value}:
  match a b c order ok:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} LT{} True{}: {==}
    case False{} False{} False{} LT{} False{}: {==}
    case False{} False{} False{} EQ{} _: {==}
    case False{} False{} False{} GT{} _: {==}

def check_array(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +skip: Bool, +inside: Bool, +ok: Bool, +v: S.Value) ->
  {array(a,b,c,d,L.classify(False{},skip,inside,ok,v)) ==
   L.classify(Bool.and(a,Bool.and(Bool.or(b,c),d)),skip,inside,ok,v) : S.Value}:
  match a b c d:
    case False{} _ _ _: {==}
    case True{} True{} _ False{}: {==}
    case True{} True{} _ True{}: {==}
    case True{} False{} False{} _: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} True{} True{}: {==}

def classify(+xs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>, +v: S.Value) ->
  {lookup(xs,t,v) == L.lookup(xs,t,v) : S.Value}:
  +kind = S.cell(t,0n)
  +decl = S.cell(t,3n)
  +mode = S.cell(t,9n)
  +order = Nat.cmp(decl,S.rows(xs))
  +tag = Nat.is_eq(D.wide(D.value(xs,decl,2n)),8n)
  +a = Nat.is_eq(kind,5n)
  +b = Nat.is_eq(mode,0n)
  +c = Nat.is_eq(mode,2n)
  +d = Nat.is_eq(S.cell(t,2n),0n)
  %Equal.sym(S.Value,variant(Nat.is_ne(kind,8n),Cmp.is_lt(Z.compare(decl,0n)),Cmp.is_lt(Z.compare(S.cell(t,7n),0n)),order,tag,v),
    L.classify(False{},L.skip(t),Cmp.is_lt(order),tag,v),
    check_variant(Nat.is_ne(kind,8n),Cmp.is_lt(Z.compare(decl,0n)),Cmp.is_lt(Z.compare(S.cell(t,7n),0n)),order,tag,v)) :
    {array(a,b,c,d,_) == L.lookup(xs,t,v) : S.Value}
  check_array(a,b,c,d,L.skip(t),Cmp.is_lt(order),tag,v)

def check_start(+sign: Cmp, +order: Cmp, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,v),S.bit(False{})) ==
   L.start(Cmp.is_lt(sign),Cmp.is_lt(order),out) : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: F.terminal(order,v,out,ok)
    case GT{}: F.terminal(order,v,out,ok)

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == L.result(xs,ys,i) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +t = S.row_at(ys,i)
  +j = S.cell(t,4n)
  +ls = entry(r,i,t)
  +n : Nat = 1n+S.rows(xs)
  +v = run(n,S.rows(xs),r,j,ls,m)
  +loop = L.scan(n,xs,j)
  +exec = W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs)
  %check_start(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),lookup(xs,t,loop),L.lookup(xs,t,loop),classify(xs,t,loop)) :
    {exec == _ : S.Value}
  %simulate(S.rows(xs),n,xs,ys,j,p,a,h,b,g,m,ls) : {exec == start(xs,ys,i,_) : S.Value}
  load(xs,ys,i,p,a,h,b,g,m)
