import Base
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./Iteration.bend as I
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

# These projections only suggest how the code splits around its loop.
# `enter` checks the split against the whole encoded body.
def block(n: Nat, code: W.Code) -> W.Code:
  match n code:
    case k W.Step{_,rest}: block(k,rest)
    case k W.Call{_,_,_,rest}: block(k,rest)
    case k W.If32{_,_,rest}: block(k,rest)
    case k W.If64{_,_,rest}: block(k,rest)
    case k W.IfVoid{_,rest}: block(k,rest)
    case 0n W.Block{inner,rest}: W.Block{inner,rest}
    case 1n+k W.Block{inner,rest}: block(k,rest)
    case _ _: W.End{}

def inside(code: W.Code) -> W.Code:
  match code:
    case W.Block{inner,_}: inner
    case W.Loop{inner,_}: inner
    case _: W.End{}

def behind(code: W.Code) -> W.Code:
  match code:
    case W.Block{_,rest}: rest
    case _: W.End{}

# The third block of the body holds the walk in its own first block.
def index() -> W.Code:
  block(2n,inside(block(0n,Target.code())))

def ops() -> W.Code:
  inside(inside(block(0n,inside(index()))))

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  one = W.limited(behind(block(0n,inside(index()))),W.leave(f),m,limit)
  two = W.limited(behind(index()),W.leave(one),m,limit)
  W.observe(W.limited(behind(block(0n,Target.code())),W.leave(two),m,limit))

type Tables is Data:
  Tables{xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>, a: Nat,
    p: Nat, d: Nat, h: Nat, e: Nat, g: Nat, u: Nat, w: Nat}

def inputs(t: Tables) -> W.Locals:
  match t:
    case Tables{xs,ys,zs,a,p,d,h,e,g,u,w}: Target.inputs(xs,ys,zs,a,p,d,h,e,g,u,w)

def record(t: Tables) -> W.Slot:
  match t:
    case Tables{xs,ys,zs,a,p,d,h,e,g,u,w}: W.get(Target.inputs(xs,ys,zs,0n,p,d,h,e,g,u,w),0n)

def field(n: Nat, fields: W.Slot) -> W.Slot:
  match n fields:
    case 0n W.Cell{_,v,_}: v
    case 1n+k W.Cell{_,_,rest}: field(k,rest)
    case _ _: W.Unknown{}

def header(n: Nat, record: W.Slot) -> W.Slot:
  match record:
    case W.Record{_,_,fields}: field(n,fields)
    case _: W.Unknown{}

def rows(header: W.Slot) -> W.Slot:
  match header:
    case W.Header{_,v}: v
    case _: W.Unknown{}

def row(rows: W.Slot, a: Nat) -> W.Slot:
  match rows:
    case W.Rows{base,stride,columns,xs}: W.row_pointer(base,stride,columns,xs,a)
    case _: W.Unknown{}

# The checked row stays in local 6 for the tests behind the walk.
def pointer(+t: Tables) -> W.Slot:
  match t:
    case Tables{xs,ys,zs,a,p,d,h,e,g,u,w}: row(rows(header(0n,record(Tables{xs,ys,zs,a,p,d,h,e,g,u,w}))),a)

# Locals 0, 3, 5 and 6 carry the program, cursor, saved stack pointer and row.
def ready(+t: Tables, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,pointer(t),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,record(t),ls}}}}}}}}}

def cached(+v: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,rows(v),W.SetAt{7n,v,ls}}

def next(ys: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),1n)

def registers(+t: Tables, +ys: List<&2,List<&2,Nat>>, +i: Nat, ls: W.Locals) -> W.Locals:
  +v = header(1n,record(t))
  W.SetAt{3n,W.Long{next(ys,i)},cached(v,cached(v,ready(t,i,ls)))}

def run(+limit: Nat, n: Nat, t: Tables, +m: Nat, i: Nat, ls: W.Locals) -> S.Value:
  finish(I.run(n,ops(),ready(t,i,ls),m),limit,m)

# The same value before the end of the loop's own block is dropped.
def enclosed(+limit: Nat, n: Nat, t: Tables, +m: Nat, i: Nat, ls: W.Locals) -> S.Value:
  finish(W.limited(W.End{},I.run(n,ops(),ready(t,i,ls),m),m,limit),limit,m)

def ended(+limit: Nat, +n: Nat, +t: Tables, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {enclosed(limit,n,t,m,i,ls) == run(limit,n,t,m,i,ls) : S.Value}:
  %I.ended_with(I.run(n,ops(),ready(t,i,ls),m),m,limit) : {enclosed(limit,n,t,m,i,ls) == finish(_,limit,m) : S.Value}
  {==}

# A visit of the pointer test at the end of the body.
def through(sign: Cmp, +order: Cmp, ref: Bool, +el: S.Value, +own: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,S.choose(S.bit(Bool.not(ref)),own,Q.load(1n,order,el))),own)

def later(unary: Bool, star: Bool, +order: Cmp, p: S.Value, +own: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(unary)),own,S.choose(S.bit(Bool.not(star)),own,Q.load(1n,order,p)))

def rest(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> S.Value:
  +own = S.word(L.type_of(row))
  +t = S.cell(S.row_at(xs,L.left(row)),10n)
  +i = S.link(True{},t)
  later(Nat.is_eq(L.kind(row),18n),Nat.is_eq(S.cell(row,0n),23n),Nat.cmp(L.left(row),S.rows(xs)),
    through(Z.compare32(t,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n),L.element(ys,i),own),own)

def indexed(index: Bool, +order: Cmp, w: S.Value, +o: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(index)),o,Q.load(1n,order,w))

def member(b: Bool, sign: Cmp, +order: Cmp, f: S.Value, +x: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(b)),x,S.choose(S.bit(Cmp.is_lt(sign)),x,Q.load(1n,order,f)))

# A symbol past the table leaves its header in local 7, so its walk
# starts with other locals.
def name(b: Bool, sign: Cmp, below: Bool, +order: Cmp, el: S.Value, +x: S.Value, +y: S.Value) -> S.Value:
  S.choose(S.bit(b),S.choose(S.bit(Cmp.is_ge(sign)),S.choose(S.bit(Bool.not(below)),y,Q.load(1n,order,el)),x),x)

def middle(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, w: S.Value) -> S.Value:
  +sym = L.symbol(row)
  +k = L.kind(row)
  member(Nat.is_eq(k,21n),Z.compare32(S.cell(row,11n),0n),Nat.cmp(sym,S.rows(xs)),S.word(L.type_of(S.row_at(xs,sym))),
    indexed(Nat.is_eq(k,22n),Nat.cmp(L.left(row),S.rows(xs)),w,rest(xs,ys,row)))

def outer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat, u: S.Value, v: S.Value) -> S.Value:
  +row = S.row_at(xs,a)
  +sym = L.symbol(row)
  Q.load(1n,Nat.cmp(a,S.rows(xs)),name(Nat.is_eq(L.kind(row),17n),Z.compare32(S.cell(row,11n),0n),
    Cmp.is_lt(Z.compare(sym,S.rows(zs))),Nat.cmp(sym,S.rows(zs)),L.element(zs,sym),middle(xs,ys,row,u),middle(xs,ys,row,v)))

def first(+xs: List<&2,List<&2,Nat>>, a: Nat) -> Nat:
  L.type_of(S.row_at(xs,L.left(S.row_at(xs,a))))

# The locals at the loop. The table of nodes was read into 7 and 3, the
# operand into 4, then the cursor replaced the table.
def loaded(+t: Tables, +xs: List<&2,List<&2,Nat>>, +a: Nat, ls: W.Locals) -> W.Locals:
  +v = header(0n,record(t))
  W.SetAt{3n,W.Long{first(xs,a)},W.SetAt{4n,W.Long{L.left(S.row_at(xs,a))},W.SetAt{3n,rows(v),W.SetAt{7n,v,ls}}}}

def checked(+t: Tables) -> W.Locals:
  +v = header(0n,record(t))
  W.SetAt{6n,pointer(t),W.SetAt{3n,rows(v),W.SetAt{6n,v,W.SetAt{5n,W.Saved{},inputs(t)}}}}

def early(+t: Tables, +xs: List<&2,List<&2,Nat>>, +a: Nat) -> W.Locals:
  loaded(t,xs,a,checked(t))

def past(+t: Tables, +xs: List<&2,List<&2,Nat>>, +a: Nat) -> W.Locals:
  loaded(t,xs,a,W.SetAt{7n,header(2n,record(t)),checked(t)})

def enter(+k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat,
          +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +u: Nat, +w: Nat, +m: Nat) ->
  {W.run_with(Target.code(),inputs(Tables{xs,ys,zs,a,p,d,h,e,g,u,w}),m,1n+k) ==
   outer(xs,ys,zs,a,
     enclosed(1n+k,k,Tables{xs,ys,zs,a,p,d,h,e,g,u,w},m,first(xs,a),early(Tables{xs,ys,zs,a,p,d,h,e,g,u,w},xs,a)),
     enclosed(1n+k,k,Tables{xs,ys,zs,a,p,d,h,e,g,u,w},m,first(xs,a),past(Tables{xs,ys,zs,a,p,d,h,e,g,u,w},xs,a))) : S.Value}:
  {==}

def after(sign: Cmp, +order: Cmp, array: Bool, slice: Bool, +el: S.Value, +o: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,S.choose(S.bit(array),Q.load(1n,order,el),
    Q.load(1n,order,S.choose(S.bit(Bool.not(slice)),o,Q.load(1n,order,el))))),o)

def last(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +i: Nat) -> S.Value:
  +k = S.cell(S.row_at(ys,i),0n)
  after(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(k,5n),Nat.is_eq(k,6n),L.element(ys,i),rest(xs,ys,row))

def visit(sign: Cmp, +order: Cmp, reference: Bool, +out: S.Value, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,S.choose(S.bit(Bool.not(reference)),out,Q.load(1n,order,again))),out)

def one(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +i: Nat, again: S.Value) -> S.Value:
  visit(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n),last(xs,ys,row,i),again)

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat,
         +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +u: Nat, +w: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,0n,Tables{xs,ys,zs,a,p,d,h,e,g,u,w},m,i,ls) == one(xs,ys,S.row_at(xs,a),i,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat,
         +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +u: Nat, +w: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,Tables{xs,ys,zs,a,p,d,h,e,g,u,w},m,i,ls) ==
   one(xs,ys,S.row_at(xs,a),i,run(limit,n,Tables{xs,ys,zs,a,p,d,h,e,g,u,w},m,next(ys,i),
     registers(Tables{xs,ys,zs,a,p,d,h,e,g,u,w},ys,i,ls))) : S.Value}:
  {==}

def pointed(sign: Cmp, order: Cmp, b: Bool, +el: S.Value, +own: S.Value) ->
  {through(sign,order,b,el,own) ==
   Bool.pick(S.Value,Cmp.is_ge(sign),S.within(Cmp.is_lt(order),Bool.pick(S.Value,b,el,own)),own) : S.Value}:
  match sign order b:
    case LT{} _ _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def followed(a: Bool, b: Bool, order: Cmp, +x: S.Value, +y: S.Value, +own: S.Value, eq: {x == y : S.Value}) ->
  {later(a,b,order,x,own) == Bool.pick(S.Value,Bool.and(a,b),S.within(Cmp.is_lt(order),y),own) : S.Value}:
  match a b order:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} LT{}: eq
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def settled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) ->
  {rest(xs,ys,row) == L.otherwise(xs,ys,row) : S.Value}:
  +own = S.word(L.type_of(row))
  +t = S.cell(S.row_at(xs,L.left(row)),10n)
  +i = S.link(True{},t)
  +sign = Z.compare32(t,0n)
  +order = Nat.cmp(i,S.rows(ys))
  +ref = Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n)
  followed(Nat.is_eq(L.kind(row),18n),Nat.is_eq(S.cell(row,0n),23n),Nat.cmp(L.left(row),S.rows(xs)),
    through(sign,order,ref,L.element(ys,i),own),L.pointee(ys,t,own),own,pointed(sign,order,ref,L.element(ys,i),own))

def resolved(order: Cmp, a: Bool, b: Bool, +el: S.Value, +o: S.Value, +w: S.Value, eq: {o == w : S.Value}) ->
  {Q.load(1n,order,S.choose(S.bit(a),Q.load(1n,order,el),Q.load(1n,order,S.choose(S.bit(Bool.not(b)),o,Q.load(1n,order,el))))) ==
   S.within(Cmp.is_lt(order),Bool.pick(S.Value,Bool.or(a,b),el,w)) : S.Value}:
  match order a b:
    case LT{} True{} _: {==}
    case LT{} False{} True{}: {==}
    case LT{} False{} False{}: eq
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

def exit(sign: Cmp, +order: Cmp, +a: Bool, +b: Bool, +el: S.Value, +o: S.Value, +w: S.Value, eq: {o == w : S.Value}) ->
  {after(sign,order,a,b,el,o) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),w,S.within(Cmp.is_lt(order),Bool.pick(S.Value,Bool.or(a,b),el,w))) : S.Value}:
  match sign:
    case LT{}: eq
    case EQ{}: resolved(order,a,b,el,o,w,eq)
    case GT{}: resolved(order,a,b,el,o,w,eq)

def exits(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +i: Nat) ->
  {last(xs,ys,row,i) == L.answer(ys,i,L.otherwise(xs,ys,row)) : S.Value}:
  +k = S.cell(S.row_at(ys,i),0n)
  exit(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(k,5n),Nat.is_eq(k,6n),L.element(ys,i),rest(xs,ys,row),
    L.otherwise(xs,ys,row),settled(xs,ys,row))

def branch(order: Cmp, b: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat, +o: S.Value, +out: S.Value, +again: S.Value, +v: S.Value,
           stop: {out == L.answer(ys,i,o) : S.Value}, go: {again == L.finish(ys,v,o) : S.Value}) ->
  {Q.load(1n,order,S.choose(S.bit(Bool.not(b)),out,Q.load(1n,order,again))) ==
   L.finish(ys,S.within(Cmp.is_lt(order),Bool.pick(S.Value,b,v,S.word(i))),o) : S.Value}:
  match order b:
    case LT{} True{}: go
    case LT{} False{}: stop
    case EQ{} _: {==}
    case GT{} _: {==}

def decide(sign: Cmp, +order: Cmp, +b: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat, +o: S.Value, +out: S.Value, +again: S.Value, +v: S.Value,
           stop: {out == L.answer(ys,i,o) : S.Value}, go: {again == L.finish(ys,v,o) : S.Value}) ->
  {visit(sign,order,b,out,again) ==
   L.finish(ys,C.select(Cmp.is_lt(sign),Cmp.is_lt(order),b,i,v),o) : S.Value}:
  match sign:
    case LT{}: stop
    case EQ{}: branch(order,b,ys,i,o,out,again,v,stop,go)
    case GT{}: branch(order,b,ys,i,o,out,again,v,stop,go)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +i: Nat, +v: S.Value,
            ih: {v == L.finish(ys,L.follow(n,ys,next(ys,i)),L.otherwise(xs,ys,row)) : S.Value}) ->
  {one(xs,ys,row,i,v) == L.finish(ys,L.follow(1n+n,ys,i),L.otherwise(xs,ys,row)) : S.Value}:
  decide(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n),
    ys,i,L.otherwise(xs,ys,row),last(xs,ys,row,i),v,L.follow(n,ys,next(ys,i)),exits(xs,ys,row,i),ih)

def simulate(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat,
             +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +u: Nat, +w: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,n,Tables{xs,ys,zs,a,p,d,h,e,g,u,w},m,i,ls) ==
   L.finish(ys,L.follow(1n+n,ys,i),L.otherwise(xs,ys,S.row_at(xs,a))) : S.Value}:
  match n:
    case 0n:
      %advance(0n,xs,ys,S.row_at(xs,a),i,S.Fault{},{==}) : {run(limit,0n,Tables{xs,ys,zs,a,p,d,h,e,g,u,w},m,i,ls) == _ : S.Value}
      stop(limit,xs,ys,zs,a,p,d,h,e,g,u,w,m,i,ls)
    case 1n+ +k:
      +t : Tables = Tables{xs,ys,zs,a,p,d,h,e,g,u,w}
      +j = next(ys,i)
      +fresh = registers(t,ys,i,ls)
      %advance(1n+k,xs,ys,S.row_at(xs,a),i,run(limit,k,t,m,j,fresh),simulate(limit,k,xs,ys,zs,a,p,d,h,e,g,u,w,m,j,fresh)) :
        {run(limit,1n+k,Tables{xs,ys,zs,a,p,d,h,e,g,u,w},m,i,ls) == _ : S.Value}
      step(limit,k,xs,ys,zs,a,p,d,h,e,g,u,w,m,i,ls)

def picked(b: Bool, order: Cmp, +x: S.Value, +y: S.Value, +o: S.Value, +q: S.Value, go: {x == y : S.Value}, no: {o == q : S.Value}) ->
  {indexed(b,order,x,o) == Bool.pick(S.Value,b,S.within(Cmp.is_lt(order),y),q) : S.Value}:
  match b order:
    case False{} _: no
    case True{} LT{}: go
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def member_read(b: Bool, sign: Cmp, order: Cmp, +f: S.Value, +x: S.Value, +y: S.Value, eq: {x == y : S.Value}) ->
  {member(b,sign,order,f,x) == Bool.pick(S.Value,Bool.and(b,Cmp.is_ge(sign)),S.within(Cmp.is_lt(order),f),y) : S.Value}:
  match b sign order:
    case False{} _ _: eq
    case True{} LT{} _: eq
    case True{} EQ{} LT{}: {==}
    case True{} EQ{} EQ{}: {==}
    case True{} EQ{} GT{}: {==}
    case True{} GT{} LT{}: {==}
    case True{} GT{} EQ{}: {==}
    case True{} GT{} GT{}: {==}

def middles(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +x: S.Value, +y: S.Value, eq: {x == y : S.Value}) ->
  {middle(xs,ys,row,x) == Bool.pick(S.Value,Bool.and(Nat.is_eq(L.kind(row),21n),L.present(row)),L.field(xs,L.symbol(row)),
    Bool.pick(S.Value,Nat.is_eq(L.kind(row),22n),S.within(Nat.is_lt(L.left(row),S.rows(xs)),y),L.otherwise(xs,ys,row))) : S.Value}:
  +sym = L.symbol(row)
  +k = L.kind(row)
  +o = rest(xs,ys,row)
  +b = Nat.is_eq(k,22n)
  +order = Nat.cmp(L.left(row),S.rows(xs))
  member_read(Nat.is_eq(k,21n),Z.compare32(S.cell(row,11n),0n),Nat.cmp(sym,S.rows(xs)),S.word(L.type_of(S.row_at(xs,sym))),
    indexed(b,order,x,o),Bool.pick(S.Value,b,S.within(Cmp.is_lt(order),y),L.otherwise(xs,ys,row)),
    picked(b,order,x,y,o,L.otherwise(xs,ys,row),eq,settled(xs,ys,row)))

def names(b: Bool, sign: Cmp, below: Bool, order: Cmp, +el: S.Value, +x: S.Value, +y: S.Value, +z: S.Value,
          one: {x == z : S.Value}, two: {y == z : S.Value}) ->
  {name(b,sign,below,order,el,x,y) ==
   Bool.pick(S.Value,Bool.and(Bool.and(b,Cmp.is_ge(sign)),below),S.within(Cmp.is_lt(order),el),z) : S.Value}:
  match b sign below order:
    case False{} _ _ _: one
    case True{} LT{} _ _: one
    case True{} EQ{} False{} _: two
    case True{} GT{} False{} _: two
    case True{} EQ{} True{} LT{}: {==}
    case True{} EQ{} True{} EQ{}: {==}
    case True{} EQ{} True{} GT{}: {==}
    case True{} GT{} True{} LT{}: {==}
    case True{} GT{} True{} EQ{}: {==}
    case True{} GT{} True{} GT{}: {==}

def entered(order: Cmp, +x: S.Value, +y: S.Value, eq: {x == y : S.Value}) ->
  {Q.load(1n,order,x) == S.within(Cmp.is_lt(order),y) : S.Value}:
  match order:
    case LT{}: eq
    case EQ{}: {==}
    case GT{}: {==}

def outers(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat, +u: S.Value, +v: S.Value,
           +one: {u == L.finish(ys,L.follow(1n+S.rows(ys),ys,first(xs,a)),L.otherwise(xs,ys,S.row_at(xs,a))) : S.Value},
           +two: {v == L.finish(ys,L.follow(1n+S.rows(ys),ys,first(xs,a)),L.otherwise(xs,ys,S.row_at(xs,a))) : S.Value}) ->
  {outer(xs,ys,zs,a,u,v) == L.result(xs,ys,zs,a) : S.Value}:
  +row = S.row_at(xs,a)
  +sym = L.symbol(row)
  +k = L.kind(row)
  +w = L.finish(ys,L.follow(1n+S.rows(ys),ys,first(xs,a)),L.otherwise(xs,ys,row))
  +b = Nat.is_eq(k,17n)
  +sign = Z.compare32(S.cell(row,11n),0n)
  +below = Cmp.is_lt(Z.compare(sym,S.rows(zs)))
  +order = Nat.cmp(sym,S.rows(zs))
  +z = Bool.pick(S.Value,Bool.and(Nat.is_eq(k,21n),L.present(row)),L.field(xs,sym),
    Bool.pick(S.Value,Nat.is_eq(k,22n),S.within(Nat.is_lt(L.left(row),S.rows(xs)),w),L.otherwise(xs,ys,row)))
  entered(Nat.cmp(a,S.rows(xs)),name(b,sign,below,order,L.element(zs,sym),middle(xs,ys,row,u),middle(xs,ys,row,v)),L.storage(xs,ys,zs,row),
    names(b,sign,below,order,L.element(zs,sym),middle(xs,ys,row,u),middle(xs,ys,row,v),z,
      middles(xs,ys,row,u,w,one),middles(xs,ys,row,v,w,two)))

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat,
            +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +u: Nat, +w: Nat, +m: Nat) ->
  {W.walk(Target.code(),Target.inputs(xs,ys,zs,a,p,d,h,e,g,u,w),m,ys) == L.result(xs,ys,zs,a) : S.Value}:
  +t : Tables = Tables{xs,ys,zs,a,p,d,h,e,g,u,w}
  +n = S.rows(ys)
  +limit : Nat = 1n+n
  +i = first(xs,a)
  +goal = L.finish(ys,L.follow(1n+n,ys,i),L.otherwise(xs,ys,S.row_at(xs,a)))
  +ls = early(t,xs,a)
  +rs = past(t,xs,a)
  +b = enclosed(limit,n,t,m,i,ls)
  +c = enclosed(limit,n,t,m,i,rs)
  Equal.trans(S.Value,W.walk(Target.code(),Target.inputs(xs,ys,zs,a,p,d,h,e,g,u,w),m,ys),outer(xs,ys,zs,a,b,c),L.result(xs,ys,zs,a),
    enter(n,xs,ys,zs,a,p,d,h,e,g,u,w,m),
    outers(xs,ys,zs,a,b,c,
      Equal.trans(S.Value,b,run(limit,n,t,m,i,ls),goal,ended(limit,n,t,m,i,ls),simulate(limit,n,xs,ys,zs,a,p,d,h,e,g,u,w,m,i,ls)),
      Equal.trans(S.Value,c,run(limit,n,t,m,i,rs),goal,ended(limit,n,t,m,i,rs),simulate(limit,n,xs,ys,zs,a,p,d,h,e,g,u,w,m,i,rs))))

def Target.execution(xs,ys,zs,a,p,d,h,e,g,u,w,m):
  +xs = xs
  +ys = ys
  +zs = zs
  +a = a
  +p = p
  +d = d
  +h = h
  +e = e
  +g = g
  +u = u
  +w = w
  +m = m
  +code = W.walk(Target.code(),Target.inputs(xs,ys,zs,a,p,d,h,e,g,u,w),m,ys)
  +tree = G.eval(T.tree(),T.inputs(xs,ys,zs,a),S.Modulo{m})
  Equal.trans(S.Value,code,L.result(xs,ys,zs,a),tree,machine(xs,ys,zs,a,p,d,h,e,g,u,w,m),
    Equal.sym(S.Value,tree,L.result(xs,ys,zs,a),Equal.trans(S.Value,tree,Model.run(xs,ys,zs,a),L.result(xs,ys,zs,a),
      P.source(xs,ys,zs,a,S.Modulo{m}),L.storage_type(xs,ys,zs,a))))
