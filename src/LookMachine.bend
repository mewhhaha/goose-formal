import Base
import ./ParserBounds.bend as H
import ./ParserMachine.bend as A
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TokenBranch.bend as B
import ./TokenCall.bend as C
import ./TokenLoop.bend as L
import ./TokenSite.bend as D
import ./Wasm.bend as W
import ./WindowMachine.bend as M

type Site is Data:
  Next{}
  After{}
  Trusted{}

def receiver(r: Site) -> Nat:
  match r:
    case Next{}: 7n
    case After{}: 3n
    case Trusted{}: 19n

def distance(r: Site) -> Nat:
  match r:
    case After{}: 2n
    case _: 1n

def pointer(r: Site) -> Nat:
  match r:
    case Trusted{}: 24n
    case _: 11n

def index(r: Site) -> Nat:
  match r:
    case Next{}: 14n
    case After{}: 12n
    case Trusted{}: 25n

def value(r: Site) -> Nat:
  match r:
    case Next{}: 12n
    case After{}: 13n
    case Trusted{}: 23n

def field(reg: Nat, offset: Nat, tail: W.Code) -> W.Code:
  W.Step{W.Get{reg},D.resolve(W.Small32{86n},D.ops([W.Small32{offset},W.Add32{}],
    D.access(8n,W.Step{W.Load64{},tail})))}

def plus(+r: Site, tail: W.Code) -> W.Code:
  field(receiver(r),8n,D.ops([W.Const64{distance(r)},W.Add64{}],tail))

def guard(+r: Site) -> W.Code:
  field(receiver(r),16n,D.line([W.LtS64{},W.BrIf{0n},W.Const64{0n},W.Set{value(r)},W.Br{1n}]))

def fetch(+r: Site) -> W.Code:
  load = D.ops([W.Small32{30n},W.Add32{}],D.resolve(W.True32{},D.resolve(W.True32{},
    D.line([W.Load8{},W.Extend32{},W.Set{value(r)},W.Br{0n}]))))
  D.ops([W.Get{pointer(r)},W.Wrap64{},W.Get{index(r)},W.Wrap64{},W.Small32{5n},W.Shl32{},W.Add32{}],
    D.resolve(W.Small32{32n},load))

def bounds(+r: Site) -> W.Code:
  D.ops([W.Tee{index(r)},W.Get{pointer(r)},W.Count64{},W.Shr64{},W.Ge64{}],
    W.IfVoid{D.line([W.Small32{42n},W.Abort{W.Groups{4n,24n}}]),fetch(r)})

def read(+r: Site) -> W.Code:
  field(receiver(r),24n,W.Step{W.Set{pointer(r)},plus(r,bounds(r))})

def save(+r: Site, tail: W.Code) -> W.Code:
  D.ops([W.Set{receiver(r)},W.Const64{distance(r)},W.Drop{}],W.Block{W.Block{plus(r,guard(r)),read(r)},tail})

def code(r: Site, tail: W.Code) -> W.Code:
  W.Step{W.Get{1n},save(r,tail)}

def pos(r: Site, u: A.Cursor) -> Nat:
  H.offset(A.pos(u),distance(r))

def captured(r: Site, u: A.Cursor, ls: W.Locals) -> W.Locals:
  W.SetAt{receiver(r),A.slot(u),ls}

def entries(+r: Site, +u: A.Cursor, ls: W.Locals) -> W.Locals:
  W.SetAt{pointer(r),A.table(u),captured(r,u,ls)}

def hit(+r: Site, +u: A.Cursor) -> Nat:
  S.cell(S.row_at(A.kinds(u),pos(r,u)),7n)

def at(+r: Site, +u: A.Cursor, ls: W.Locals) -> W.Locals:
  W.SetAt{index(r),W.Long{pos(r,u)},entries(r,u,ls)}

def found(+r: Site, +u: A.Cursor, ls: W.Locals) -> W.Locals:
  W.SetAt{value(r),W.Long{hit(r,u)},at(r,u,ls)}

def absent(+r: Site, u: A.Cursor, ls: W.Locals) -> W.Locals:
  W.SetAt{value(r),W.Long{0n},captured(r,u,ls)}

def start(+r: Site, +u: A.Cursor, tail: W.Code, +ls: W.Locals, +m: Nat, first: W.Slot) -> W.Flow:
  control = W.add64(A.pos(u),distance(r),first,captured(r,u,ls),W.EmptyStack{},W.Plain{W.Saved{}})
  W.exec(tail,W.leave(W.exec(read(r),W.leave(W.exec(guard(r),control,m)),m)),m)

def load(+r: Site, +u: A.Cursor, tail: W.Code, ls: W.Locals, +m: Nat, first: W.Slot) -> W.Flow:
  before = W.add64(A.pos(u),distance(r),first,entries(r,u,ls),W.EmptyStack{},W.Plain{W.Saved{}})
  W.exec(tail,W.leave(W.exec(bounds(r),before,m)),m)

def branch(order: Cmp, yes: W.Flow, no: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(order),yes,no)

def inside(+order: Cmp, yes: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(order),yes,W.Trap{}))

def select(+r: Site, +u: A.Cursor, +tail: W.Code, +ls: W.Locals, +m: Nat, first: W.Slot) -> W.Flow:
  branch(Z.compare(pos(r,u),A.end(u)),P.path(load(r,u,tail,ls,m,first)),P.path(W.exec(tail,L.run(absent(r,u,ls)),m)))

def result(+r: Site, +u: A.Cursor, +tail: W.Code, +ls: W.Locals, +m: Nat) -> W.Flow:
  branch(Z.compare(pos(r,u),A.end(u)),
    inside(Nat.cmp(pos(r,u),S.rows(A.kinds(u))),P.path(W.exec(tail,L.run(found(r,u,ls)),m))),
    P.path(W.exec(tail,L.run(absent(r,u,ls)),m)))

type Follow is Data:
  Then{op: W.Instr, tail: W.Code}
  Block{body: W.Code, tail: W.Code}

def rest(f: Follow) -> W.Code:
  match f:
    case Then{op,t}: W.Step{op,t}
    case Block{b,t}: W.Block{b,t}

def stored(+r: Site, +u: A.Cursor, +f: Follow, +ls: W.Locals, +m: Nat) ->
  {P.path(W.exec(save(r,rest(f)),W.push(A.slot(u),ls,W.EmptyStack{},W.Plain{W.Saved{}}),m)) ==
   P.path(start(r,u,rest(f),ls,m,W.get(ls,0n))) : W.Flow}:
  match r f:
    case Next{} Then{op,t}: {==}
    case After{} Then{op,t}: {==}
    case Trusted{} Then{op,t}: {==}
    case Next{} Block{b,t}: {==}
    case After{} Block{b,t}: {==}
    case Trusted{} Block{b,t}: {==}

def compared(+r: Site, +u: A.Cursor, +f: Follow, +ls: W.Locals, +m: Nat, +p: Nat, +fields: W.Slot) ->
  {P.path(start(r,u,rest(f),ls,m,W.Record{p,0n,fields})) == select(r,u,rest(f),ls,m,W.get(ls,0n)) : W.Flow}:
  match r f:
    case Next{} Then{op,t}: {==}
    case After{} Then{op,t}: {==}
    case Trusted{} Then{op,t}: {==}
    case Next{} Block{b,t}: {==}
    case After{} Block{b,t}: {==}
    case Trusted{} Block{b,t}: {==}

def selected(+r: Site, +u: A.Cursor, +f: Follow, +ls: W.Locals, +m: Nat, +p: Nat, +fields: W.Slot) ->
  {select(r,u,rest(f),ls,m,W.Record{p,0n,fields}) == result(r,u,rest(f),ls,m) : W.Flow}:
  match r f:
    case Next{} Then{op,t}: {==}
    case After{} Then{op,t}: {==}
    case Trusted{} Then{op,t}: {==}
    case Next{} Block{b,t}: {==}
    case After{} Block{b,t}: {==}
    case Trusted{} Block{b,t}: {==}

def evaluate(+r: Site, +u: A.Cursor, +f: Follow, +ls: W.Locals, +m: Nat, +p: Nat, +fields: W.Slot,
             +program: {W.get(ls,0n) == W.Record{p,0n,fields} : W.Slot},
             cursor: {W.get(ls,1n) == A.slot(u) : W.Slot}) ->
  {P.path(W.exec(code(r,rest(f)),L.run(ls),m)) == result(r,u,rest(f),ls,m) : W.Flow}:
  +tail = rest(f)
  +out = result(r,u,tail,ls,m)
  +arg : W.Slot = W.Record{p,0n,fields}
  +reg = W.get(ls,0n)
  +first = W.exec(save(r,tail),W.push(A.slot(u),ls,W.EmptyStack{},W.Plain{W.Saved{}}),m)
  %Equal.sym(W.Slot,W.get(ls,1n),A.slot(u),cursor) :
    {P.path(W.exec(save(r,tail),W.push(_,ls,W.EmptyStack{},W.Plain{W.Saved{}}),m)) == out : W.Flow}
  %Equal.sym(W.Flow,P.path(first),P.path(start(r,u,tail,ls,m,reg)),stored(r,u,f,ls,m)) : {_ == out : W.Flow}
  %Equal.sym(W.Slot,reg,arg,program) : {P.path(start(r,u,tail,ls,m,_)) == out : W.Flow}
  %Equal.sym(W.Flow,P.path(start(r,u,tail,ls,m,arg)),select(r,u,tail,ls,m,reg),compared(r,u,f,ls,m,p,fields)) :
    {_ == out : W.Flow}
  %Equal.sym(W.Slot,reg,arg,program) : {select(r,u,tail,ls,m,_) == out : W.Flow}
  selected(r,u,f,ls,m,p,fields)

def args(+r: Site, +u: A.Cursor, +f: Follow, +ls: W.Locals, +m: Nat, +x: C.Input, +c: M.Context,
         program: {W.get(ls,0n) == C.program(x,c) : W.Slot},
         cursor: {W.get(ls,1n) == A.slot(u) : W.Slot}) ->
  {P.path(W.exec(code(r,rest(f)),L.run(ls),m)) == result(r,u,rest(f),ls,m) : W.Flow}:
  evaluate(r,u,f,ls,m,C.record(x),W.Cell{0n,C.buffer(x,c),W.Cell{12n,C.header(x),W.Unknown{}}},program,cursor)
