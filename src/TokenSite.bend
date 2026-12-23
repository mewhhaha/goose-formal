import Base
import ./Iteration.bend as I
import ./Target.bend as Target
import ./TokenLoop.bend as L
import ./Wasm.bend as W

def ops(xs: List<&2,W.Instr>, tail: W.Code) -> W.Code:
  match xs:
    case Nil{}: tail
    case h <> t: W.Step{h,ops(t,tail)}

def line(xs: List<&2,W.Instr>) -> W.Code:
  ops(xs,W.End{})

def resolve(size: W.Instr, tail: W.Code) -> W.Code:
  W.Step{size,W.Call{W.Groups{125n,23n},2n,Target.callee3069(),tail}}

def access(+width: Nat, tail: W.Code) -> W.Code:
  resolve(W.Small32{width},resolve(W.Small32{width},tail))

def program(reg: Nat, tail: W.Code) -> W.Code:
  W.Step{W.Get{reg},resolve(W.Large32{W.Groups{118n,2n}},tail)}

def header(+reg: Nat, loc: Nat, tail: W.Code) -> W.Code:
  access(4n,W.Step{W.Load32{0n},resolve(W.Small32{24n},
    ops([W.Tee{reg},W.Load32{20n},W.Eqz32{}],
      W.If64{line([W.Get{reg},W.Load64{}]),
        line([W.Get{reg},W.Large32{W.Groups{loc,5n}},W.DeadCall{W.Groups{127n,23n}}]),tail}))})

def table(r: L.Allocation, reg: Nat, loc: Nat, tail: W.Code) -> W.Code:
  program(L.program(r),ops([W.Small32{12n},W.Add32{}],header(reg,loc,tail)))

def row(+r: L.Allocation) -> Nat:
  match r:
    case L.FirstTag{rest,row}: 10n
    case L.NextTag{rest,row}: 11n
    case L.LastTag{rest,row}: 11n
    case L.Edited{rest,fields,steps,head,table,node}: 6n
    case L.Flat{site}: Bool.pick(Nat,Nat.is_eq(L.out(L.Flat{site}),3n),4n,5n)

def field(r: L.Allocation, offset: Nat, to: Nat, tail: W.Code) -> W.Code:
  W.Step{W.Get{row(r)},resolve(W.Small32{32n},ops([W.Small32{offset},W.Add32{}],
    access(4n,ops([W.Load32{0n},W.ExtendS32{},W.Set{to}],tail))))}

def abort(loc: Nat, number: Nat, tail: W.Code) -> W.Code:
  W.IfVoid{line([W.Large32{W.Groups{loc,5n}},W.Abort{W.Groups{number,24n}}]),tail}

def finish(r: L.Allocation, from: Nat, depth: Nat) -> W.Code:
  +r = r
  line([W.Get{from},W.Set{L.out(r)},W.Get{L.outer(r)},W.RestoreAliases{},W.Br{depth}])

def compare(+r: L.Allocation) -> W.Code:
  W.Block{L.block(r),finish(r,L.result(r),0n)}

def pack(+r: L.Allocation) -> W.Code:
  +view = L.left(r)
  +lo = L.counter(r)
  +hi = L.limit(r)
  ops([W.Get{view},W.Wrap64{},W.Get{lo},W.Wrap64{},W.Add32{},W.Extend32{},
       W.Get{hi},W.Get{lo},W.Sub64{},W.Count64{},W.Shl64{},W.Or64{},
       W.Set{view},W.ReadAliases{},W.Set{L.inner(r)}],compare(r))

def span(+r: L.Allocation) -> W.Code:
  +lo = L.counter(r)
  +hi = L.limit(r)
  ops([W.Get{lo},W.Get{hi},W.Gt64{},W.Get{hi},W.Get{L.left(r)},W.Count64{},W.Shr64{},W.Gt64{},W.Or32{}],
    abort(101n,6n,pack(r)))

def load(+r: L.Allocation) -> W.Code:
  +p = L.program(r)
  +i = L.left(r)
  +lo = L.counter(r)
  +hi = L.limit(r)
  ops([W.Get{lo},W.Wrap64{},W.Get{i},W.Wrap64{},W.Small32{5n},W.Shl32{},W.Add32{},W.Set{row(r)}],
    program(p,header(p,101n,W.Step{W.Set{i},field(r,8n,lo,field(r,12n,hi,span(r)))})))

def inside(+r: L.Allocation) -> W.Code:
  +lo = L.counter(r)
  table(r,row(r),100n,ops([W.Set{lo},W.Get{L.left(r)},W.Get{lo},W.Count64{},W.Shr64{},W.Ge64{}],
    abort(100n,4n,load(r))))

# The empty view goes through the compiler's regular same_bytes arm.
# Nonempty literal keys cannot reach the first iteration of this loop.
def set_empty(+r: L.Allocation, value: W.Instr, depth: Nat) -> W.Code:
  line([value,W.Set{L.empty(r)},W.Br{depth}])

def empty_step(+r: L.Allocation) -> W.Code:
  +i : Nat = 2n+L.counter(r)
  +left = L.counter(r)
  +right = L.limit(r)
  cmp = ops([W.Get{L.temp(r)},W.Get{right},W.Wrap64{},W.Get{left},W.Wrap64{},W.Add32{}],
    L.resolve(ops([W.Eq32{},W.BrIf{0n}],set_empty(r,W.False32{},4n))))
  inc = line([W.Get{i},W.Const64{1n},W.Add64{},W.Set{i},W.Br{0n}])
  ops([W.Get{i},W.Get{1n+i},W.Ge64{},W.BrIf{1n},
       W.Get{L.scratch(r)},W.Get{i},W.Wrap64{},W.True32{},W.Mul32{},W.Add32{}],
    L.resolve(ops([W.Mask32{},W.And32{},W.Set{L.temp(r)},W.Get{i},W.Set{left}],
      W.Block{W.Block{cmp,W.End{}},inc})))

def empty_loop(+r: L.Allocation) -> W.Code:
  +left = L.counter(r)
  +i : Nat = 2n+left
  ops([W.Const64{0n},W.Set{i},W.Get{left},W.Count64{},W.Shr64{},W.Set{1n+i},
       W.Get{left},W.Wrap64{},W.Set{L.scratch(r)}],
    W.Block{W.Loop{empty_step(r),W.End{}},set_empty(r,W.True32{},0n)})

def fallback(+r: L.Allocation) -> W.Code:
  +left = L.counter(r)
  +right = L.limit(r)
  same = ops([W.Get{left},W.Count64{},W.Shr64{},W.Get{right},W.Count64{},W.Shr64{},
              W.Eq64{},W.BrIf{0n}],set_empty(r,W.False32{},1n))
  ops([W.Eqz32{},W.BrIf{0n},W.EmptyView{0n,92n,1n},W.Set{left},W.Get{L.right(r)},W.Set{right}],
    W.Block{W.Block{same,empty_loop(r)},finish(r,L.empty(r),1n)})

def guard(+r: L.Allocation) -> W.Code:
  +id = L.left(r)
  past : W.Code = W.Step{W.Get{id},table(r,L.scratch(r),99n,line([W.Count64{},W.Shr64{},W.GeS64{}]))}
  ops([W.Get{id},W.Const64{0n},W.LtS64{}],W.If32{line([W.True32{}]),past,fallback(r)})

def body(+r: L.Allocation) -> W.Code:
  W.Block{guard(r),inside(r)}
