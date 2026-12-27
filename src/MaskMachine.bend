import Base
import ./Bits.bend as B
import ./MaskPacking.bend as P
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# States between straight-line instruction sequences. Each branch is
# interpreted by W.exec with the same locals, stack and stack pointer
# that the complete execution passes to it.
def ops(xs: List<&2,W.Instr>, rest: W.Code) -> W.Code:
  match xs:
    case Nil{}: rest
    case h <> t: W.Step{h,ops(t,rest)}

def run(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def push(ls: W.Locals, x: W.Slot) -> W.Flow:
  W.push(x,ls,W.EmptyStack{},W.Plain{W.Saved{}})

def done() -> W.Code:
  ops([W.Get{15n},W.Set{7n},W.Br{0n}],W.End{})

def return_to(f: W.Flow, m: Nat) -> S.Value:
  W.observe(W.exec(ops([W.Get{8n},W.WriteSP{},W.Get{7n}],W.End{}),W.leave(f),m))

def resume(c: W.Code, f: W.Flow, +m: Nat) -> S.Value:
  return_to(W.exec(c,f,m),m)

def phase(c: W.Code, ls: W.Locals, m: Nat) -> S.Value:
  resume(c,run(ls),m)

def ended(+f: W.Flow, +m: Nat) -> {W.exec(W.End{},f,m) == f : W.Flow}:
  match f:
    case W.Trap{}: {==}
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Fork{_,_,_}: {==}
    case W.Exited{_,_}: {==}

law split:
  for +c: W.Code
  for +b: Bool
  for +y: W.Flow
  for +n: W.Flow
  for +m: Nat
  {resume(c,W.Fork{b,y,n},m) == S.choose(S.bit(b),resume(c,y,m),resume(c,n,m)) : S.Value}

def split(c,b,y,n,m):
  match c:
    case W.End{}:
      +out = S.choose(S.bit(b),return_to(y,m),return_to(n,m))
      %Equal.sym(W.Flow,W.exec(W.End{},y,m),y,ended(y,m)) :
        {out == S.choose(S.bit(b),return_to(_,m),resume(W.End{},n,m)) : S.Value}
      %Equal.sym(W.Flow,W.exec(W.End{},n,m),n,ended(n,m)) :
        {out == S.choose(S.bit(b),return_to(y,m),return_to(_,m)) : S.Value}
      {==}
    case W.Step{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.Call{_,_,_,_}: {==}

# Representations reachable in the accumulator and the two forms
# of a multi-byte immediate, in addition to the one-byte case.
type Acc is Data:
  Byte{value: Nat}
  Full{value: Nat}
  Bits{bits: List<&2,Bool>}

type Mask is Data:
  Small{n: Nat}
  Two{groups: W.Immediate}
  Many{groups: List<&2,Nat>}

def load(x: Acc) -> W.Slot:
  match x:
    case Byte{n}: W.Small{n}
    case Full{n}: W.Full32{n}
    case Bits{xs}: W.Pattern{xs}

def atom(x: Acc) -> S.Atom:
  match x:
    case Byte{n}: S.Word{n}
    case Full{n}: S.Word{n}
    case Bits{xs}: S.Flags{xs}

def val(x: Acc) -> S.Value:
  S.Good{atom(x)}

def instruction(mask: Mask) -> W.Instr:
  match mask:
    case Small{n}: W.Small32{n}
    case Two{i}: W.Large32{i}
    case Many{gs}: W.Literal32{gs}

def literal(mask: Mask) -> S.Value:
  match mask:
    case Small{n}: S.word(n)
    case Two{i}: S.word(W.number(i))
    case Many{gs}: S.literal32(gs)

def packed(a: Nat, b: Nat) -> Nat:
  B.value(B.union(B.digits(32n,a),B.digits(32n,b)))

def mixed(xs: List<&2,Bool>, n: Nat) -> Acc:
  Bits{B.union(B.truncate(32n,xs),B.digits(32n,n))}

def add(a: Acc, y: Mask) -> Acc:
  match a y:
    case Byte{x} Small{n}: Byte{packed(x,n)}
    case Byte{x} Two{i}: Full{packed(x,W.number(i))}
    case Byte{x} Many{gs}: Bits{B.union(B.digits(32n,x),B.truncate(32n,B.expand(gs,32n)))}
    case Full{x} Small{n}: Full{packed(x,n)}
    case Full{x} Two{i}: Full{packed(x,W.number(i))}
    case Full{x} Many{gs}: Bits{B.union(B.digits(32n,x),B.truncate(32n,B.expand(gs,32n)))}
    case Bits{xs} Small{n}: mixed(xs,n)
    case Bits{xs} Two{i}: mixed(xs,W.number(i))
    case Bits{xs} Many{gs}: Bits{B.union(B.truncate(32n,xs),B.truncate(32n,B.expand(gs,32n)))}

def writes(+a: Acc, +y: Mask) ->
  {P.combine(val(a),literal(y)) == val(add(a,y)) : S.Value}:
  match a y:
    case Byte{_} Small{_}: {==}
    case Byte{_} Two{_}: {==}
    case Byte{_} Many{_}: {==}
    case Full{_} Small{_}: {==}
    case Full{_} Two{_}: {==}
    case Full{_} Many{_}: {==}
    case Bits{_} Small{_}: {==}
    case Bits{_} Two{_}: {==}
    case Bits{_} Many{_}: {==}

def current(ls: W.Locals, a: Acc) -> W.Locals:
  W.SetAt{15n,load(a),ls}

def update(mask: Mask) -> W.Code:
  ops([W.Get{15n},instruction(mask),W.Or32{},W.Set{15n}],W.End{})

def stored(+ls: W.Locals, +a: Acc, +y: Mask, m: Nat) ->
  {W.exec(update(y),run(current(ls,a)),m) == run(current(current(ls,a),add(a,y))) : W.Flow}:
  match a y:
    case Byte{_} Small{_}: {==}
    case Byte{_} Two{_}: {==}
    case Byte{_} Many{_}: {==}
    case Full{_} Small{_}: {==}
    case Full{_} Two{_}: {==}
    case Full{_} Many{_}: {==}
    case Bits{_} Small{_}: {==}
    case Bits{_} Two{_}: {==}
    case Bits{_} Many{_}: {==}

def selected(+on: Bool, +a: Acc, +y: Mask, +no: S.Value, +yes: S.Value, -next: @+v:S.Value -> S.Value,
             skip: {no == next(val(a)) : S.Value},
             write: {yes == next(val(add(a,y))) : S.Value}) ->
  {S.choose(S.bit(Bool.not(on)),no,yes) == S.bind(P.mark(val(a),on,literal(y)),next) : S.Value}:
  match on:
    case False{}: skip
    case True{}:
      %Equal.sym(S.Value,P.combine(val(a),literal(y)),val(add(a,y)),writes(a,y)) :
        {yes == S.bind(_,next) : S.Value}
      write

def paths(+on: Bool, +ls: W.Locals, +a: Acc, +y: Mask, +tail: W.Code, +m: Nat,
          -next: @+v:S.Value -> S.Value,
          skip: {phase(tail,current(ls,a),m) == next(val(a)) : S.Value},
          write: {phase(tail,current(current(ls,a),add(a,y)),m) == next(val(add(a,y))) : S.Value}) ->
  {resume(tail,W.Fork{Bool.not(on),run(current(ls,a)),W.leave(W.exec(update(y),run(current(ls,a)),m))},m) ==
   S.bind(P.mark(val(a),on,literal(y)),next) : S.Value}:
  +old = current(ls,a)
  +new = current(old,add(a,y))
  +fork : W.Flow = W.Fork{Bool.not(on),run(old),run(new)}
  %Equal.sym(W.Flow,W.exec(update(y),run(old),m),run(new),stored(ls,a,y,m)) :
    {resume(tail,W.Fork{Bool.not(on),run(old),W.leave(_)},m) == S.bind(P.mark(val(a),on,literal(y)),next) : S.Value}
  %Equal.sym(S.Value,resume(tail,fork,m),S.choose(S.bit(Bool.not(on)),phase(tail,old,m),phase(tail,new,m)),
             split(tail,Bool.not(on),run(old),run(new),m)) : {_ == S.bind(P.mark(val(a),on,literal(y)),next) : S.Value}
  selected(on,a,y,phase(tail,old,m),phase(tail,new,m),next,skip,write)

def guard(i: Nat, y: Mask, tail: W.Code) -> W.Code:
  W.Block{ops([W.Get{i},W.Eqz32{},W.BrIf{0n}],update(y)),tail}

def guarded(+x: W.Slot, ls: W.Locals, y: Mask, tail: W.Code, +m: Nat) -> S.Value:
  resume(tail,W.leave(W.exec(ops([W.Eqz32{},W.BrIf{0n}],update(y)),push(ls,x),m)),m)

def control(+i: Nat, +on: Bool, +ls: W.Locals, +a: Acc, +y: Mask, +tail: W.Code, +m: Nat,
            -next: @+v:S.Value -> S.Value,
            get: {W.get(current(ls,a),i) == W.Flag{on} : W.Slot},
            skip: {phase(tail,current(ls,a),m) == next(val(a)) : S.Value},
            write: {phase(tail,current(current(ls,a),add(a,y)),m) == next(val(add(a,y))) : S.Value}) ->
  {phase(guard(i,y,tail),current(ls,a),m) == S.bind(P.mark(val(a),on,literal(y)),next) : S.Value}:
  +old = current(ls,a)
  %Equal.sym(W.Slot,W.get(old,i),W.Flag{on},get) :
    {guarded(_,old,y,tail,m) == S.bind(P.mark(val(a),on,literal(y)),next) : S.Value}
  paths(on,ls,a,y,tail,m,next,skip,write)

# Only these eight live locals cross a conditional assignment. The
# accumulator is always at the top and the scratch locals start at 16.
type Inputs is Data:
  Inputs{record: W.Slot, region: Bool, headers: Bool, reusable: Bool, value: Bool, address: Bool, prior: Bool}

def record(c: Inputs) -> W.Slot:
  match c:
    case Inputs{x,_,_,_,_,_,_}: x

def saved(+ls: W.Locals) -> List<&2,W.Slot>:
  [W.get(ls,0n),W.get(ls,8n),W.get(ls,9n),W.get(ls,10n),
   W.get(ls,11n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n)]

def expected(c: Inputs) -> List<&2,W.Slot>:
  match c:
    case Inputs{x,r,h,u,v,a,p}:
      [x,W.Saved{},W.Flag{r},W.Flag{h},W.Flag{u},W.Flag{v},W.Flag{a},W.Flag{p}]

def Ready(ls: W.Locals, c: Inputs) -> Type:
  {saved(ls) == expected(c) : List<&2,W.Slot>}

def repeat(-x: List<&2,W.Slot>, -y: List<&2,W.Slot>, p: {x == y : List<&2,W.Slot>}) ->
  {x == y : List<&2,W.Slot>} & ({x == y : List<&2,W.Slot>} & {x == y : List<&2,W.Slot>}):
  %p : {x == _ : List<&2,W.Slot>} & ({x == _ : List<&2,W.Slot>} & {x == _ : List<&2,W.Slot>})
  ({==},{==},{==})

def use(-T: Type, -P: Type, ps: P & (P & P), f: P -> P -> P -> T) -> T:
  (p,q,r) = ps
  f(p,q,r)

def branches(-T: Type, -ls: W.Locals, -c: Inputs, p: Ready(ls,c),
             f: Ready(ls,c) -> Ready(ls,c) -> Ready(ls,c) -> T) -> T:
  use(T,Ready(ls,c),repeat(saved(ls),expected(c),p),f)

def at(xs: List<&2,W.Slot>, i: Nat) -> W.Slot:
  match xs i:
    case Nil{} _: W.Unknown{}
    case x <> _ 0n: x
    case _ <> t 1n+j: at(t,j)

def argument(+ls: W.Locals, +c: Inputs, p: Ready(ls,c)) ->
  {W.get(ls,0n) == record(c) : W.Slot}:
  match c:
    case Inputs{+x,+r,+h,+u,+v,+a,+b}:
      %p : {W.get(ls,0n) == at(_,0n) : W.Slot}
      {==}

def stack_pointer(+ls: W.Locals, +c: Inputs, p: Ready(ls,c)) ->
  {W.get(ls,8n) == W.Saved{} : W.Slot}:
  match c:
    case Inputs{_,_,_,_,_,_,_}:
      %p : {W.get(ls,8n) == at(_,1n) : W.Slot}
      {==}

def exit(ls: W.Locals, a: Acc, sp: W.Slot, m: Nat) -> S.Value:
  W.observe(W.exec(ops([W.WriteSP{},W.Get{7n}],W.End{}),push(W.SetAt{7n,load(a),ls},sp),m))

def leaves(+ls: W.Locals, +a: Acc, +m: Nat) ->
  {phase(done(),current(ls,a),m) == exit(current(ls,a),a,W.get(ls,8n),m) : S.Value}:
  match a:
    case Byte{_}: {==}
    case Full{_}: {==}
    case Bits{_}: {==}

def answer(ls: W.Locals, +a: Acc, m: Nat) ->
  {exit(ls,a,W.Saved{},m) == val(a) : S.Value}:
  match a:
    case Byte{_}: {==}
    case Full{_}: {==}
    case Bits{_}: {==}

def finish(+ls: W.Locals, +a: Acc, +m: Nat, +c: Inputs, ok: Ready(ls,c)) ->
  {phase(done(),current(ls,a),m) == val(a) : S.Value}:
  +old = current(ls,a)
  Equal.trans(S.Value,phase(done(),old,m),exit(old,a,W.get(ls,8n),m),val(a),leaves(ls,a,m),
    %Equal.sym(W.Slot,W.get(ls,8n),W.Saved{},stack_pointer(ls,c,ok)) :
      {exit(old,a,_,m) == val(a) : S.Value}
    answer(old,a,m))

type Flag is Data:
  Region{}
  Headers{}
  Reusable{}
  Value{}
  Address{}
  Prior{}

def index(g: Flag) -> Nat:
  match g:
    case Region{}: 9n
    case Headers{}: 10n
    case Reusable{}: 11n
    case Value{}: 12n
    case Address{}: 13n
    case Prior{}: 14n

def enabled(g: Flag, c: Inputs) -> Bool:
  match g c:
    case Region{} Inputs{_,b,_,_,_,_,_}: b
    case Headers{} Inputs{_,_,b,_,_,_,_}: b
    case Reusable{} Inputs{_,_,_,b,_,_,_}: b
    case Value{} Inputs{_,_,_,_,b,_,_}: b
    case Address{} Inputs{_,_,_,_,_,b,_}: b
    case Prior{} Inputs{_,_,_,_,_,_,b}: b

def fetch(+g: Flag, +ls: W.Locals, +a: Acc, +c: Inputs, p: Ready(ls,c)) ->
  {W.get(current(ls,a),index(g)) == W.Flag{enabled(g,c)} : W.Slot}:
  match g c:
    case Region{} Inputs{_,_,_,_,_,_,_}:
      %p : {W.get(ls,9n) == at(_,2n) : W.Slot}
      {==}
    case Headers{} Inputs{_,_,_,_,_,_,_}:
      %p : {W.get(ls,10n) == at(_,3n) : W.Slot}
      {==}
    case Reusable{} Inputs{_,_,_,_,_,_,_}:
      %p : {W.get(ls,11n) == at(_,4n) : W.Slot}
      {==}
    case Value{} Inputs{_,_,_,_,_,_,_}:
      %p : {W.get(ls,12n) == at(_,5n) : W.Slot}
      {==}
    case Address{} Inputs{_,_,_,_,_,_,_}:
      %p : {W.get(ls,13n) == at(_,6n) : W.Slot}
      {==}
    case Prior{} Inputs{_,_,_,_,_,_,_}:
      %p : {W.get(ls,14n) == at(_,7n) : W.Slot}
      {==}

type Assignment is Data:
  When{bit: Flag, mask: Mask}

def program(xs: List<&2,Assignment>) -> W.Code:
  match xs:
    case Nil{}: done()
    case When{g,y} <> more: guard(index(g),y,program(more))

def assign(xs: List<&2,Assignment>, +c: Inputs, v: S.Value) -> S.Value:
  match xs:
    case Nil{}: v
    case When{g,y} <> more:
      S.bind(P.mark(v,enabled(g,c),literal(y)),+x => assign(more,c,x))

# A write shadows local 15. All other live locals retain their values
# in both continuations. The induction is on the assignment list.
law assignments:
  for +xs: List<&2,Assignment>
  for +c: Inputs
  for +ls: W.Locals
  for +a: Acc
  for +m: Nat
  for ok: Ready(ls,c)
  {phase(program(xs),current(ls,a),m) == assign(xs,c,val(a)) : S.Value}

def assignments(xs,c,ls,a,m,ok):
  match xs:
    case Nil{}: finish(ls,a,m,c,ok)
    case When{+g,+y} <> +more:
      +tail = program(more)
      +on = enabled(g,c)
      +old = current(ls,a)
      branches({phase(guard(index(g),y,tail),old,m) ==
                S.bind(P.mark(val(a),on,literal(y)),+x => assign(more,c,x)) : S.Value},ls,c,ok,p => q => r =>
        control(index(g),on,ls,a,y,tail,m,+x => assign(more,c,x),fetch(g,ls,a,c,p),
          assignments(more,c,ls,a,m,q),assignments(more,c,old,add(a,y),m,r)))

# Two nested blocks implement a signed minimum before an unsigned
# wrap. In the first branch the result local receives the limit. The
# branch out of both blocks leaves the original operand in the other.
type Counter is Data:
  Raw{}
  Index{}
  Mutation{}

def input(k: Counter) -> Nat:
  match k:
    case Raw{}: 22n
    case Index{}: 19n
    case Mutation{}: 19n

def result(k: Counter) -> Nat:
  match k:
    case Raw{}: 19n
    case Index{}: 20n
    case Mutation{}: 21n

def wrapped(k: Counter) -> Nat:
  match k:
    case Raw{}: 16n
    case Index{}: 17n
    case Mutation{}: 18n

def offset(k: Counter) -> Nat:
  match k:
    case Raw{}: 11n
    case Index{}: 27n
    case Mutation{}: 35n

def minimum(+k: Counter, tail: W.Code) -> W.Code:
  +src = input(k)
  +dst = result(k)
  out = wrapped(k)
  W.Block{W.Block{ops([W.Get{src},W.Const64{2n},W.GeS64{},W.BrIf{0n},
                      W.Get{src},W.Set{dst},W.Br{1n}],W.End{}),
                  ops([W.Const64{2n},W.Set{dst},W.Br{0n}],W.End{})},
          ops([W.Get{dst},W.Wrap64{},W.Set{out}],tail)}

def assigned(ls: W.Locals, +k: Counter, x: Nat, +v: Nat) -> W.Locals:
  src = input(k)
  dst = result(k)
  out = wrapped(k)
  W.SetAt{out,W.Offset{v},W.SetAt{dst,W.Long{v},W.SetAt{src,W.Long{x},ls}}}

def narrow(b: Cmp, x: Nat) -> S.Value:
  S.apply(~S.narrow,S.word(32n),S.choose(S.bit(Cmp.is_lt(b)),S.word(x),S.word(2n)))

def cap(+x: Nat) -> S.Value:
  narrow(Z.compare(x,2n),x)

def small(x: Nat) -> S.Value:
  S.word(B.low(32n,x))

def choose(+order: Cmp, +x: Nat, +two: S.Value, +keep: S.Value, -next: @+v:S.Value -> S.Value,
           ge: {two == next(small(2n)) : S.Value}, lt: {keep == next(small(x)) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),two,keep) == S.bind(narrow(order,x),next) : S.Value}:
  match order:
    case LT{}: lt
    case EQ{}: ge
    case GT{}: ge

def select(+k: Counter, +tail: W.Code, +ls: W.Locals, +x: Nat, +m: Nat) ->
  {phase(minimum(k,tail),W.SetAt{input(k),W.Long{x},ls},m) ==
   S.choose(S.bit(Cmp.is_ge(Z.compare(x,2n))),
     phase(tail,assigned(ls,k,x,2n),m),
     phase(tail,assigned(ls,k,x,x),m)) : S.Value}:
  match k:
    case Raw{}: {==}
    case Index{}: {==}
    case Mutation{}: {==}

def choice(+k: Counter, +tail: W.Code, +ls: W.Locals, +x: Nat, +m: Nat, -next: @+v:S.Value -> S.Value,
           ge: {phase(tail,assigned(ls,k,x,2n),m) == next(small(2n)) : S.Value},
           lt: {phase(tail,assigned(ls,k,x,x),m) == next(small(x)) : S.Value}) ->
  {phase(minimum(k,tail),W.SetAt{input(k),W.Long{x},ls},m) == S.bind(cap(x),next) : S.Value}:
  +old : W.Locals = W.SetAt{input(k),W.Long{x},ls}
  +two = phase(tail,assigned(ls,k,x,2n),m)
  +keep = phase(tail,assigned(ls,k,x,x),m)
  %Equal.sym(S.Value,phase(minimum(k,tail),old,m),S.choose(S.bit(Cmp.is_ge(Z.compare(x,2n))),two,keep),
             select(k,tail,ls,x,m)) : {_ == S.bind(cap(x),next) : S.Value}
  choose(Z.compare(x,2n),x,two,keep,next,ge,lt)

def amount(k: Counter) -> Nat:
  match k:
    case Raw{}: 4n
    case Index{}: 6n
    case Mutation{}: 8n

def operand(i: Nat, k: Nat, tail: W.Code) -> W.Code:
  ops([W.Get{i},W.Const64{k},W.Wrap64{},W.Shl32{}],tail)

def final(tail: W.Code) -> W.Code:
  W.Step{W.Or32{},W.Step{W.Set{15n},tail}}

def third(tail: W.Code) -> W.Code:
  operand(18n,amount(Mutation{}),W.Step{W.Or32{},final(tail)})

def pair_of_shifts(tail: W.Code) -> W.Code:
  W.Step{W.Get{15n},operand(16n,4n,operand(17n,6n,W.Step{W.Or32{},tail}))}

def shifts(tail: W.Code) -> W.Code:
  pair_of_shifts(third(tail))

def three(ls: W.Locals, r: Nat, i: Nat, t: Nat, a: Nat, b: Nat, d: Nat) -> W.Locals:
  assigned(assigned(assigned(ls,Raw{},r,a),Index{},i,b),Mutation{},t,d)

def shifted(x: Nat, n: Nat) -> Nat:
  B.low(32n,B.shift(B.low(5n,n),B.low(32n,x)))

def masks(v: Nat, a: Nat, b: Nat, d: Nat) -> Acc:
  Full{packed(v,packed(packed(shifted(a,4n),shifted(b,6n)),shifted(d,amount(Mutation{}))))}

def merged(v: S.Value, x: S.Value, y: S.Value, z: S.Value) -> S.Value:
  P.combine(v,P.combine(P.combine(P.shift(x,4n),P.shift(y,6n)),P.shift(z,8n)))

def data(ls: W.Locals, s: W.Stack) -> W.Flow:
  W.Run{ls,s,W.Plain{W.Saved{}}}

def full(x: Nat, s: W.Stack) -> W.Stack:
  W.Push{W.Full32{x},s}

def after_operand(k: Nat, tail: W.Code, ls: W.Locals, s: W.Stack, x: W.Slot, m: Nat) -> S.Value:
  resume(ops([W.Const64{k},W.Wrap64{},W.Shl32{}],tail),W.push(x,ls,s,W.Plain{W.Saved{}}),m)

def stack(+first: Bool, v: Nat, x: Nat) -> W.Stack:
  match first:
    case True{}: W.Push{W.Small{v},W.EmptyStack{}}
    case False{}: full(x,W.Push{W.Small{v},W.EmptyStack{}})

def reading(+i: Nat, +k: Nat, +tail: W.Code, +ls: W.Locals, +first: Bool, +v: Nat, +x: Nat, +m: Nat) ->
  {resume(operand(i,k,tail),data(ls,stack(first,v,x)),m) ==
   after_operand(k,tail,ls,stack(first,v,x),W.get(ls,i),m) : S.Value}:
  match first:
    case True{}: {==}
    case False{}: {==}

# The comparison rules also accept offsets with a second operand.
# Split the untouched stack so the machine can select the constant
# and shift steps in both cases.
def consume(+by: Counter, +tail: W.Code, +ls: W.Locals, +s: W.Stack, +x: Nat, +m: Nat) ->
  {after_operand(amount(by),tail,ls,s,W.Offset{x},m) ==
   resume(tail,data(ls,full(shifted(x,amount(by)),s)),m) : S.Value}:
  match by s:
    case Raw{} W.EmptyStack{}: {==}
    case Raw{} W.Push{_,_}: {==}
    case Index{} W.EmptyStack{}: {==}
    case Index{} W.Push{_,_}: {==}
    case Mutation{} W.EmptyStack{}: {==}
    case Mutation{} W.Push{_,_}: {==}

def take(+i: Nat, +by: Counter, +tail: W.Code, +ls: W.Locals, +first: Bool, +v: Nat, +prev: Nat, +x: Nat, +m: Nat,
         -out: S.Value, ok: {W.get(ls,i) == W.Offset{x} : W.Slot},
         next: {resume(tail,data(ls,full(shifted(x,amount(by)),stack(first,v,prev))),m) == out : S.Value}) ->
  {resume(operand(i,amount(by),tail),data(ls,stack(first,v,prev)),m) == out : S.Value}:
  +k = amount(by)
  +s = stack(first,v,prev)
  %Equal.sym(S.Value,resume(operand(i,k,tail),data(ls,s),m),after_operand(k,tail,ls,s,W.get(ls,i),m),
             reading(i,k,tail,ls,first,v,prev,m)) : {_ == out : S.Value}
  %Equal.sym(W.Slot,W.get(ls,i),W.Offset{x},ok) : {after_operand(k,tail,ls,s,_,m) == out : S.Value}
  %Equal.sym(S.Value,after_operand(k,tail,ls,s,W.Offset{x},m),resume(tail,data(ls,full(shifted(x,k),s)),m),
    consume(by,tail,ls,s,x,m)) : {_ == out : S.Value}
  next

def join(+tail: W.Code, +ls: W.Locals, +s: W.Stack, +a: Nat, +b: Nat, +m: Nat, -out: S.Value,
         next: {resume(tail,data(ls,full(packed(a,b),s)),m) == out : S.Value}) ->
  {resume(W.Step{W.Or32{},tail},data(ls,full(b,full(a,s))),m) == out : S.Value}:
  next

def publish(+tail: W.Code, +ls: W.Locals, +v: Nat, +x: Nat, +m: Nat) ->
  {resume(final(tail),data(ls,full(x,W.Push{W.Small{v},W.EmptyStack{}})),m) ==
   phase(tail,current(ls,Full{packed(v,x)}),m) : S.Value}:
  {==}

def prefetch(+code: W.Code, +ls: W.Locals, +v: Nat, +m: Nat, -out: S.Value,
             entry: {W.get(ls,15n) == W.Small{v} : W.Slot},
             next: {resume(code,data(ls,stack(True{},v,0n)),m) == out : S.Value}) ->
  {phase(W.Step{W.Get{15n},code},ls,m) == out : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,15n),W.Small{v},entry) : {resume(code,push(ls,_),m) == out : S.Value}
  next

def first_two(+ls: W.Locals, +v: Nat, +a: Nat, +b: Nat, +tail: W.Code, +m: Nat,
              word: {W.get(ls,15n) == W.Small{v} : W.Slot},
              first: {W.get(ls,16n) == W.Offset{a} : W.Slot},
              second: {W.get(ls,17n) == W.Offset{b} : W.Slot}) ->
  {phase(pair_of_shifts(tail),ls,m) ==
   resume(tail,data(ls,stack(False{},v,packed(shifted(a,4n),shifted(b,6n)))),m) : S.Value}:
  +x = shifted(a,4n)
  +y = shifted(b,6n)
  +s = stack(True{},v,0n)
  +out = resume(tail,data(ls,full(packed(x,y),s)),m)
  +join_code : W.Code = W.Step{W.Or32{},tail}
  +two = operand(17n,6n,join_code)
  prefetch(operand(16n,4n,two),ls,v,m,out,word,
  take(16n,Raw{},two,ls,True{},v,0n,a,m,out,first,
  take(17n,Index{},join_code,ls,False{},v,x,b,m,out,second,
  join(tail,ls,s,x,y,m,out,{==}))))

def last_pair(+ls: W.Locals, +v: Nat, +both: Nat, +z: Nat, +tail: W.Code, +m: Nat) ->
  {resume(W.Step{W.Or32{},final(tail)},data(ls,full(z,stack(False{},v,both))),m) ==
   phase(tail,current(ls,Full{packed(v,packed(both,z))}),m) : S.Value}:
  join(final(tail),ls,W.Push{W.Small{v},W.EmptyStack{}},both,z,m,
       phase(tail,current(ls,Full{packed(v,packed(both,z))}),m),
       publish(tail,ls,v,packed(both,z),m))

def last_one(+ls: W.Locals, +v: Nat, +both: Nat, +d: Nat, +tail: W.Code, +m: Nat,
             last: {W.get(ls,18n) == W.Offset{d} : W.Slot}) ->
  {resume(operand(18n,amount(Mutation{}),W.Step{W.Or32{},final(tail)}),data(ls,stack(False{},v,both)),m) ==
   phase(tail,current(ls,Full{packed(v,packed(both,shifted(d,amount(Mutation{}))))}),m) : S.Value}:
  take(18n,Mutation{},W.Step{W.Or32{},final(tail)},ls,False{},v,both,d,m,
       phase(tail,current(ls,Full{packed(v,packed(both,shifted(d,amount(Mutation{}))))}),m),
       last,last_pair(ls,v,both,shifted(d,amount(Mutation{})),tail,m))

def execute_shifts(+ls: W.Locals, +v: Nat, +r: Nat, +i: Nat, +t: Nat, +a: Nat, +b: Nat, +d: Nat,
                   +tail: W.Code, +m: Nat) ->
  {phase(shifts(tail),three(current(ls,Byte{v}),r,i,t,a,b,d),m) ==
   phase(tail,current(three(current(ls,Byte{v}),r,i,t,a,b,d),masks(v,a,b,d)),m) : S.Value}:
  +old = three(current(ls,Byte{v}),r,i,t,a,b,d)
  +both = packed(shifted(a,4n),shifted(b,6n))
  +rest = operand(18n,amount(Mutation{}),W.Step{W.Or32{},final(tail)})
  +out : Acc = Full{packed(v,packed(both,shifted(d,amount(Mutation{}))))}
  Equal.trans(S.Value,phase(pair_of_shifts(rest),old,m),resume(rest,data(old,stack(False{},v,both)),m),
    phase(tail,current(old,out),m),
    first_two(old,v,a,b,rest,m,{==},{==},{==}),
    last_one(old,v,both,d,tail,m,{==}))

def pair_value(+a: Nat, +b: Nat, +x: S.Value, +y: S.Value,
               px: {x == S.word(a) : S.Value}, py: {y == S.word(b) : S.Value}) ->
  {P.combine(x,y) == S.word(packed(a,b)) : S.Value}:
  +goal = S.word(packed(a,b))
  %Equal.sym(S.Value,x,S.word(a),px) : {P.combine(_,y) == goal : S.Value}
  %Equal.sym(S.Value,y,S.word(b),py) : {P.combine(S.word(a),_) == goal : S.Value}
  {==}

def merged_value(+v: Nat, +a: Nat, +b: Nat, +d: Nat) ->
  {merged(S.word(v),small(a),small(b),small(d)) == val(masks(v,a,b,d)) : S.Value}:
  +x = P.shift(small(a),4n)
  +y = P.shift(small(b),6n)
  +z = P.shift(small(d),8n)
  +p = shifted(a,4n)
  +q = shifted(b,6n)
  +r = shifted(d,amount(Mutation{}))
  pair_value(v,packed(packed(p,q),r),S.word(v),P.combine(P.combine(x,y),z),{==},
    pair_value(packed(p,q),r,P.combine(x,y),z,pair_value(p,q,x,y,{==},{==}),{==}))

def merge(+ls: W.Locals, +v: Nat, +r: Nat, +i: Nat, +t: Nat, +a: Nat, +b: Nat, +d: Nat,
          +xs: List<&2,Assignment>, +m: Nat, +c: Inputs, ok: Ready(ls,c)) ->
  {phase(shifts(program(xs)),three(current(ls,Byte{v}),r,i,t,a,b,d),m) ==
   S.bind(merged(S.word(v),small(a),small(b),small(d)),+x => assign(xs,c,x)) : S.Value}:
  +old = three(current(ls,Byte{v}),r,i,t,a,b,d)
  +computed = masks(v,a,b,d)
  +target = phase(program(xs),current(old,computed),m)
  +start = phase(shifts(program(xs)),old,m)
  %Equal.sym(S.Value,start,target,execute_shifts(ls,v,r,i,t,a,b,d,program(xs),m)) :
    {_ == S.bind(merged(S.word(v),small(a),small(b),small(d)),+x => assign(xs,c,x)) : S.Value}
  %Equal.sym(S.Value,merged(S.word(v),small(a),small(b),small(d)),val(computed),merged_value(v,a,b,d)) :
    {target == S.bind(_,+x => assign(xs,c,x)) : S.Value}
  assignments(xs,c,old,computed,m,ok)
