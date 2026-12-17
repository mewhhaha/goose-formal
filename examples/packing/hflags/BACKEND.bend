import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./MaskMachine.bend as M
import ./MaskPacking.bend as P
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The optimized body reads six scalar fields of a 43-byte record.
type Demand is Data:
  Demand{ptr: Nat, pool: Bool, slice: Bool, formats: Nat, raw: Nat, indexes: Nat, mutations: Nat}

def demand(d: Demand) -> W.Slot:
  match d:
    case Demand{p,a,b,f,r,i,t}:
      W.Record{p,0n,W.Cell{0n,W.Flag{a},W.Cell{1n,W.Flag{b},W.Cell{3n,W.Long{f},
        W.Cell{11n,W.Long{r},W.Cell{27n,W.Long{i},W.Cell{35n,W.Long{t},W.Unknown{}}}}}}}}

def count(k: M.Counter, d: Demand) -> Nat:
  match k d:
    case M.Raw{} Demand{_,_,_,_,r,_,_}: r
    case M.Index{} Demand{_,_,_,_,_,i,_}: i
    case M.Mutation{} Demand{_,_,_,_,_,_,t}: t

def context(d: Demand, +s: M.Inputs) -> M.Inputs:
  M.Inputs{demand(d),M.enabled(M.Region{},s),M.enabled(M.Headers{},s),M.enabled(M.Reusable{},s),
           M.enabled(M.Value{},s),M.enabled(M.Address{},s),M.enabled(M.Prior{},s)}

def high() -> List<&2,M.Assignment>:
  [M.When{M.Headers{},M.Two{W.Groups{0n,8n}}},
   M.When{M.Region{},M.Two{W.Groups{0n,16n}}},
   M.When{M.Value{},M.Two{W.Groups{0n,32n}}},
   M.When{M.Address{},M.Many{[0n,64n]}},
   M.When{M.Prior{},M.Many{[0n,0n,1n]}},
   M.When{M.Reusable{},M.Many{[0n,0n,2n]}}]

def resolve(size: Nat, tail: W.Code) -> W.Code:
  W.Step{W.Small32{size},W.Call{W.Groups{125n,23n},2n,T.callee3069(),tail}}

def read64(offset: Nat, tail: W.Code) -> W.Code:
  resolve(43n,M.ops([W.Small32{offset},W.Add32{}],
    resolve(8n,resolve(8n,W.Step{W.Load64{},tail}))))

def limit(+k: M.Counter, tail: W.Code) -> W.Code:
  read64(M.offset(k),W.Step{W.Set{M.input(k)},M.minimum(k,tail)})

def read_count(k: M.Counter, tail: W.Code) -> W.Code:
  M.ops([W.Const64{2n},W.Drop{},W.Get{0n}],limit(k,tail))

def load(+k: M.Counter, +tail: W.Code, +d: Demand, +ls: W.Locals, +m: Nat) ->
  {M.resume(limit(k,tail),M.push(ls,demand(d)),m) ==
   M.phase(M.minimum(k,tail),W.SetAt{M.input(k),W.Long{count(k,d)},ls},m) : S.Value}:
  match k d:
    case M.Raw{} Demand{_,_,_,_,_,_,_}: {==}
    case M.Index{} Demand{_,_,_,_,_,_,_}: {==}
    case M.Mutation{} Demand{_,_,_,_,_,_,_}: {==}

def loaded(+k: M.Counter, +tail: W.Code, +d: Demand, +ls: W.Locals, +m: Nat, +s: M.Inputs,
           ok: M.Ready(ls,context(d,s))) ->
  {M.phase(read_count(k,tail),ls,m) ==
   M.phase(M.minimum(k,tail),W.SetAt{M.input(k),W.Long{count(k,d)},ls},m) : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,0n),demand(d),M.argument(ls,context(d,s),ok)) :
    {M.resume(limit(k,tail),M.push(ls,_),m) ==
     M.phase(M.minimum(k,tail),W.SetAt{M.input(k),W.Long{count(k,d)},ls},m) : S.Value}
  load(k,tail,d,ls,m)

def clamped(+k: M.Counter, +tail: W.Code, +d: Demand, +ls: W.Locals, +m: Nat, +s: M.Inputs,
            -next: @+v:S.Value -> S.Value, ok: M.Ready(ls,context(d,s)),
            ge: M.Ready(ls,context(d,s)) ->
                {M.phase(tail,M.assigned(ls,k,count(k,d),2n),m) == next(M.small(2n)) : S.Value},
            lt: M.Ready(ls,context(d,s)) ->
                {M.phase(tail,M.assigned(ls,k,count(k,d),count(k,d)),m) == next(M.small(count(k,d))) : S.Value}) ->
  {M.phase(read_count(k,tail),ls,m) == S.bind(M.cap(count(k,d)),next) : S.Value}:
  +x = count(k,d)
  +op = M.phase(read_count(k,tail),ls,m)
  +mid = M.phase(M.minimum(k,tail),W.SetAt{M.input(k),W.Long{x},ls},m)
  M.branches({op == S.bind(M.cap(x),next) : S.Value},ls,context(d,s),ok,p => q => r =>
    Equal.trans(S.Value,op,mid,S.bind(M.cap(x),next),loaded(k,tail,d,ls,m,s,p),
      M.choice(k,tail,ls,x,m,next,ge(q),lt(r))))

def emit(c: M.Inputs, v: S.Value, x: S.Value, y: S.Value, z: S.Value) -> S.Value:
  S.bind(M.merged(v,x,y,z),+a => M.assign(high(),c,a))

def bit_code() -> W.Code:
  M.shifts(M.program(high()))

def mutation_code() -> W.Code:
  read_count(M.Mutation{},bit_code())

def index_code() -> W.Code:
  read_count(M.Index{},mutation_code())

def raw(+d: Demand) -> Nat:
  count(M.Raw{},d)

def indexes(+d: Demand) -> Nat:
  count(M.Index{},d)

def mutations(+d: Demand) -> Nat:
  count(M.Mutation{},d)

def after_second(c: M.Inputs, d: Demand, v: S.Value, x: S.Value, y: S.Value) -> S.Value:
  S.bind(M.cap(mutations(d)),+z => emit(c,v,x,y,z))

def after_first(c: M.Inputs, +d: Demand, v: S.Value, x: S.Value) -> S.Value:
  S.bind(M.cap(indexes(d)),+y => after_second(c,d,v,x,y))

def counts(c: M.Inputs, +d: Demand, v: S.Value) -> S.Value:
  S.bind(M.cap(raw(d)),+x => after_first(c,d,v,x))

def one(ls: W.Locals, d: Demand, v: Nat, a: Nat) -> W.Locals:
  M.assigned(M.current(ls,M.Byte{v}),M.Raw{},raw(d),a)

def two(ls: W.Locals, +d: Demand, v: Nat, a: Nat, b: Nat) -> W.Locals:
  M.assigned(one(ls,d,v,a),M.Index{},indexes(d),b)

def inline(+code: W.Code, +other: W.Code, +ls: W.Locals, +rs: W.Locals, +m: Nat, -out: S.Value,
           same: {code == other : W.Code}, eq: {ls == rs : W.Locals}, ok: {M.phase(other,rs,m) == out : S.Value}) ->
  {M.phase(code,ls,m) == out : S.Value}:
  %Equal.sym(W.Code,code,other,same) : {M.phase(_,ls,m) == out : S.Value}
  %Equal.sym(W.Locals,ls,rs,eq) : {M.phase(other,_,m) == out : S.Value}
  ok

def emit_three(+ls: W.Locals, +d: Demand, +v: Nat, +a: Nat, +b: Nat, +q: Nat, +m: Nat, +s: M.Inputs,
               ok: M.Ready(ls,context(d,s))) ->
  {M.phase(bit_code(),M.assigned(two(ls,d,v,a,b),M.Mutation{},count(M.Mutation{},d),q),m) ==
   emit(context(d,s),S.word(v),M.small(a),M.small(b),M.small(q)) : S.Value}:
  +c = context(d,s)
  +r = raw(d)
  +i = indexes(d)
  +t = mutations(d)
  inline(bit_code(),M.shifts(M.program(high())),M.assigned(two(ls,d,v,a,b),M.Mutation{},count(M.Mutation{},d),q),
    M.three(M.current(ls,M.Byte{v}),r,i,t,a,b,q),m,emit(c,S.word(v),M.small(a),M.small(b),M.small(q)),{==},{==},
    M.merge(ls,v,r,i,t,a,b,q,high(),m,c,ok))

def last(+ls: W.Locals, +d: Demand, +v: Nat, +a: Nat, +b: Nat, +m: Nat, +s: M.Inputs,
         ok: M.Ready(ls,context(d,s))) ->
  {M.phase(mutation_code(),M.assigned(one(ls,d,v,a),M.Index{},count(M.Index{},d),b),m) ==
   after_second(context(d,s),d,S.word(v),M.small(a),M.small(b)) : S.Value}:
  +c = context(d,s)
  inline(mutation_code(),read_count(M.Mutation{},bit_code()),M.assigned(one(ls,d,v,a),M.Index{},count(M.Index{},d),b),
    two(ls,d,v,a,b),m,after_second(c,d,S.word(v),M.small(a),M.small(b)),{==},{==},
    clamped(M.Mutation{},bit_code(),d,two(ls,d,v,a,b),m,s,
      +z => emit(c,S.word(v),M.small(a),M.small(b),z),ok,
      p => emit_three(ls,d,v,a,b,2n,m,s,p),
      p => emit_three(ls,d,v,a,b,count(M.Mutation{},d),m,s,p)))

def second(+ls: W.Locals, +d: Demand, +v: Nat, +a: Nat, +m: Nat, +s: M.Inputs,
           ok: M.Ready(ls,context(d,s))) ->
  {M.phase(index_code(),M.assigned(M.current(ls,M.Byte{v}),M.Raw{},count(M.Raw{},d),a),m) == after_first(context(d,s),d,S.word(v),M.small(a)) : S.Value}:
  inline(index_code(),read_count(M.Index{},mutation_code()),M.assigned(M.current(ls,M.Byte{v}),M.Raw{},count(M.Raw{},d),a),
    one(ls,d,v,a),m,after_first(context(d,s),d,S.word(v),M.small(a)),{==},{==},
    clamped(M.Index{},mutation_code(),d,one(ls,d,v,a),m,s,
      +y => after_second(context(d,s),d,S.word(v),M.small(a),y),ok,
      p => last(ls,d,v,a,2n,m,s,p),p => last(ls,d,v,a,count(M.Index{},d),m,s,p)))

def first(+ls: W.Locals, +d: Demand, +v: Nat, +m: Nat, +s: M.Inputs,
          ok: M.Ready(ls,context(d,s))) ->
  {M.phase(read_count(M.Raw{},index_code()),M.current(ls,M.Byte{v}),m) == counts(context(d,s),d,S.word(v)) : S.Value}:
  clamped(M.Raw{},index_code(),d,M.current(ls,M.Byte{v}),m,s,
    +x => after_first(context(d,s),d,S.word(v),x),ok,
    p => second(ls,d,v,2n,m,s,p),p => second(ls,d,v,count(M.Raw{},d),m,s,p))

# Four predicates are evaluated by reading the record. The compiler
# resolves the record and then resolves each field twice before loading.
type Low is Data:
  Pool{}
  Slice{}
  Format0{}
  Format1{}

def mask(k: Low) -> Nat:
  match k:
    case Pool{}: 1n
    case Slice{}: 2n
    case Format0{}: 4n
    case Format1{}: 8n

def active(k: Low, d: Demand) -> Bool:
  match k d:
    case Pool{} Demand{_,p,_,_,_,_,_}: p
    case Slice{} Demand{_,_,s,_,_,_,_}: s
    case Format0{} Demand{_,_,_,f,_,_,_}: Nat.is_ne(B.masked(64n,f,1n),0n)
    case Format1{} Demand{_,_,_,f,_,_,_}: Nat.is_ne(B.masked(64n,f,2n),0n)

def boolean(y: Nat) -> W.Code:
  resolve(1n,resolve(1n,M.ops([W.Load8{},W.Eqz32{},W.BrIf{0n}],M.update(M.Small{y}))))

def format(bit: Nat, y: Nat) -> W.Code:
  read64(3n,M.ops([W.Const64{bit},W.And64{},W.Const64{0n},W.Eq64{},W.BrIf{0n}],M.update(M.Small{y})))

def body(k: Low) -> W.Code:
  match k:
    case Pool{}: resolve(43n,boolean(1n))
    case Slice{}: resolve(43n,M.ops([W.Small32{1n},W.Add32{}],boolean(2n)))
    case Format0{}: format(1n,4n)
    case Format1{}: format(2n,8n)

def resolved(f: W.Flow) -> W.Flow:
  W.Fork{True{},f,W.Trap{}}

def fork(b: Bool, +ls: W.Locals, y: Nat, m: Nat) -> W.Flow:
  W.Fork{b,M.run(ls),W.leave(W.exec(M.update(M.Small{y}),M.run(ls),m))}

def opposite(+b: Bool, +ls: W.Locals, +y: Nat, +m: Nat) ->
  {resolved(resolved(resolved(fork(b,ls,y,m)))) ==
   resolved(resolved(resolved(fork(Bool.not(Bool.not(b)),ls,y,m)))) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def guard(+k: Low, +d: Demand, +ls: W.Locals, +m: Nat) ->
  {W.leave(W.exec(body(k),M.push(ls,demand(d)),m)) ==
   resolved(resolved(resolved(fork(Bool.not(active(k,d)),ls,mask(k),m)))) : W.Flow}:
  match k d:
    case Pool{} Demand{_,_,_,_,_,_,_}: {==}
    case Slice{} Demand{_,_,_,_,_,_,_}: {==}
    case Format0{} Demand{_,_,_,+f,_,_,_}: opposite(Nat.is_eq(B.masked(64n,f,1n),0n),ls,4n,m)
    case Format1{} Demand{_,_,_,+f,_,_,_}: opposite(Nat.is_eq(B.masked(64n,f,2n),0n),ls,8n,m)

def clear(+tail: W.Code, +f: W.Flow, +m: Nat) ->
  {M.resume(tail,resolved(f),m) == M.resume(tail,f,m) : S.Value}:
  M.split(tail,True{},f,W.Trap{},m)

def reads(+tail: W.Code, +k: Low, +d: Demand, +ls: W.Locals, +m: Nat) ->
  {M.resume(tail,W.leave(W.exec(body(k),M.push(ls,demand(d)),m)),m) ==
   M.resume(tail,fork(Bool.not(active(k,d)),ls,mask(k),m),m) : S.Value}:
  +f = fork(Bool.not(active(k,d)),ls,mask(k),m)
  %Equal.sym(W.Flow,W.leave(W.exec(body(k),M.push(ls,demand(d)),m)),resolved(resolved(resolved(f))),guard(k,d,ls,m)) :
    {M.resume(tail,_,m) == M.resume(tail,f,m) : S.Value}
  Equal.trans(S.Value,M.resume(tail,resolved(resolved(resolved(f))),m),M.resume(tail,resolved(resolved(f)),m),
    M.resume(tail,f,m),clear(tail,resolved(resolved(f)),m),
    Equal.trans(S.Value,M.resume(tail,resolved(resolved(f)),m),M.resume(tail,resolved(f),m),
      M.resume(tail,f,m),clear(tail,resolved(f),m),clear(tail,f,m)))

def low(+k: Low, +tail: W.Code, +d: Demand, +v: Nat, +ls: W.Locals, +m: Nat, +s: M.Inputs,
        -next: @+v:S.Value -> S.Value, ok: M.Ready(ls,context(d,s)),
        skip: {M.phase(tail,M.current(ls,M.Byte{v}),m) == next(S.word(v)) : S.Value},
        write: {M.phase(tail,M.current(M.current(ls,M.Byte{v}),M.Byte{M.packed(v,mask(k))}),m) ==
                next(S.word(M.packed(v,mask(k)))) : S.Value}) ->
  {M.phase(W.Block{W.Step{W.Get{0n},body(k)},tail},M.current(ls,M.Byte{v}),m) ==
   S.bind(P.mark(S.word(v),active(k,d),S.word(mask(k))),next) : S.Value}:
  +old = M.current(ls,M.Byte{v})
  %Equal.sym(W.Slot,W.get(old,0n),demand(d),M.argument(old,context(d,s),ok)) :
    {M.resume(tail,W.leave(W.exec(body(k),M.push(old,_),m)),m) == S.bind(P.mark(S.word(v),active(k,d),S.word(mask(k))),next) : S.Value}
  Equal.trans(S.Value,M.resume(tail,W.leave(W.exec(body(k),M.push(old,demand(d)),m)),m),
    M.resume(tail,fork(Bool.not(active(k,d)),old,mask(k),m),m),S.bind(P.mark(S.word(v),active(k,d),S.word(mask(k))),next),reads(tail,k,d,old,m),
    M.paths(active(k,d),ls,M.Byte{v},M.Small{mask(k)},tail,m,next,skip,write))

def blocks(xs: List<&2,Low>) -> W.Code:
  match xs:
    case Nil{}: read_count(M.Raw{},index_code())
    case k <> more: W.Block{W.Step{W.Get{0n},body(k)},blocks(more)}

def apply(xs: List<&2,Low>, +d: Demand, c: M.Inputs, v: S.Value) -> S.Value:
  match xs:
    case Nil{}: counts(c,d,v)
    case +k <> more: S.bind(P.mark(v,active(k,d),S.word(mask(k))),+y => apply(more,d,c,y))

law execute:
  for +xs: List<&2,Low>
  for +d: Demand
  for +v: Nat
  for +ls: W.Locals
  for +s: M.Inputs
  for +m: Nat
  for ok: M.Ready(ls,context(d,s))
  {M.phase(blocks(xs),M.current(ls,M.Byte{v}),m) == apply(xs,d,context(d,s),S.word(v)) : S.Value}

def execute(xs,d,v,ls,s,m,ok):
  match xs:
    case Nil{}: first(ls,d,v,m,s,ok)
    case +k <> +more:
      +tail = blocks(more)
      +c = context(d,s)
      +old = M.current(ls,M.Byte{v})
      M.branches({M.phase(W.Block{W.Step{W.Get{0n},body(k)},tail},old,m) ==
                  S.bind(P.mark(S.word(v),active(k,d),S.word(mask(k))),+y => apply(more,d,c,y)) : S.Value},
        ls,c,ok,p => q => r =>
          low(k,tail,d,v,ls,m,s,+y => apply(more,d,c,y),p,
            execute(more,d,v,ls,s,m,q),execute(more,d,M.packed(v,mask(k)),old,s,m,r)))


def initial(d: Demand, s: M.Inputs) -> W.Locals:
  match s:
    case M.Inputs{_,r,h,u,v,a,p}:
      W.SetAt{6n,W.Flag{p},W.SetAt{5n,W.Flag{a},W.SetAt{4n,W.Flag{v},
        W.SetAt{3n,W.Flag{u},W.SetAt{2n,W.Flag{h},W.SetAt{1n,W.Flag{r},
        W.SetAt{0n,demand(d),W.BaseLocals{}}}}}}}}

def initialized(d: Demand, +s: M.Inputs) -> W.Locals:
  W.SetAt{14n,W.Flag{M.enabled(M.Prior{},s)},W.SetAt{13n,W.Flag{M.enabled(M.Address{},s)},
    W.SetAt{12n,W.Flag{M.enabled(M.Value{},s)},W.SetAt{11n,W.Flag{M.enabled(M.Reusable{},s)},
    W.SetAt{10n,W.Flag{M.enabled(M.Headers{},s)},W.SetAt{9n,W.Flag{M.enabled(M.Region{},s)},
    W.SetAt{8n,W.Saved{},initial(d,s)}}}}}}}

def wrap(tail: W.Code) -> W.Code:
  M.ops([W.ReadSP{},W.Set{8n}],W.Block{M.ops([
    W.Get{1n},W.Mask32{},W.And32{},W.Set{9n},
    W.Get{2n},W.Mask32{},W.And32{},W.Set{10n},
    W.Get{3n},W.Mask32{},W.And32{},W.Set{11n},
    W.Get{4n},W.Mask32{},W.And32{},W.Set{12n},
    W.Get{5n},W.Mask32{},W.And32{},W.Set{13n},
    W.Get{6n},W.Mask32{},W.And32{},W.Set{14n},
    W.Small32{0n},W.Set{15n}],tail),
    M.ops([W.Get{8n},W.WriteSP{},W.Get{7n}],W.End{})})

def prologue(+tail: W.Code, +d: Demand, +s: M.Inputs, +m: Nat) ->
  {W.run(wrap(tail),initial(d,s),m) == M.phase(tail,M.current(initialized(d,s),M.Byte{0n}),m) : S.Value}:
  match d s:
    case Demand{_,_,_,_,_,_,_} M.Inputs{_,_,_,_,_,_,_}: {==}

def all() -> List<&2,Low>:
  [Pool{},Slice{},Format0{},Format1{}]

# Equality here is over the actual linked instructions, including all
# helper bodies, immediates, branch depths and local indices.
def same() -> {T.code() == wrap(blocks(all())) : W.Code}:
  {==}

def ready(+d: Demand, +s: M.Inputs) -> M.Ready(initialized(d,s),context(d,s)):
  match s:
    case M.Inputs{_,_,_,_,_,_,_}: {==}

def packed(+d: Demand, +s: M.Inputs, +m: Nat) ->
  {W.run(T.code(),initial(d,s),m) == apply(all(),d,context(d,s),S.word(0n)) : S.Value}:
  +tail = blocks(all())
  %Equal.sym(W.Code,T.code(),wrap(tail),same()) :
    {W.run(_,initial(d,s),m) == apply(all(),d,context(d,s),S.word(0n)) : S.Value}
  Equal.trans(S.Value,W.run(wrap(tail),initial(d,s),m),M.phase(tail,M.current(initialized(d,s),M.Byte{0n}),m),
    apply(all(),d,context(d,s),S.word(0n)),prologue(tail,d,s,m),execute(all(),d,0n,initialized(d,s),s,m,ready(d,s)))

# Match the wrapping evaluator on every input. Only the field law and
# source safety need nonnegative counters.
def semantics(+pool: Bool, +slice: Bool, +formats: Nat, +raw: Nat, +indexes: Nat, +mutations: Nat,
              +owns: Bool, +maps: Bool, +reusable: Bool, +val: Bool, +addr: Bool, +prior: Bool,
              +record: Nat, +m: Nat) ->
  {apply(all(),Demand{record,pool,slice,formats,raw,indexes,mutations},
    context(Demand{record,pool,slice,formats,raw,indexes,mutations},M.Inputs{W.Unknown{},owns,maps,reusable,val,addr,prior}),S.word(0n)) ==
   G.eval(C.tree(), C.inputs(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior), S.Modulo{m}) : S.Value}:
  {==}

def T.execution(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior,record,m):
  +pool = pool
  +slice = slice
  +formats = formats
  +raw = raw
  +indexes = indexes
  +mutations = mutations
  +owns = owns
  +maps = maps
  +reusable = reusable
  +val = val
  +addr = addr
  +prior = prior
  +record = record
  +m = m
  +d : Demand = Demand{record,pool,slice,formats,raw,indexes,mutations}
  +s : M.Inputs = M.Inputs{W.Unknown{},owns,maps,reusable,val,addr,prior}
  +start = T.inputs(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior,record)
  +out = G.eval(C.tree(),C.inputs(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior),S.Modulo{m})
  %Equal.sym(W.Locals,start,initial(d,s),{==}) :
    {W.run(T.code(),_,m) == out : S.Value}
  Equal.trans(S.Value,W.run(T.code(),initial(d,s),m),apply(all(),d,context(d,s),S.word(0n)),out,
    packed(d,s,m),semantics(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior,record,m))
