import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Target.bend as T
import ./Iteration.bend as I
import ./RowRange.bend as D
import ./RowMemory.bend as Mem
import ./Backedge.bend as Edge
import ./CallResult.bend as Out
import ./RowFlow.bend as Flow
import ./NumericRange.bend as NR

# The optimized loop retains the alias row in local 8 across reads
# of the candidate count. The local holding first becomes the limit.
# A caller can observe other tables of the program as well.
type Site is Data:
  Alone{record: Nat, data: Nat, header: Nat}
  Among{record: Nat, data: Nat, header: Nat, nodes: W.Slot, rest: W.Slot}

def columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Word{},
    W.Column{40n,5n,W.Word{},W.Column{80n,10n,W.Word{},W.Unknown{}}}}}

def types(+xs: List<&2,List<&2,Nat>>,site: Site) -> W.Slot:
  match site:
    case Alone{r,p,h}: W.Rows{p,180n,columns(),xs}
    case Among{r,p,h,a,b}: W.Rows{p,180n,columns(),xs}

def view(+xs: List<&2,List<&2,Nat>>,+site: Site) -> W.Slot:
  match site:
    case Alone{+r,+p,+h}: W.Header{h,types(xs,Alone{r,p,h})}
    case Among{+r,+p,+h,+a,+b}: W.Header{h,types(xs,Among{r,p,h,a,b})}

def program(+xs: List<&2,List<&2,Nat>>,+site: Site) -> W.Slot:
  match site:
    case Alone{+r,+p,+h}: W.Record{r,0n,W.Cell{20n,view(xs,Alone{r,p,h}),W.Unknown{}}}
    case Among{+r,+p,+h,+a,+b}: W.Record{r,0n,W.Cell{16n,a,W.Cell{20n,view(xs,Among{r,p,h,a,b}),b}}}

def limit(first: Nat) -> Nat:
  S.sum(64n,first,4n)

def ready(+xs: List<&2,List<&2,Nat>>,+site: Site,+id: Nat,first: Nat,i: Nat,+ls: W.Locals) -> W.Locals:
  at = Mem.address(types(xs,site),id)
  W.SetAt{8n,at,W.SetAt{7n,W.Saved{},W.SetAt{6n,W.get(ls,6n),
        W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Long{i},W.SetAt{3n,W.Long{limit(first)},
        W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{id},W.SetAt{0n,program(xs,site),ls}}}}}}}}}

def advance(+xs: List<&2,List<&2,Nat>>,+site: Site,+i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{D.next(i)},W.SetAt{6n,types(xs,site),W.SetAt{9n,view(xs,site),
        W.SetAt{5n,W.Long{i},ls}}}}

# Skip the alias resolver, whose body is a block, callees without a loop
# and nested calls.
def query(body: W.Code) -> W.Code:
  match body:
    case W.Step{+op,+tail}: Bool.pick(W.Code,W.looping(tail),W.Step{op,tail},W.End{})
    case _: W.End{}

def callee(code: W.Code) -> W.Code:
  match code:
    case W.End{}: W.End{}
    case W.Step{_,tail}: callee(tail)
    case W.Call{_,_,body,tail}: Edge.found(query(body),callee(tail))
    case W.Block{body,tail}: Edge.found(callee(body),callee(tail))
    case W.Loop{body,tail}: Edge.found(callee(body),callee(tail))
    case W.IfElse{yes,no,tail}: Edge.found(callee(yes),Edge.found(callee(no),callee(tail)))
    case W.If32{yes,no,tail}: Edge.found(callee(yes),Edge.found(callee(no),callee(tail)))
    case W.If64{yes,no,tail}: Edge.found(callee(yes),Edge.found(callee(no),callee(tail)))
    case W.IfVoid{yes,tail}: Edge.found(callee(yes),callee(tail))

# The query either is the whole program or a call in a caller.
# In a caller, resume only after an exact scalar return.
def ops() -> W.Code:
  Edge.found(Edge.body(T.code()),Edge.body(callee(T.code())))

def observe(call: Bool,f: W.Flow) -> S.Value:
  match call:
    case True{}: Out.exact(f)
    case False{}: W.observe(f)

def finish(call: Bool,+total: Nat,f: W.Flow,+m: Nat) -> S.Value:
  miss = W.limited(Flow.miss(2n,W.Get{1n}),W.leave(f),m,total)
  exit : W.Code = W.Step{W.Get{7n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  observe(call,W.limited(exit,W.leave(miss),m,total))

def attempt(+call: Bool,k: Nat,+xs: List<&2,List<&2,Nat>>,id: Nat,first: Nat,i: Nat,
            ptrs: Site,ls: W.Locals,+m: Nat) -> S.Value:
  finish(call,1n+S.rows(xs),I.run(k,ops(),ready(xs,ptrs,id,first,i,ls),m),m)

def after(call: Bool,k: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,
          +ptrs: Site,ls: W.Locals,m: Nat) -> S.Value:
  attempt(call,k,xs,id,first,D.next(i),ptrs,advance(xs,ptrs,i,ready(xs,ptrs,id,first,i,ls)),m)

def probes(+order: Cmp,equal: Bool,i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(Bool.not(equal)),tail,S.word(i)),S.Fault{}))

def branch(+xs: List<&2,List<&2,Nat>>,+id: Nat,first: Nat,+i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,limit(first)))),S.word(id),
    probes(Nat.cmp(i,S.rows(xs)),Nat.is_eq(NR.field(xs,i),NR.field(xs,id)),i,tail))

def stop(+call: Bool,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,
         +ptrs: Site,+ls: W.Locals,+m: Nat) ->
  {attempt(call,0n,xs,id,first,i,ptrs,ls,m) == branch(xs,id,first,i,S.Fault{}) : S.Value}:
  match call ptrs:
    case True{} Alone{_,_,_}: {==}
    case True{} Among{_,_,_,_,_}: {==}
    case False{} Alone{_,_,_}: {==}
    case False{} Among{_,_,_,_,_}: {==}

def step(+call: Bool,+k: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,
         +ptrs: Site,+ls: W.Locals,+m: Nat) ->
  {attempt(call,1n+k,xs,id,first,i,ptrs,ls,m) == branch(xs,id,first,i,after(call,k,xs,id,first,i,ptrs,ls,m)) : S.Value}:
  match call ptrs:
    case True{} Alone{_,_,_}: {==}
    case True{} Among{_,_,_,_,_}: {==}
    case False{} Alone{_,_,_}: {==}
    case False{} Among{_,_,_,_,_}: {==}
