import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticPositive.bend as Y
import ./DiagnosticBridge.bend as B
import ./DiagnosticThread.bend as H
import ./Visit.bend as V
import ./Target.bend as T
import ./CallerTarget.bend as C

# The first report is followed by a bare return. The continuation
# after the block contains a different call to the same function.
def send(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.pending_args()),tail)

def decide(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.pending_decide()),send(tail))

def ref(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.pending_ref()),decide(tail))

def array(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.pending_array()),ref(tail))

def function(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.pending_function()),array(tail))

def void(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.pending_void()),function(tail))

def guard(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.pending_sign()),void(tail))

def invoke() -> W.Code:
  W.Call{T.diagnose(),3n,C.code(),T.pending_early()}

def split() ->
  {W.Block{W.Block{guard(invoke()),T.pending_rest()},W.End{}} == T.pending_code() : W.Code}:
  {==}

# The checker, receiver and destination are not required until the
# continuation. Give them independent inputs on the complete prefix.
type Aux is Data:
  Given{checker: W.Slot,receiver: Nat,destination: Nat,later: Nat}

def checker(a: Aux) -> W.Slot:
  match a:
    case Given{c,_,_,_}: c

def receiver(a: Aux) -> Nat:
  match a:
    case Given{_,r,_,_}: r

def destination(a: Aux) -> Nat:
  match a:
    case Given{_,_,d,_}: d

def later(a: Aux) -> Nat:
  match a:
    case Given{_,_,_,q}: q

def unused(+a: Aux,q: Nat) -> W.Locals:
  second : W.Locals = W.ImageAt{80n,9n,3n,later(a),T.pending_later(),W.BaseLocals{}}
  images : W.Locals = W.ImageAt{21n,9n,3n,q,T.pending_text(),second}
  W.SetAt{3n,W.Long{destination(a)},W.SetAt{2n,W.Long{receiver(a)},W.SetAt{1n,checker(a),images}}}

def types(t: H.Table) -> W.Slot:
  match t:
    case H.Table{_,base,xs}: W.Rows{base,180n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}},xs}

def context(+c: N.Context,+t: H.Table) -> N.Context:
  +s = N.site(c)
  fields : W.Slot = W.Cell{20n,H.header(t,types(t)),V.others(s)}
  record : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.pending_text(),1n}
  N.Chain{record,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(c: N.Context,t: H.Table) -> W.Slot:
  B.program(Y.caller(context(c,t)))

def inputs(c: N.Context,t: H.Table,a: Aux,i: Nat,k: Nat,q: Nat) -> W.Locals:
  ls = unused(a,q)
  W.SetAt{5n,W.Long{k},W.SetAt{4n,W.Long{i},W.SetAt{0n,program(c,t),ls}}}

def stack(c: N.Context,t: H.Table,k: Nat,q: Nat) -> W.Stack:
  W.Push{W.Packed{q,59n,T.pending_text()},W.Push{W.Long{k},W.Push{program(c,t),W.EmptyStack{}}}}

# The reporting projection is read-only. Running the same guard
# on the writable table retains the rows carried into the store.
def state(edit: Bool,t: H.Table) -> W.State:
  match edit:
    case True{}: W.Revising{W.Saved{},H.rows(t),0n,W.Unknown{}}
    case False{}: W.Plain{W.Saved{}}

def flag(edit: Bool,t: H.Table,ls: W.Locals,b: Bool) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},state(edit,t)}

def loaded(+t: H.Table,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,types(t),W.SetAt{9n,H.header(t,types(t)),ls}}

def member(t: H.Table,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{i},loaded(t,ls)}

def twice(+t: H.Table,ls: W.Locals) -> W.Locals:
  loaded(t,loaded(t,ls))

def thrice(+t: H.Table,ls: W.Locals) -> W.Locals:
  loaded(t,twice(t,ls))

def fourth(+t: H.Table,i: Nat,was_array: Bool,ls: W.Locals) -> W.Locals:
  +read = thrice(t,ls)
  Bool.pick(W.Locals,was_array,member(t,i,read),read)

def kind(t: H.Table,i: Nat) -> Nat:
  H.field(H.rows(t),i,0n)

def element(t: H.Table,i: Nat) -> Nat:
  H.field(H.rows(t),i,1n)

def start(+edit: Bool,+c: N.Context,+t: H.Table,+a: Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.pending_sign(),W.Run{inputs(c,t,a,i,k,q),W.EmptyStack{},state(edit,t)},m) == flag(edit,t,inputs(c,t,a,i,k,q),H.negative(i)) : W.Flow}:
  {==}

def one(+edit: Bool,+c: N.Context,+t: H.Table,+a: Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.pending_void(),flag(edit,t,inputs(c,t,a,i,k,q),False{}),m) ==
   H.bounded(H.rows(t),i,flag(edit,t,loaded(t,inputs(c,t,a,i,k,q)),Nat.is_eq(kind(t,i),1n))) : W.Flow}:
  match edit t:
    case False{} H.Table{h,d,xs}: {==}
    case True{} H.Table{h,d,xs}: {==}

def two(+edit: Bool,+c: N.Context,+t: H.Table,+a: Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.pending_function(),flag(edit,t,loaded(t,inputs(c,t,a,i,k,q)),False{}),m) ==
   H.bounded(H.rows(t),i,flag(edit,t,twice(t,inputs(c,t,a,i,k,q)),Nat.is_eq(kind(t,i),10n))) : W.Flow}:
  match edit t:
    case False{} H.Table{h,d,xs}: {==}
    case True{} H.Table{h,d,xs}: {==}

# A successful kind read dominates the load of element. The latter
# still checks the physical row independently, and updates local 8.
def nested(+edit: Bool,+t: H.Table,+i: Nat,+ls: W.Locals,match_kind: Bool,bad: Bool) -> W.Flow:
  Bool.pick(W.Flow,match_kind,Bool.pick(W.Flow,H.inside(H.rows(t),i),flag(edit,t,member(t,i,ls),bad),W.Trap{}),flag(edit,t,ls,False{}))

def three(+edit: Bool,+c: N.Context,+t: H.Table,+a: Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.pending_array(),flag(edit,t,twice(t,inputs(c,t,a,i,k,q)),False{}),m) ==
   H.bounded(H.rows(t),i,nested(edit,t,i,thrice(t,inputs(c,t,a,i,k,q)),Nat.is_eq(kind(t,i),5n),H.negative(element(t,i)))) : W.Flow}:
  match edit t:
    case False{} H.Table{h,d,xs}: {==}
    case True{} H.Table{h,d,xs}: {==}

def four(+edit: Bool,+c: N.Context,+t: H.Table,+a: Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+was_array: Bool) ->
  {A.run(T.pending_ref(),flag(edit,t,fourth(t,i,was_array,inputs(c,t,a,i,k,q)),False{}),m) ==
   H.bounded(H.rows(t),i,nested(edit,t,i,loaded(t,fourth(t,i,was_array,inputs(c,t,a,i,k,q))),
     Nat.is_eq(kind(t,i),7n),Nat.is_eq(element(t,i),0n))) : W.Flow}:
  match edit t was_array:
    case False{} H.Table{h,d,xs} False{}: {==}
    case False{} H.Table{h,d,xs} True{}: {==}
    case True{} H.Table{h,d,xs} False{}: {==}
    case True{} H.Table{h,d,xs} True{}: {==}

# A path records which tests actually ran. The final reference test
# may follow an array read whose element was already resolved.
type Path is Data:
  Negative{}
  Void{}
  Function{}
  Array{}
  Last{was_array: Bool,is_ref: Bool,is_empty: Bool}

def end(+t: H.Table,+i: Nat,was_array: Bool) -> Path:
  Last{was_array,Nat.is_eq(kind(t,i),7n),Nat.is_eq(element(t,i),0n)}

def check_array(+t: H.Table,+i: Nat,is_array: Bool,missing: Bool) -> Path:
  Bool.pick(Path,is_array,Bool.pick(Path,missing,Array{},end(t,i,True{})),end(t,i,False{}))

def arrays(+t: H.Table,+i: Nat) -> Path:
  check_array(t,i,Nat.is_eq(kind(t,i),5n),H.negative(element(t,i)))

def check_fn(+t: H.Table,+i: Nat,is_fn: Bool) -> Path:
  Bool.pick(Path,is_fn,Function{},arrays(t,i))

def functions(+t: H.Table,+i: Nat) -> Path:
  check_fn(t,i,Nat.is_eq(kind(t,i),10n))

def check_void(+t: H.Table,+i: Nat,is_void: Bool) -> Path:
  Bool.pick(Path,is_void,Void{},functions(t,i))

def types_at(+t: H.Table,+i: Nat) -> Path:
  check_void(t,i,Nat.is_eq(kind(t,i),1n))

def check_sign(+t: H.Table,+i: Nat,neg: Bool) -> Path:
  Bool.pick(Path,neg,Negative{},types_at(t,i))

def path(+t: H.Table,+i: Nat) -> Path:
  check_sign(t,i,H.negative(i))

def reports(r: Path) -> Bool:
  match r:
    case Last{_,is_ref,is_empty}: Bool.and(is_ref,is_empty)
    case _: True{}

def left(r: Path,+t: H.Table,+i: Nat,ls: W.Locals) -> W.Locals:
  match r:
    case Negative{}: ls
    case Void{}: loaded(t,ls)
    case Function{}: twice(t,ls)
    case Array{}: member(t,i,thrice(t,ls))
    case Last{old,True{},_}: member(t,i,loaded(t,fourth(t,i,old,ls)))
    case Last{old,False{},_}: loaded(t,fourth(t,i,old,ls))

def outcome(+edit: Bool,+r: Path,+t: H.Table,+i: Nat,+ls: W.Locals,stack: W.Stack) -> W.Flow:
  +after = left(r,t,i,ls)
  Bool.pick(W.Flow,reports(r),W.Run{after,stack,state(edit,t)},W.Jump{0n,after,state(edit,t)})

def result(+edit: Bool,r: Path,+c: N.Context,+t: H.Table,a: Aux,+i: Nat,+k: Nat,+q: Nat) -> W.Flow:
  outcome(edit,r,t,i,inputs(c,t,a,i,k,q),stack(c,t,k,q))

def valid(+t: H.Table,+i: Nat) -> Type:
  {H.negative(i) == False{} : Bool} -> {H.inside(H.rows(t),i) == True{} : Bool}

def sends(+t: H.Table,+i: Nat) -> Type:
  valid(t,i) & {reports(path(t,i)) == True{} : Bool}
