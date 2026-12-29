import Base
import ./Target.bend as T
import ./Capture.bend as C
import ./FlatScanAccepted.bend as A
import ./FlatScanDomain.bend as O
import ./FlatScanEntry.bend as E
import ./FlatScanRule.bend as Z
import ./Requires.bend as Requires
import ./FlatScanWrapped.bend as V
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as P
import ./Model.bend as Model
import ./Refine.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as H
import ./TailRule.bend as K
import ./Wasm.bend as W

# These are ordinary proof arguments. The binding test applies all
# of them to the compiled proofs and rechecks the resulting closed book.
def Exact() -> Type:
  @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat ->
  {Model.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}

def Wrapped() -> Type:
  @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat -> @+m: Nat ->
  {X.value(xs,Z.run(V.mode(m),xs,ys,S.bits64(id))) ==
   G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}

def Checked() -> Type:
  @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat ->
  @yes: {A.accepted(Z.run(K.Checked{},xs,ys,S.bits64(id))) == True{} : Bool} ->
  {Model.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}

def Linked() -> Type:
  @+a: H.ABI -> @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat -> @+m: Nat ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,Z.run(V.mode(m),xs,ys,S.bits64(id))) : S.Value}

def Translation() -> Type:
  @p0: List<&2, List<&2, Nat>> ->
  @p1: List<&2, List<&2, Nat>> ->
  @p2: Nat ->
  {Model.run(p0, p1, p2) == G.eval(C.tree(), C.inputs(p0, p1, p2), S.Exact{}) : S.Value}

def Preservation() -> Type:
  @p0: List<&2, List<&2, Nat>> ->
  @p1: List<&2, List<&2, Nat>> ->
  @p2: Nat ->
  @modulus: Nat ->
  @answer: S.Atom ->
  @ok: {Model.run(p0, p1, p2) == S.Good{answer} : S.Value} ->
  {G.eval(C.tree(), C.inputs(p0, p1, p2), S.Modulo{modulus}) == S.Good{answer} : S.Value}

def Execution() -> Type:
  @p0: List<&2, List<&2, Nat>> ->
  @p1: List<&2, List<&2, Nat>> ->
  @p2: Nat ->
  @record: Nat ->
  @data0: Nat ->
  @header0: Nat ->
  @data1: Nat ->
  @header1: Nat ->
  @m: Nat ->
  {W.enter_scan(T.code(), T.inputs(p0, p1, p2, record, data0, header0, data1, header1), m,
    T.target2816(), T.helper(), T.callee2816(), T.callee2817(), T.queries(), p1, 5n,
    S.put(4n, S.table(p0), S.put(5n, S.table(p1), S.blank())), p0) ==
    G.eval(C.tree(), C.inputs(p0, p1, p2), S.Modulo{m}) : S.Value}

def Compiled() -> Type:
  @+p0: List<&2, List<&2, Nat>> ->
  @+p1: List<&2, List<&2, Nat>> ->
  @+p2: Nat ->
  @+record: Nat ->
  @+data0: Nat ->
  @+header0: Nat ->
  @+data1: Nat ->
  @+header1: Nat ->
  @+m: Nat ->
  @answer: S.Atom ->
  @ok: {Model.run(p0, p1, p2) == S.Good{answer} : S.Value} ->
  {W.enter_scan(T.code(), T.inputs(p0, p1, p2, record, data0, header0, data1, header1), m,
    T.target2816(), T.helper(), T.callee2816(), T.callee2817(), T.queries(), p1, 5n,
    S.put(4n, S.table(p0), S.put(5n, S.table(p1), S.blank())), p0) == S.Good{answer} : S.Value}

def agreement(linked: Linked(),wrapped: Wrapped(),+a: H.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) ==
   G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  Equal.trans(S.Value,
    W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
      T.queries(),ys,5n,E.record(xs,ys),xs),
    X.value(xs,Z.run(V.mode(m),xs,ys,S.bits64(id))),
    G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}),linked(a,xs,ys,id,m),wrapped(xs,ys,id,m))

# Identify the generated invocation by rewriting only the five
# receiver addresses in the locals and the initial pair of tables.
def invocation(+xs: K.Rows(),+ys: K.Rows(),+m: Nat,+ls: W.Locals,+start: W.Locals,
               +pair: S.Value,+record: S.Value,+v: S.Value,
               args: {ls == start : W.Locals},input: {pair == record : S.Value},
               done: {W.enter_scan(T.code(),start,m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
                 T.queries(),ys,5n,record,xs) == v : S.Value}) ->
  {W.enter_scan(T.code(),ls,m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
     T.queries(),ys,5n,pair,xs) == v : S.Value}:
  %Equal.sym(W.Locals,ls,start,args) :
    {W.enter_scan(T.code(),_,m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
      T.queries(),ys,5n,pair,xs) == v : S.Value}
  %Equal.sym(S.Value,pair,record,input) :
    {W.enter_scan(T.code(),start,m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
      T.queries(),ys,5n,_,xs) == v : S.Value}
  done

def caller(linked: Linked(),wrapped: Wrapped(),+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.enter_scan(T.code(),T.inputs(xs,ys,id,r,l,h,e,g),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
     T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  invocation(xs,ys,m,T.inputs(xs,ys,id,r,l,h,e,g),E.params(H.Header{r,l,h,e,g,ys},xs,ys,id),
    S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),E.record(xs,ys),
    G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}),{==},{==},agreement(linked,wrapped,H.Header{r,l,h,e,g,ys},xs,ys,id,m))

# Transfer every successful exact model result to wrapping source
# evaluation using the checked source translation and Refine.returned.
def translation(exact: Exact()) -> Translation():
  p0 => p1 => p2 =>
    exact(p0, p1, p2)

def translated(plain: Translation(),+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: Nat, +modulus: Nat, +answer: S.Atom,
               ok: {Model.run(p0, p1, p2) == S.Good{answer} : S.Value}) ->
  {G.eval(C.tree(), C.inputs(p0, p1, p2), S.Modulo{modulus}) == S.Good{answer} : S.Value}:
  R.returned(C.tree(), C.inputs(p0, p1, p2), modulus, answer,
    %plain(p0, p1, p2) : {_ == S.Good{answer} : S.Value}
    ok)

def preservation(plain: Translation()) -> Preservation():
  p0 => p1 => p2 => modulus => answer => ok =>
    translated(plain,p0, p1, p2, modulus, answer, ok)

# Retain the generated caller law's binders and inputs. The binding
# test compares this statement with the actual projection.
def execution(linked: Linked(),wrapped: Wrapped()) -> Execution():
  p0 => p1 => p2 => record => data0 => header0 => data1 => header1 => m =>
    caller(linked,wrapped,p0,p1,p2,record,data0,header0,data1,header1,m)

def compiled(run: Execution(),keep: Preservation()) -> Compiled():
  +p0 => +p1 => +p2 => +record => +data0 => +header0 => +data1 => +header1 => +m => answer => ok =>
    %Equal.sym(S.Value,
      W.enter_scan(T.code(), T.inputs(p0, p1, p2, record, data0, header0, data1, header1), m,
        T.target2816(), T.helper(), T.callee2816(), T.callee2817(), T.queries(), p1, 5n,
        S.put(4n, S.table(p0), S.put(5n, S.table(p1), S.blank())), p0),
      G.eval(C.tree(), C.inputs(p0, p1, p2), S.Modulo{m}),
      run(p0, p1, p2, record, data0, header0, data1, header1, m)) : {_ == S.Good{answer} : S.Value}
    keep(p0, p1, p2, m, answer, ok)

# The independent checked rule includes only the graph and traversal
# checks reached on this call. Either Boolean is a successful answer.
def AnswerRows(+xs: K.Rows(),+q: X.Reply,+model: S.Value,+source: S.Value,+machine: S.Value) -> Type:
  (&b: Bool -> (&zs: K.Rows() ->
    {q == X.Flagged{b,zs} : X.Reply} &
    {model == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value} &
    {source == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value} &
    {machine == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))

def delivered(+xs: K.Rows(),+q: X.Reply,+model: S.Value,+source: S.Value,+machine: S.Value,
              ready: A.Answer(q),
              exact: {model == source : S.Value} & {X.value(xs,q) == source : S.Value},
              run: @answer: S.Atom -> @ok: {model == S.Good{answer} : S.Value} ->
                {machine == S.Good{answer} : S.Value}) ->
  AnswerRows(xs,q,model,source,machine):
  match q:
    case X.Failed{}: P.absurd(AnswerRows(xs,X.Failed{},model,source,machine),P.impossible(ready))
    case X.Flagged{+b,+zs}:
      (left,right) = exact
      +out : S.Atom = S.Pair{S.Bit{b},D.record(xs,zs)}
      +read = Equal.sym(S.Value,S.Good{out},source,right)
      +ok = Equal.trans(S.Value,model,source,S.Good{out},left,read)
      (b,zs,{==},ok,read,run(out,ok))

def Succeeds() -> Type:
  @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat -> @+r: Nat -> @+l: Nat ->
  @+h: Nat -> @+e: Nat -> @+g: Nat -> @+m: Nat -> @ok: {O.entry(xs,ys,id) == True{} : Bool} ->
  AnswerRows(xs,Z.run(K.Checked{},xs,ys,S.bits64(id)),Model.run(xs,ys,id),
    G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}),
    W.enter_scan(T.code(),T.inputs(xs,ys,id,r,l,h,e,g),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
      T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs))

def succeeds(check: Checked(),call: Compiled()) -> Succeeds():
  +xs => +ys => +id => +r => +l => +h => +e => +g => +m => ok =>
    +ready = O.admitted(xs,ys,id,ok)
    delivered(xs,Z.run(K.Checked{},xs,ys,S.bits64(id)),Model.run(xs,ys,id),
      G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}),
      W.enter_scan(T.code(),T.inputs(xs,ys,id,r,l,h,e,g),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
        T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
      ready,check(xs,ys,id,ready),answer => done => call(xs,ys,id,r,l,h,e,g,m,answer,done))
