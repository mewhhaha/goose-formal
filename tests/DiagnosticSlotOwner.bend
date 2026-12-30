import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticReferenceCache.bend as Q
import ./Visit.bend as V
import ./Target.bend as T

# Both the slot caller and root_struct_type read the same type row.
type Input is Data:
  Slot{context: N.Context,tables: Q.Tables,types: H.Table,node: Nat,expected: Nat,checker: Nat,image: Nat}

def context(z: Input) -> N.Context:
  match z:
    case Slot{c,_,_,_,_,_,_}: c

def tables(z: Input) -> Q.Tables:
  match z:
    case Slot{_,t,_,_,_,_,_}: t

def types(z: Input) -> H.Table:
  match z:
    case Slot{_,_,ys,_,_,_,_}: ys

def node(z: Input) -> Nat:
  match z:
    case Slot{_,_,_,i,_,_,_}: i

def expected(z: Input) -> Nat:
  match z:
    case Slot{_,_,_,_,u,_,_}: u

def checker(z: Input) -> Nat:
  match z:
    case Slot{_,_,_,_,_,a,_}: a

def image(z: Input) -> Nat:
  match z:
    case Slot{_,_,_,_,_,_,q}: q

def base(z: Input) -> W.Locals:
  W.ImageAt{2n,101n,2n,image(z),T.slot_text(),W.BaseLocals{}}

def data(ys: H.Table) -> W.Slot:
  match ys:
    case H.Table{_,d,xs}: W.Rows{d,180n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}

def rows(z: Input) -> List<&2,List<&2,Nat>>:
  H.rows(types(z))

def kind(+z: Input) -> Nat:
  H.field(rows(z),expected(z),0n)

def row_at(y: H.Table,u: Nat,k: Nat) -> W.Slot:
  match y:
    case H.Table{_,d,_}:
      W.Record{Nat.add(d,Nat.mul(u,180n)),0n,W.RowData{180n,W.Cell{0n,W.Long{k},W.Unknown{}}}}

def row(+z: Input,k: Nat) -> W.Slot:
  row_at(types(z),expected(z),k)

def with_types(+z: Input) -> N.Context:
  +c = context(z)
  +s = N.site(c)
  +ys = types(z)
  fields : W.Slot = W.Cell{20n,H.header(ys,data(ys)),V.others(s)}
  value : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.slot_text(),1n}
  N.Chain{value,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(+z: Input) -> W.Slot:
  Q.program(with_types(z),tables(z))

def inputs(+z: Input) -> W.Locals:
  W.SetAt{0n,program(z),W.SetAt{1n,W.Long{expected(z)},base(z)}}

def saved(z: Input) -> W.Locals:
  W.SetAt{3n,W.Saved{},inputs(z)}

def seen(+z: Input,k: Nat) -> W.Locals:
  +ys = types(z)
  W.SetAt{4n,row(z,k),W.SetAt{6n,data(ys),W.SetAt{4n,H.header(ys,data(ys)),saved(z)}}}

def final(z: Input) -> W.Locals:
  W.SetAt{2n,W.Flag{False{}},seen(z,5n)}

def query() -> W.Code:
  J.emit(J.prefix(T.slot_fetch()),T.slot_check())

def inner() -> W.Code:
  W.Block{T.slot_bound(),query()}

def outer() -> W.Code:
  W.Block{inner(),T.slot_exit()}

def split() ->
  {J.emit(J.prefix(T.slot_frame()),outer()) == T.callee145() : W.Code}:
  {==}

def sign(+z: Input,+m: Nat) ->
  {A.run(T.slot_bound(),A.begin(saved(z)),m) ==
   Bool.pick(W.Flow,H.present(expected(z)),H.jump(saved(z),0n),H.jump(W.SetAt{2n,W.Flag{False{}},saved(z)},1n)) : W.Flow}:
  {==}

def fetch(+z: Input,+m: Nat) ->
  {A.run(T.slot_fetch(),A.begin(saved(z)),m) == H.bounded(rows(z),expected(z),A.begin(seen(z,kind(z)))) : W.Flow}:
  match z:
    case Slot{c,t,H.Table{h,d,xs},i,u,a,q}: {==}

def checked(+z: Input,+m: Nat) ->
  {A.run(T.slot_check(),A.begin(seen(z,5n)),m) == H.jump(final(z),0n) : W.Flow}:
  match z:
    case Slot{c,t,H.Table{h,d,xs},i,u,a,q}: {==}

def valid(+z: Input) -> Data:
  +Sigma<{H.present(expected(z)) == True{} : Bool}, _ =>
    +Sigma<{H.inside(rows(z),expected(z)) == True{} : Bool}, _ => {kind(z) == 5n : Nat}>>

def answered(+z: Input,+m: Nat,ready: valid(z)) ->
  {A.run(T.callee145(),A.begin(inputs(z)),m) == Q.returned(final(z),W.Flag{False{}}) : W.Flow}:
  (low,inside,k) = ready
  +ls = saved(z)
  +s : W.State = W.Plain{W.Saved{}}
  +out = Q.returned(final(z),W.Flag{False{}})
  +g = H.jump(final(z),0n)
  +raw = A.begin(seen(z,kind(z)))
  sign_ok : {A.run(T.slot_bound(),A.begin(ls),m) == H.jump(ls,0n) : W.Flow} =
    %low :
      {A.run(T.slot_bound(),A.begin(ls),m) ==
       Bool.pick(W.Flow,_,H.jump(ls,0n),H.jump(W.SetAt{2n,W.Flag{False{}},ls},1n)) : W.Flow}
    sign(z,m)
  read : {A.run(T.slot_fetch(),A.begin(ls),m) == raw : W.Flow} =
    Equal.trans(W.Flow,A.run(T.slot_fetch(),A.begin(ls),m),H.bounded(rows(z),expected(z),raw),raw,
      fetch(z,m),H.safe(rows(z),expected(z),raw,inside))
  ok : {A.run(T.slot_check(),raw,m) == g : W.Flow} =
    %Equal.sym(Nat,kind(z),5n,k) : {A.run(T.slot_check(),A.begin(seen(z,_)),m) == g : W.Flow}
    checked(z,m)
  %split() : {A.run(_,A.begin(inputs(z)),m) == out : W.Flow}
  E.sequence(J.prefix(T.slot_frame()),outer(),A.begin(inputs(z)),A.begin(ls),out,m,{==},
    E.block(inner(),T.slot_exit(),ls,s,g,out,m,
      E.block(T.slot_bound(),query(),ls,s,H.jump(ls,0n),g,m,sign_ok,{==},
        E.sequence(J.prefix(T.slot_fetch()),T.slot_check(),A.begin(ls),raw,g,m,read,ok)),{==},{==}))
