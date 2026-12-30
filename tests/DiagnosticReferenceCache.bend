import Base
import ./Bits.bend as Bits
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticPositive.bend as Y
import ./DiagnosticBridge.bend as B
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./Visit.bend as V
import ./Target.bend as T

# Both field reads in the caller and every callee use the same record.
# The separate cache is a signed byte array. Its rows have one column.
type Tables is Data:
  At{nodes: H.Table,cache: H.Table}

def nodes(t: Tables) -> H.Table:
  match t:
    case At{ns,_}: ns

def cache(t: Tables) -> H.Table:
  match t:
    case At{_,xs}: xs

def columns() -> W.Slot:
  W.Column{16n,2n,W.Dword{},W.Column{20n,3n,W.Dword{},W.Column{48n,10n,W.Dword{},W.Unknown{}}}}

def tree(t: H.Table) -> W.Slot:
  match t:
    case H.Table{_,d,xs}: W.Rows{d,64n,columns(),xs}

def bytes(t: H.Table) -> W.Slot:
  match t:
    case H.Table{_,d,xs}: W.Rows{d,1n,W.Column{0n,0n,W.Byte{},W.Unknown{}},xs}

def context(+c: N.Context,+t: Tables) -> N.Context:
  +ns = nodes(t)
  +xs = cache(t)
  +s = N.site(c)
  fields : W.Slot = W.Cell{16n,H.header(ns,tree(ns)),W.Cell{60n,H.header(xs,bytes(xs)),V.others(s)}}
  entry : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.reference_text(),1n}
  N.Chain{entry,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(c: N.Context,t: Tables) -> W.Slot:
  B.program(Y.caller(context(c,t)))

def base(q: Nat) -> W.Locals:
  W.ImageAt{6n,99n,2n,q,T.reference_text(),W.BaseLocals{}}

def key(u: Nat) -> Nat:
  S.sum(64n,S.multiply(64n,u,8n),2n)

def high(t: Tables,u: Nat) -> Bool:
  Cmp.is_lt(Z.compare(key(u),S.rows(H.rows(cache(t)))))

def value(t: Tables,u: Nat) -> Nat:
  H.field(H.rows(cache(t)),key(u),0n)

# For property 2 the table stores the size class plus one. Both the
# signed source guard and the unsigned bounds check use the same key.
def hit(+t: Tables,+u: Nat) -> Data:
  +Sigma<{Cmp.is_ge(Z.compare(u,12n)) == True{} : Bool}, _ =>
    +Sigma<{high(t,u) == True{} : Bool}, _ =>
      +Sigma<{H.inside(H.rows(cache(t)),key(u)) == True{} : Bool}, _ =>
        {value(t,u) == 3n : Nat}>>>

# The cache and address queries preserve each caller's own globals.
# Only their argument words and scratch locals are supplied here.
def inputs(c: N.Context,t: Tables,u: Nat,shared: W.Locals) -> W.Locals:
  W.SetAt{0n,program(c,t),W.SetAt{1n,W.Long{u},W.SetAt{2n,W.Long{2n},shared}}}

def held() -> W.State:
  W.Copying{W.Saved{},8n,W.Unknown{}}

def live(ls: W.Locals) -> W.Flow:
  E.run(ls,held())

def saved(ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Frame{0n},W.SetAt{8n,W.Frame{8n},W.SetAt{7n,W.Frame{0n},ls}}}

def entry(t: Tables,ls: W.Locals) -> W.Locals:
  +xs = cache(t)
  W.SetAt{9n,H.header(xs,bytes(xs)),ls}

def ready(+c: N.Context,+t: Tables,+u: Nat,shared: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{key(u)},saved(inputs(c,t,u,shared))}

def picked(+t: Tables,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,bytes(cache(t)),entry(t,ls)}

def chosen(+c: N.Context,+t: Tables,+u: Nat,shared: W.Locals) -> W.Locals:
  picked(t,entry(t,ready(c,t,u,shared)))

def done(+c: N.Context,+t: Tables,+u: Nat,shared: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{2n},picked(t,chosen(c,t,u,shared))}

def push(ls: W.Locals,v: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{v,W.EmptyStack{}},held()}

def returned(ls: W.Locals,v: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{v,W.EmptyStack{}},W.Plain{W.Saved{}}}

def found() -> W.Code:
  J.emit(J.prefix(T.reference_load()),T.reference_minus())

def test(tail: W.Code) -> W.Code:
  W.If32{T.reference_hit(),W.Step{W.False32{},W.End{}},J.emit(J.prefix(T.reference_skip()),tail)}

def probe() -> W.Code:
  J.emit(J.prefix(T.reference_limit()),test(found()))

def lookup() -> W.Code:
  W.Block{probe(),T.reference_miss()}

def read() -> W.Code:
  J.emit(J.prefix(T.reference_key()),lookup())

def body() -> W.Code:
  W.Block{T.reference_property(),read()}

def split() ->
  {J.emit(J.prefix(T.reference_frame()),W.Block{body(),T.reference_restore()}) == T.callee495() : W.Code}:
  {==}

def frame(+ls: W.Locals,+m: Nat) ->
  {A.run(T.reference_frame(),A.begin(ls),m) == live(saved(ls)) : W.Flow}:
  {==}

def property(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat) ->
  {A.run(T.reference_property(),live(saved(inputs(c,t,u,shared))),m) ==
   Bool.pick(W.Flow,Cmp.is_ge(Z.compare(u,12n)),W.Jump{0n,saved(inputs(c,t,u,shared)),held()},
     W.Jump{1n,W.SetAt{3n,W.Long{0n},saved(inputs(c,t,u,shared))},held()}) : W.Flow}:
  {==}

def computed(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat) ->
  {A.run(T.reference_key(),live(saved(inputs(c,t,u,shared))),m) == live(ready(c,t,u,shared)) : W.Flow}:
  {==}

def limit(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat) ->
  {A.run(T.reference_limit(),live(ready(c,t,u,shared)),m) ==
   push(entry(t,ready(c,t,u,shared)),W.Flag{high(t,u)}) : W.Flow}:
  match t:
    case At{ns,H.Table{h,d,xs}}: {==}

def seen(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat) ->
  {A.run(test(W.End{}),push(entry(t,ready(c,t,u,shared)),W.Flag{True{}}),m) ==
   H.bounded(H.rows(cache(t)),key(u),Bool.pick(W.Flow,Bool.not(Nat.is_ne(Bits.extend(7n,24n,value(t,u)),0n)),
     W.Jump{0n,chosen(c,t,u,shared),held()},live(chosen(c,t,u,shared)))) : W.Flow}:
  match t:
    case At{ns,H.Table{h,d,xs}}: {==}

def loaded(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat) ->
  {A.run(T.reference_load(),live(chosen(c,t,u,shared)),m) ==
   H.bounded(H.rows(cache(t)),key(u),push(picked(t,chosen(c,t,u,shared)),W.Signed8{value(t,u)})) : W.Flow}:
  match t:
    case At{ns,H.Table{h,d,xs}}: {==}

def minus(+ls: W.Locals,+m: Nat) ->
  {A.run(T.reference_minus(),push(ls,W.Signed8{3n}),m) == W.Jump{1n,W.SetAt{3n,W.Long{2n},ls},held()} : W.Flow}:
  {==}

def cached(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat,
           inside: {H.inside(H.rows(cache(t)),key(u)) == True{} : Bool},ok: {value(t,u) == 3n : Nat}) ->
  {A.run(test(W.End{}),push(entry(t,ready(c,t,u,shared)),W.Flag{True{}}),m) == live(chosen(c,t,u,shared)) : W.Flow}:
  +ls = chosen(c,t,u,shared)
  +out = live(ls)
  +start = push(entry(t,ready(c,t,u,shared)),W.Flag{True{}})
  +read = Bool.pick(W.Flow,Bool.not(Nat.is_ne(Bits.extend(7n,24n,value(t,u)),0n)),W.Jump{0n,ls,held()},out)
  %ok :
    {A.run(test(W.End{}),start,m) ==
     Bool.pick(W.Flow,Bool.not(Nat.is_ne(Bits.extend(7n,24n,_),0n)),W.Jump{0n,ls,held()},out) : W.Flow}
  Equal.trans(W.Flow,A.run(test(W.End{}),start,m),H.bounded(H.rows(cache(t)),key(u),read),read,
    seen(c,t,u,shared,m),H.safe(H.rows(cache(t)),key(u),read,inside))

def value_read(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat,
               inside: {H.inside(H.rows(cache(t)),key(u)) == True{} : Bool},ok: {value(t,u) == 3n : Nat}) ->
  {A.run(found(),live(chosen(c,t,u,shared)),m) == W.Jump{1n,done(c,t,u,shared),held()} : W.Flow}:
  +ls = chosen(c,t,u,shared)
  +next = picked(t,ls)
  +byte = push(next,W.Signed8{value(t,u)})
  data : {A.run(T.reference_load(),live(ls),m) == push(next,W.Signed8{3n}) : W.Flow} =
    %ok : {A.run(T.reference_load(),live(ls),m) == push(next,W.Signed8{_}) : W.Flow}
    Equal.trans(W.Flow,A.run(T.reference_load(),live(ls),m),H.bounded(H.rows(cache(t)),key(u),byte),byte,
      loaded(c,t,u,shared,m),H.safe(H.rows(cache(t)),key(u),byte,inside))
  E.sequence(J.prefix(T.reference_load()),T.reference_minus(),live(ls),push(next,W.Signed8{3n}),
    W.Jump{1n,done(c,t,u,shared),held()},m,data,minus(next,m))

def queried(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat,go: hit(t,u)) ->
  {A.run(body(),live(saved(inputs(c,t,u,shared))),m) == W.Jump{0n,done(c,t,u,shared),held()} : W.Flow}:
  (low,small,+inside,+ok) = go
  +start = saved(inputs(c,t,u,shared))
  +ls = ready(c,t,u,shared)
  +out = done(c,t,u,shared)
  +stop : W.Flow = W.Jump{1n,out,held()}
  +ret : W.Flow = W.Jump{0n,out,held()}
  eligible : {A.run(T.reference_property(),live(start),m) == W.Jump{0n,start,held()} : W.Flow} =
    %low :
      {A.run(T.reference_property(),live(start),m) ==
       Bool.pick(W.Flow,_,W.Jump{0n,start,held()},W.Jump{1n,W.SetAt{3n,W.Long{0n},start},held()}) : W.Flow}
    property(c,t,u,shared,m)
  bounded : {A.run(T.reference_limit(),live(ls),m) == push(entry(t,ls),W.Flag{True{}}) : W.Flow} =
    %small : {A.run(T.reference_limit(),live(ls),m) == push(entry(t,ls),W.Flag{_}) : W.Flow}
    limit(c,t,u,shared,m)
  passed : {A.run(probe(),live(ls),m) == stop : W.Flow} =
    E.sequence(J.prefix(T.reference_limit()),test(found()),live(ls),push(entry(t,ls),W.Flag{True{}}),stop,m,bounded,
      E.sequence(J.prefix(test(W.End{})),found(),push(entry(t,ls),W.Flag{True{}}),live(chosen(c,t,u,shared)),stop,m,
        cached(c,t,u,shared,m,inside,ok),value_read(c,t,u,shared,m,inside,ok)))
  E.block(T.reference_property(),read(),start,held(),W.Jump{0n,start,held()},ret,m,eligible,{==},
    E.sequence(J.prefix(T.reference_key()),lookup(),live(start),live(ls),ret,m,computed(c,t,u,shared,m),
      E.block(probe(),T.reference_miss(),ls,held(),stop,ret,m,passed,{==},{==})))

def completed(+c: N.Context,+t: Tables,+u: Nat,+shared: W.Locals,+m: Nat,go: hit(t,u)) ->
  {A.run(T.callee495(),A.begin(inputs(c,t,u,shared)),m) == returned(done(c,t,u,shared),W.Long{2n}) : W.Flow}:
  +ls = inputs(c,t,u,shared)
  +final = done(c,t,u,shared)
  +out = returned(final,W.Long{2n})
  %split() : {A.run(_,A.begin(ls),m) == out : W.Flow}
  E.sequence(J.prefix(T.reference_frame()),W.Block{body(),T.reference_restore()},A.begin(ls),live(saved(ls)),out,m,
    frame(ls,m),E.block(body(),T.reference_restore(),saved(ls),held(),W.Jump{0n,final,held()},out,m,
      queried(c,t,u,shared,m,go),{==},{==}))
