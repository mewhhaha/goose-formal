import Base
import ./Bits.bend as Bits
import ./CodeJoin.bend as J
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./LocationEntry.bend as L
import ./DiagnosticPositive.bend as Y
import ./DiagnosticBridge.bend as B
import ./Visit.bend as V
import ./CallerTarget.bend as C
import ./Target.bend as T
import ./ThreadSource.bend as Q

# The function decides whether to diagnose the *call* node, after
# inspecting the flags on a function node from the symbol table.
def split() ->
  {W.Block{W.Block{T.thread_guard(),J.emit(J.prefix(T.thread_target()),
    W.Block{J.emit(J.prefix(T.thread_check()),J.emit(J.prefix(T.thread_args()),
      W.Call{T.diagnose(),3n,C.code(),W.End{}})),T.thread_return()})},W.End{}} == T.thread_code() : W.Code}:
  {==}

def field(xs: List<&2,List<&2,Nat>>,i: Nat,k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def target(ys: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  field(ys,j,2n)

def clear(ys: List<&2,List<&2,Nat>>,j: Nat) -> Bool:
  Nat.is_eq(Bits.masked(64n,field(ys,j,5n),1n),0n)

def thread(xs: List<&2,List<&2,Nat>>,n: Nat) -> Bool:
  Nat.is_ne(Bits.single(16n,field(xs,n,1n)),0n)

def inside(xs: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  Nat.is_lt(i,S.rows(xs))

def negative(j: Nat) -> Bool:
  Cmp.is_lt(Z.compare(j,0n))

def present(n: Nat) -> Bool:
  Cmp.is_ge(Z.compare(n,0n))

def sends(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,+j: Nat) -> Data:
  +n = target(ys,j)
  +Sigma<{negative(j) == False{} : Bool}, _ =>
    +Sigma<{inside(ys,j) == True{} : Bool}, _ =>
      +Sigma<{clear(ys,j) == False{} : Bool}, _ =>
        +Sigma<{present(n) == True{} : Bool}, _ =>
          +Sigma<{inside(xs,n) == True{} : Bool}, _ =>
            +Sigma<{thread(xs,n) == True{} : Bool}, _ => {inside(xs,i) == True{} : Bool}>>>>>>

def read(+xs: List<&2,List<&2,Nat>>,+i: Nat,k: Nat) -> S.Value:
  S.within(inside(xs,i),S.word(field(xs,i,k)))

def pack(token: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,S.widen32(token),S.view(T.thread_text())),S.bit(True{}))

def flags(value: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},value,S.power(16n)),S.word(0n))

def selected(+xs: List<&2,List<&2,Nat>>,i: Nat,+value: S.Value) -> S.Value:
  +test = S.binary(S.SignedGe{},S.Exact{},value,S.word(0n))
  key = S.apply(~S.pair,value,S.word(1n))
  check = flags(S.apply(~S.column,S.table(xs),key))
  S.choose(S.binary(S.And{},S.Exact{},test,check),pack(read(xs,i,3n)),S.bit(True{}))

def forward(xs: List<&2,List<&2,Nat>>,i: Nat,value: S.Value) -> S.Value:
  S.bind(value,+t => selected(xs,i,t))

def first(neg: Bool,value: S.Value,rest: S.Value) -> S.Value:
  mask = S.binary(S.BitAnd{64n},S.Exact{},value,S.word(1n))
  leave = S.binary(S.Eq{},S.Exact{},mask,S.word(0n))
  S.choose(S.binary(S.Or{},S.Exact{},S.bit(neg),leave),S.bit(True{}),rest)

def result(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,+j: Nat) -> S.Value:
  first(negative(j),read(ys,j,5n),forward(xs,i,read(ys,j,2n)))

def projected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat) ->
  {G.eval(Q.tree(),Q.inputs(xs,ys,i,j),S.Exact{}) == result(xs,ys,i,j) : S.Value}:
  {==}

def second(sign: Bool,value: S.Value,token: S.Value) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},S.bit(sign),flags(value)),pack(token),S.bit(True{}))

def checked(+xs: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,
             sign: {present(n) == True{} : Bool},ok: {inside(xs,n) == True{} : Bool},
             set: {thread(xs,n) == True{} : Bool},call: {inside(xs,i) == True{} : Bool}) ->
  {selected(xs,i,S.word(n)) == A.report(A.selected(xs,i),T.thread_text()) : S.Value}:
  +token = read(xs,i,3n)
  +out = A.report(A.selected(xs,i),T.thread_text())
  %Equal.sym(Bool,present(n),True{},sign) :
    {second(_,read(xs,n,1n),token) == out : S.Value}
  %Equal.sym(Bool,inside(xs,n),True{},ok) :
    {second(True{},S.within(_,S.word(field(xs,n,1n))),token) == out : S.Value}
  %Equal.sym(Bool,thread(xs,n),True{},set) :
    {S.choose(S.bit(_),pack(token),S.bit(True{})) == out : S.Value}
  %Equal.sym(Bool,inside(xs,i),True{},call) :
    {pack(S.within(_,S.word(field(xs,i,3n)))) == out : S.Value}
  {==}

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,go: sends(xs,ys,i,j)) ->
  {G.eval(Q.tree(),Q.inputs(xs,ys,i,j),S.Exact{}) == A.report(A.selected(xs,i),T.thread_text()) : S.Value}:
  (neg,+seen,function,sign,ok,set,call) = go
  +out = A.report(A.selected(xs,i),T.thread_text())
  +n = target(ys,j)
  +rest = forward(xs,i,read(ys,j,2n))
  %Equal.sym(S.Value,G.eval(Q.tree(),Q.inputs(xs,ys,i,j),S.Exact{}),result(xs,ys,i,j),projected(xs,ys,i,j)) :
    {_ == out : S.Value}
  %Equal.sym(Bool,negative(j),False{},neg) :
    {first(_,read(ys,j,5n),rest) == out : S.Value}
  %Equal.sym(Bool,inside(ys,j),True{},seen) :
    {first(False{},S.within(_,S.word(field(ys,j,5n))),rest) == out : S.Value}
  %Equal.sym(Bool,clear(ys,j),False{},function) :
    {S.choose(S.bit(_),S.bit(True{}),rest) == out : S.Value}
  %Equal.sym(Bool,inside(ys,j),True{},seen) :
    {forward(xs,i,S.within(_,S.word(n))) == out : S.Value}
  checked(xs,i,n,sign,ok,set,call)

type Table is Data:
  Table{header: Nat,base: Nat,rows: List<&2,List<&2,Nat>>}

def rows(t: Table) -> List<&2,List<&2,Nat>>:
  match t:
    case Table{_,_,xs}: xs

def header(t: Table,body: W.Slot) -> W.Slot:
  match t:
    case Table{h,_,_}: W.Header{h,body}

def nodes(t: Table) -> W.Slot:
  match t:
    case Table{_,base,xs}: W.Rows{base,64n,W.Column{8n,1n,W.Word{},W.Column{20n,3n,W.Dword{},W.Unknown{}}},xs}

def symbols(t: Table) -> W.Slot:
  match t:
    case Table{_,base,ys}: W.Rows{base,112n,W.Column{16n,2n,W.Word{},W.Column{40n,5n,W.Word{},W.Unknown{}}},ys}

def context(+c: N.Context,+ns: Table,+ss: Table) -> N.Context:
  +s = N.site(c)
  fields : W.Slot = W.Cell{16n,header(ns,nodes(ns)),W.Cell{48n,header(ss,symbols(ss)),V.others(s)}}
  record : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.thread_text(),1n}
  N.Chain{record,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(c: N.Context,ns: Table,ss: Table) -> W.Slot:
  B.program(Y.caller(context(c,ns,ss)))

def inputs(c: N.Context,ns: Table,ss: Table,i: Nat,j: Nat,q: Nat) -> W.Locals:
  ls : W.Locals = W.ImageAt{108n,72n,4n,q,T.thread_text(),W.BaseLocals{}}
  W.SetAt{2n,W.Long{j},W.SetAt{1n,W.Long{i},W.SetAt{0n,program(c,ns,ss),ls}}}

def loaded(+ss: Table,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,symbols(ss),W.SetAt{3n,header(ss,symbols(ss)),ls}}

def saved(+ss: Table,j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{target(rows(ss),j)},loaded(ss,ls)}

def seen(+ns: Table,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,nodes(ns),W.SetAt{3n,header(ns,nodes(ns)),ls}}

def tested(+ns: Table,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,nodes(ns),W.SetAt{3n,header(ns,nodes(ns)),ls}}

def bounded(+xs: List<&2,List<&2,Nat>>,+i: Nat,f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ge(i,S.rows(xs)),W.Trap{},Bool.pick(W.Flow,inside(xs,i),f,W.Trap{}))

def safe(+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+ok: {inside(xs,i) == True{} : Bool}) ->
  {bounded(xs,i,f) == f : W.Flow}:
  %Equal.sym(Bool,Nat.is_ge(i,S.rows(xs)),False{},L.reached(Nat.cmp(i,S.rows(xs)),ok)) :
    {Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,inside(xs,i),f,W.Trap{})) == f : W.Flow}
  %Equal.sym(Bool,inside(xs,i),True{},ok) :
    {Bool.pick(W.Flow,_,f,W.Trap{}) == f : W.Flow}
  {==}

def jump(ls: W.Locals,d: Nat) -> W.Flow:
  W.Jump{d,ls,W.Plain{W.Saved{}}}

def gate(+ls: W.Locals,+ss: Table,+j: Nat,neg: Bool,absent: Bool) -> W.Flow:
  +new = loaded(ss,ls)
  Bool.pick(W.Flow,neg,jump(ls,1n),bounded(rows(ss),j,
    Bool.pick(W.Flow,Bool.not(absent),jump(new,0n),jump(new,1n))))

def guarded(+c: N.Context,+ns: Table,+ss: Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.thread_guard(),A.begin(inputs(c,ns,ss,i,j,q)),m) ==
   gate(inputs(c,ns,ss,i,j,q),ss,j,negative(j),clear(rows(ss),j)) : W.Flow}:
  match ss:
    case Table{h,p,xs}: {==}

def found(+c: N.Context,+ns: Table,+ss: Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.thread_target(),A.begin(loaded(ss,inputs(c,ns,ss,i,j,q))),m) ==
   bounded(rows(ss),j,A.begin(saved(ss,j,loaded(ss,inputs(c,ns,ss,i,j,q))))) : W.Flow}:
  match ss:
    case Table{h,p,ys}: {==}

def branch(+ls: W.Locals,+ns: Table,+n: Nat,sign: Bool,yes: Bool) -> W.Flow:
  +new = seen(ns,ls)
  Bool.pick(W.Flow,sign,bounded(rows(ns),n,
    Bool.pick(W.Flow,Bool.not(yes),jump(new,0n),A.begin(new))),jump(ls,0n))

def verified(+c: N.Context,+ns: Table,+ss: Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.thread_check(),A.begin(saved(ss,j,loaded(ss,inputs(c,ns,ss,i,j,q)))),m) ==
   branch(saved(ss,j,loaded(ss,inputs(c,ns,ss,i,j,q))),ns,target(rows(ss),j),
    present(target(rows(ss),j)),thread(rows(ns),target(rows(ss),j))) : W.Flow}:
  match ns:
    case Table{h,p,xs}: {==}

def request(+c: N.Context,+ns: Table,+ss: Table,+i: Nat,+q: Nat) -> W.Stack:
  A.operands(A.report(A.selected(rows(ns),i),T.thread_text()),program(c,ns,ss),q)

def sent(+c: N.Context,+ns: Table,+ss: Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.thread_args(),A.begin(seen(ns,saved(ss,j,loaded(ss,inputs(c,ns,ss,i,j,q))))),m) ==
   bounded(rows(ns),i,W.Run{tested(ns,seen(ns,saved(ss,j,loaded(ss,inputs(c,ns,ss,i,j,q))))),
      request(c,ns,ss,i,q),W.Plain{W.Saved{}}}) : W.Flow}:
  match ns:
    case Table{h,p,xs}: {==}

# Keep the unsigned bounds checks on both physical reads of the
# symbol. The first bare return jumps over the later load.
def branch_result(ls: W.Locals,+m: Nat) -> W.Flow:
  checked = A.run(T.thread_guard(),A.begin(ls),m)
  selected = A.run(T.thread_target(),W.leave(checked),m)
  A.run(T.thread_check(),selected,m)

def continues(+c: N.Context,+ns: Table,+ss: Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,go: sends(rows(ns),rows(ss),i,j)) ->
  {branch_result(inputs(c,ns,ss,i,j,q),m) == A.begin(seen(ns,saved(ss,j,loaded(ss,inputs(c,ns,ss,i,j,q))))) : W.Flow}:
  (neg,+seen_symbol,function,sign,ok,set,_) = go
  +ls = inputs(c,ns,ss,i,j,q)
  +loaded_ls = loaded(ss,ls)
  +saved_ls = saved(ss,j,loaded_ls)
  +out = A.begin(seen(ns,saved_ls))
  +xs = rows(ns)
  +ys = rows(ss)
  +n = target(ys,j)
  %Equal.sym(W.Flow,A.run(T.thread_guard(),A.begin(ls),m),gate(ls,ss,j,negative(j),clear(ys,j)),guarded(c,ns,ss,i,j,q,m)) :
    {A.run(T.thread_check(),A.run(T.thread_target(),W.leave(_),m),m) == out : W.Flow}
  %Equal.sym(Bool,negative(j),False{},neg) :
    {A.run(T.thread_check(),A.run(T.thread_target(),W.leave(gate(ls,ss,j,_,clear(ys,j))),m),m) == out : W.Flow}
  %Equal.sym(Bool,clear(ys,j),False{},function) :
    {A.run(T.thread_check(),A.run(T.thread_target(),W.leave(gate(ls,ss,j,False{},_)),m),m) == out : W.Flow}
  %Equal.sym(W.Flow,bounded(ys,j,jump(loaded_ls,0n)),jump(loaded_ls,0n),safe(ys,j,jump(loaded_ls,0n),seen_symbol)) :
    {A.run(T.thread_check(),A.run(T.thread_target(),W.leave(_),m),m) == out : W.Flow}
  %Equal.sym(W.Flow,A.run(T.thread_target(),A.begin(loaded_ls),m),bounded(ys,j,A.begin(saved_ls)),found(c,ns,ss,i,j,q,m)) :
    {A.run(T.thread_check(),_,m) == out : W.Flow}
  %Equal.sym(W.Flow,bounded(ys,j,A.begin(saved_ls)),A.begin(saved_ls),safe(ys,j,A.begin(saved_ls),seen_symbol)) :
    {A.run(T.thread_check(),_,m) == out : W.Flow}
  %Equal.sym(W.Flow,A.run(T.thread_check(),A.begin(saved_ls),m),branch(saved_ls,ns,n,present(n),thread(xs,n)),
    verified(c,ns,ss,i,j,q,m)) : {_ == out : W.Flow}
  %Equal.sym(Bool,present(n),True{},sign) :
    {branch(saved_ls,ns,n,_,thread(xs,n)) == out : W.Flow}
  %Equal.sym(Bool,thread(xs,n),True{},set) :
    {branch(saved_ls,ns,n,True{},_) == out : W.Flow}
  safe(xs,n,out,ok)

def passed(ls: W.Locals,+m: Nat) -> W.Stack:
  A.sent(A.run(T.thread_args(),branch_result(ls,m),m))

def supplied(+c: N.Context,+ns: Table,+ss: Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,+go: sends(rows(ns),rows(ss),i,j)) ->
  {passed(inputs(c,ns,ss,i,j,q),m) == request(c,ns,ss,i,q) : W.Stack}:
  (_,_,_,_,_,_,ok) = go
  +ls = inputs(c,ns,ss,i,j,q)
  +live = seen(ns,saved(ss,j,loaded(ss,ls)))
  +out = request(c,ns,ss,i,q)
  +end : W.Flow = W.Run{tested(ns,live),out,W.Plain{W.Saved{}}}
  %Equal.sym(W.Flow,branch_result(ls,m),A.begin(live),continues(c,ns,ss,i,j,q,m,go)) :
    {A.sent(A.run(T.thread_args(),_,m)) == out : W.Stack}
  %Equal.sym(W.Flow,A.run(T.thread_args(),A.begin(live),m),bounded(rows(ns),i,end),sent(c,ns,ss,i,j,q,m)) :
    {A.sent(_) == out : W.Stack}
  %Equal.sym(W.Flow,bounded(rows(ns),i,end),end,safe(rows(ns),i,end,ok)) :
    {A.sent(_) == out : W.Stack}
  {==}

def delivered(+c: N.Context,+ns: Table,+ss: Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,+go: sends(rows(ns),rows(ss),i,j)) ->
  {passed(inputs(c,ns,ss,i,j,q),m) ==
   A.operands(G.eval(Q.tree(),Q.inputs(rows(ns),rows(ss),i,j),S.Exact{}),program(c,ns,ss),q) : W.Stack}:
  +xs = rows(ns)
  +ys = rows(ss)
  %Equal.sym(S.Value,G.eval(Q.tree(),Q.inputs(xs,ys,i,j),S.Exact{}),A.report(A.selected(xs,i),T.thread_text()),source(xs,ys,i,j,go)) :
    {passed(inputs(c,ns,ss,i,j,q),m) == A.operands(_,program(c,ns,ss),q) : W.Stack}
  supplied(c,ns,ss,i,j,q,m,go)
