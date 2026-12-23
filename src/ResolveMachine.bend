import Base
import ./Backedge.bend as Edge
import ./Bits.bend as Bit
import ./LAWS.bend as L
import ./NameExecution.bend as Names
import ./Cursor32.bend as D
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(T.code())

# The code after the loop's block. This only suggests a split:
# `enter` checks it against the whole encoded body.
def tail(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Loop{_,_},rest}: rest
    case W.Block{inner,rest}: Edge.found(tail(inner),tail(rest))
    case W.Step{_,rest}: tail(rest)
    case W.Call{_,_,_,rest}: tail(rest)
    case W.If32{_,_,rest}: tail(rest)
    case W.If64{_,_,rest}: tail(rest)
    case W.IfVoid{_,rest}: tail(rest)
    case _: W.End{}

def execute(ops: W.Code, x: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  W.machine(~W.framed_loop,ops,x,m,limit,limit,W.allowance(T.code()))

def ended(x: W.Flow, m: Nat, limit: Nat) ->
  {execute(W.End{},x,m,limit) == x : W.Flow}:
  match x:
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Fork{_,_,_}: {==}
    case W.Trap{}: {==}

type Tables is Data:
  Of{data: List<&2,Nat>, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, ts: List<&2,List<&2,Nat>>, ss: List<&2,List<&2,Nat>>}

type Addresses is Data:
  At{r: Nat, d0: Nat, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat, d3: Nat, h3: Nat, d4: Nat, h4: Nat}

def inputs(t: Tables, a: Addresses, sym: Nat) -> W.Locals:
  match t a:
    case Of{data,xs,ys,ts,ss} At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4}:
      T.inputs(data,xs,ys,ts,ss,sym,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4)

def nodes(t: Tables) -> List<&2,List<&2,Nat>>:
  match t:
    case Of{data,xs,ys,ts,ss}: ys

def types(t: Tables) -> List<&2,List<&2,Nat>>:
  match t:
    case Of{data,xs,ys,ts,ss}: ts

def symbols(t: Tables) -> List<&2,List<&2,Nat>>:
  match t:
    case Of{data,xs,ys,ts,ss}: ss

def record(t: Tables, ss: List<&2,List<&2,Nat>>) -> S.Value:
  match t:
    case Of{data,xs,ys,ts,_}:
      S.put(0n,S.view(data),S.put(3n,S.table(xs),S.put(4n,S.table(ys),S.put(5n,S.table(ts),S.put(11n,S.table(ss),S.blank())))))

def program(t: Tables, a: Addresses) -> W.Slot:
  W.get(inputs(t,a,0n),0n)

def header(fields: W.Slot, k: Nat) -> W.Slot:
  match fields k:
    case W.Record{_,_,cells} n: header(cells,n)
    case W.Cell{_,head,_} 0n: head
    case W.Cell{_,_,rest} 1n+n: header(rest,n)
    case _ _: W.Unknown{}

def rows(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,data}: data
    case _: W.Unknown{}

def layout(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,W.Rows{_,_,cols,_}}: cols
    case _: W.Unknown{}

def columns() -> W.Slot:
  layout(header(program(Of{[],[],[],[],[]},At{0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n}),4n))

# Locals 0, 1, 3, 4 and 7 hold the program, symbol, symbol row, cursor
# and owner type. Local 5 saved the page flag.
def ready(r: W.Slot, +sym: Nat, owner: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.Long{owner},W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Flag{False{}},W.SetAt{4n,W.Full32{i},W.SetAt{3n,W.Existing{sym,W.RowData{112n,columns()},0n},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{sym},W.SetAt{0n,r,ls}}}}}}}}}

def state(ss: List<&2,List<&2,Nat>>) -> W.State:
  W.Revising{W.Saved{},ss,0n,W.Unknown{}}

def finish(x: W.Flow, +m: Nat, +limit: Nat, +record: S.Value) -> S.Value:
  +after = execute(tail(T.code()),W.leave(x),m,limit)
  W.revision_result(execute(W.Step{W.Get{2n},W.End{}},W.leave(after),m,limit),11n,record)

def rounds(+n: Nat, ls: W.Locals, ss: List<&2,List<&2,Nat>>, +m: Nat) -> W.Flow:
  +body = ops()
  W.rounds_by(~W.framed_step,n,body,W.framed_step(n,body,ls,state(ss),m),m)

def cycle(+limit: Nat, n: Nat, +t: Tables, a: Addresses, sym: Nat, owner: Nat, i: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  +ss = symbols(t)
  finish(rounds(n,ready(program(t,a),sym,owner,i,ls),ss,m),m,limit,record(t,ss))

def whole(+t: Tables, +a: Addresses, +sym: Nat, +m: Nat) -> S.Value:
  +ss = symbols(t)
  W.search_framed(T.code(),inputs(t,a,sym),m,ss,11n,record(t,ss),nodes(t))

# One visit. `visited` is the row lookup that every table read repeats.
def slot(r: W.Slot) -> W.Slot:
  header(r,2n)

def visited(+v: W.Slot, i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Long{D.wide(i)},W.SetAt{8n,rows(v),W.SetAt{6n,v,ls}}}

def advanced(+r: W.Slot, +i: Nat, next: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Full32{next},visited(slot(r),i,ls)}

def part(code: W.Code, inner: Bool) -> W.Code:
  match code:
    case W.Step{_,next}: part(next,inner)
    case W.Block{body,next}: Bool.pick(W.Code,inner,body,next)
    case _: W.End{}

def joined(code: W.Code) -> W.Code:
  match code:
    case W.Step{_,next}: joined(next)
    case W.Call{_,_,_,next}: joined(next)
    case W.If64{_,_,next}: joined(next)
    case W.IfVoid{_,next}: joined(next)
    case W.If32{_,_,next}: next
    case _: W.End{}

def turn(ops: W.Code, x: W.Flow, m: Nat) -> W.Flow:
  W.dispatch(~W.advance_step,~W.nested,~W.framed_call,ops,x,m,0n,0n,0n)

def fields(r: W.Slot) -> W.Slot:
  match r:
    case W.Record{at,k,cells}: W.Record{at,k,W.borrowed(cells)}
    case _: W.Unknown{}

def compare(r: W.Slot, token: Nat, id: Nat, ls: W.Locals, m: Nat) -> S.Value:
  W.run_with(Names.routine(),W.SetAt{2n,W.Long{token},W.SetAt{1n,W.Long{id},W.SetAt{0n,fields(r),W.shared(ls)}}},m,10n)

# Resume at the join after the call, still inside the same visit.
def after(limit: Nat, n: Nat, ls: W.Locals, +t: Tables, +m: Nat, v: S.Value) -> S.Value:
  +ss = symbols(t)
  +inner = turn(joined(part(ops(),True{})),W.leave(turn(W.End{},W.return_bit(v,ls,state(ss)),m)),m)
  +next = turn(part(ops(),False{}),W.leave(inner),m)
  finish(W.rounds_by(~W.framed_step,n,ops(),next,m),m,limit,record(t,ss))

def kept(b: Bool, t: Tables) -> S.Value:
  match t:
    case Of{data,xs,ys,ts,ss}: L.pair(b,data,xs,ys,ts,ss)

def written(t: Tables, sym: Nat, i: Nat, type_id: Nat) -> S.Value:
  match t:
    case Of{data,xs,ys,ts,ss}: L.pair(True{},data,xs,ys,ts,L.bound(ss,sym,i,type_id))

def cleared(+ss: List<&2,List<&2,Nat>>, +sym: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ss,sym,5n,Bit.cleared(64n,S.cell(S.row_at(ss,sym),5n),8n))

def fixed(t: Tables, +sym: Nat, i: Nat, type_id: Nat) -> S.Value:
  match t:
    case Of{data,xs,ys,ts,ss}: L.pair(True{},data,xs,ys,ts,cleared(L.bound(ss,sym,i,type_id),sym))

# The statements after the loop, with every repeated bounds check.
def closing(+sign: Cmp, +o: Cmp, +os: Cmp, +ot: Cmp, bad: Bool, a: Bool, b: Bool, +no: S.Value, +plain: S.Value, +clear: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),no,Q.load(1n,o,
    S.choose(S.bit(Bool.not(bad)),Q.load(1n,os,Q.load(1n,os,Q.load(1n,o,Q.load(1n,o,
      S.choose(S.bit(a),Q.load(1n,os,clear),Q.load(1n,ot,
        S.choose(S.bit(Bool.not(b)),plain,Q.load(1n,os,clear)))))))),no)))

def last(+t: Tables, +sym: Nat, +owner: Nat, +i: Nat) -> S.Value:
  +node = S.row_at(nodes(t),D.wide(i))
  +kind = S.row_at(types(t),owner)
  closing(Z.compare32(i,0n),Nat.cmp(D.wide(i),S.rows(nodes(t))),Nat.cmp(sym,S.rows(symbols(t))),Nat.cmp(owner,S.rows(types(t))),
    Cmp.is_lt(Z.compare32(S.cell(node,10n),0n)),Nat.is_ne(Bit.masked(64n,S.cell(node,1n),2n),0n),
    Nat.is_ne(Bit.masked(64n,S.cell(kind,5n),4n),0n),
    kept(False{},t),written(t,sym,i,S.cell(node,10n)),fixed(t,sym,i,S.cell(node,10n)))

def visit(+sign: Cmp, +o: Cmp, candidate: Bool, out: S.Value, call: S.Value, more: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),out,Q.load(1n,o,
    S.choose(S.bit(candidate),Q.load(1n,o,call),Q.load(1n,o,more))))

def token(t: Tables, sym: Nat) -> Nat:
  S.cell(S.row_at(symbols(t),sym),0n)

def one(+limit: Nat, +n: Nat, +t: Tables, +a: Addresses, +sym: Nat, +owner: Nat, +i: Nat, +ls: W.Locals, +m: Nat, more: S.Value) -> S.Value:
  +node = S.row_at(nodes(t),D.wide(i))
  +r = program(t,a)
  +seen = visited(slot(r),i,visited(slot(r),i,ready(r,sym,owner,i,ls)))
  visit(Z.compare32(i,0n),Nat.cmp(D.wide(i),S.rows(nodes(t))),L.named(node),last(t,sym,owner,i),
    after(limit,n,seen,t,m,compare(r,token(t,sym),D.wide(S.cell(node,3n)),ls,m)),more)

def again(+limit: Nat, +n: Nat, +t: Tables, +a: Addresses, +sym: Nat, +owner: Nat, +i: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  +r = program(t,a)
  +next = S.cell(S.row_at(nodes(t),D.wide(i)),6n)
  cycle(limit,n,t,a,sym,owner,next,advanced(r,i,next,ls),m)

def stop(+limit: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
         +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat,
         +sym: Nat, +owner: Nat, +i: Nat, +ls: W.Locals, +m: Nat) ->
  {cycle(limit,0n,Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls,m) ==
   one(limit,0n,Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls,m,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
         +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat,
         +sym: Nat, +owner: Nat, +i: Nat, +ls: W.Locals, +m: Nat) ->
  {cycle(limit,1n+n,Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls,m) ==
   one(limit,1n+n,Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls,m,
     again(limit,n,Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,visited(slot(program(Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4})),i,ready(program(Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4}),sym,owner,i,ls)),m)) : S.Value}:
  {==}

# The locals at the loop header, in assignment order.
def entered(+r: W.Slot, sym: Nat, parent: Nat, owner: Nat, declaration: Nat, first: Nat, ls: W.Locals) -> W.Locals:
  +nodes = header(r,2n)
  +types = header(r,3n)
  +symbols = header(r,4n)
  one : W.Locals = W.SetAt{3n,W.Existing{sym,W.RowData{112n,columns()},0n},W.SetAt{7n,rows(symbols),W.SetAt{3n,symbols,ls}}}
  two : W.Locals = W.SetAt{7n,W.Long{owner},W.SetAt{8n,W.Long{parent},W.SetAt{7n,rows(symbols),W.SetAt{4n,symbols,one}}}}
  three : W.Locals = W.SetAt{8n,rows(nodes),W.SetAt{4n,nodes,W.SetAt{8n,rows(types),W.SetAt{4n,types,two}}}}
  four : W.Locals = W.SetAt{9n,W.Long{declaration},W.SetAt{9n,rows(types),W.SetAt{4n,types,three}}}
  W.SetAt{5n,W.Flag{False{}},W.SetAt{4n,W.Full32{first},four}}

# The checks before the loop, in machine order.
def opening(+os: Cmp, sp: Cmp, sc: Cmp, op: Cmp, so: Cmp, +ot: Cmp, kind: Bool, sd: Cmp, +od: Cmp, tag: Bool, public: Bool, small: Cmp,
            +yes: S.Value, +no: S.Value, search: S.Value) -> S.Value:
  Q.load(1n,os,S.choose(S.bit(Cmp.is_lt(sp)),yes,S.choose(S.bit(Cmp.is_lt(sc)),
    Q.load(1n,op,S.choose(S.bit(Cmp.is_ge(so)),
      Q.load(1n,ot,S.choose(S.bit(kind),S.choose(S.bit(Cmp.is_ge(sd)),
        Q.load(1n,od,S.choose(S.bit(tag),Q.load(1n,od,S.choose(S.bit(Bool.not(public)),no,
          Q.load(1n,ot,S.choose(S.bit(Bool.not(Cmp.is_lt(small))),Q.load(1n,ot,Q.load(1n,od,search)),no)))),no)),no),no)),no)),yes)))

def begin(+t: Tables, +sym: Nat, search: S.Value) -> S.Value:
  +ss = symbols(t)
  +ts = types(t)
  +ys = nodes(t)
  +symbol = S.row_at(ss,sym)
  +parent = S.cell(symbol,12n)
  +owner = S.cell(S.row_at(ss,parent),1n)
  +kind = S.row_at(ts,owner)
  +declaration = S.cell(kind,3n)
  +node = S.row_at(ys,declaration)
  opening(Nat.cmp(sym,S.rows(ss)),Z.compare(parent,0n),Z.compare(S.cell(symbol,13n),0n),Nat.cmp(parent,S.rows(ss)),
    Z.compare(owner,0n),Nat.cmp(owner,S.rows(ts)),L.structure(kind),Z.compare(declaration,0n),Nat.cmp(declaration,S.rows(ys)),
    Nat.is_eq(D.wide(S.cell(node,2n)),5n),Nat.is_ne(Bit.single(43n,S.cell(node,1n)),0n),Z.compare(S.cell(kind,7n),0n),
    kept(True{},t),kept(False{},t),search)

def initial(+t: Tables, +a: Addresses, +sym: Nat) -> W.Locals:
  +parent = S.cell(S.row_at(symbols(t),sym),12n)
  +owner = S.cell(S.row_at(symbols(t),parent),1n)
  +declaration = S.cell(S.row_at(types(t),owner),3n)
  entered(program(t,a),sym,parent,owner,declaration,S.cell(S.row_at(nodes(t),declaration),4n),inputs(t,a,sym))

def owner(+t: Tables, sym: Nat) -> Nat:
  +ss = symbols(t)
  S.cell(S.row_at(ss,S.cell(S.row_at(ss,sym),12n)),1n)

def first(+t: Tables, sym: Nat) -> Nat:
  S.cell(S.row_at(nodes(t),S.cell(S.row_at(types(t),owner(t,sym)),3n)),4n)

def search(+t: Tables, +a: Addresses, +sym: Nat, +m: Nat) -> S.Value:
  +n = S.rows(nodes(t))
  cycle(1n+n,n,t,a,sym,owner(t,sym),first(t,sym),initial(t,a,sym),m)

def enter(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
          +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat, +sym: Nat, +m: Nat) ->
  {whole(Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,m) ==
   begin(Of{data,xs,ys,ts,ss},sym,search(Of{data,xs,ys,ts,ss},At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,m)) : S.Value}:
  +t : Tables = Of{data,xs,ys,ts,ss}
  +a : Addresses = At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4}
  +n = S.rows(ys)
  %ended(rounds(n,ready(program(t,a),sym,owner(t,sym),first(t,sym),initial(t,a,sym)),ss,m),m,1n+n) :
    {whole(t,a,sym,m) == begin(t,sym,finish(_,m,1n+n,record(t,ss))) : S.Value}
  {==}

# The fields after the text and the tokens in the callee's view.
def extra(fields: W.Slot) -> W.Slot:
  match fields:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,_,rest}}}: rest
    case _: W.Unknown{}
