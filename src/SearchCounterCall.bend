import Base
import ./BINDINGS.bend as N
import ./Backedge.bend as Edge
import ./Bits.bend as B
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./RowBranch.bend as J
import ./RowChoice.bend as Ch
import ./RowFlow.bend as Flow
import ./RowMatch.bend as M
import ./RowRange.bend as D
import ./SearchCounter.bend as Q
import ./SearchCounterRun.bend as X
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# The compiled search.
def ready(+r: W.Slot,+x: Nat,+i: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Flag{False{}},W.SetAt{10n,r,W.SetAt{9n,W.Frame{0n},W.SetAt{8n,W.Frame{0n},
    W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Long{i},W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Long{x},
      W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{x},W.SetAt{0n,r,ls}}}}}}}}}}}}

def miss() -> W.Code:
  W.Step{W.Boundary64{True{},0n},W.Step{W.Set{3n},W.Step{W.Get{11n},W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}}}}}

# The loop of the search. A caller of this code has other instructions
# around it, so the loop comes from the called body.
def ops() -> W.Code:
  Edge.body(N.refer_code())

def turns(+n: Nat,ls: W.Locals,copied: W.Slot,+m: Nat) -> W.Flow:
  init : W.State = W.Copying{W.Saved{},24n,copied}
  W.copy_rounds(n,ops(),W.copy_step(n,ops(),ls,init,m),m)

def finish(+total: Nat,f: W.Flow,+m: Nat) -> S.Value:
  W.search_result(W.leave(Flow.execute(True{},miss(),W.leave(f),m,total)),3n,8n)

def attempt(n: Nat,+r: W.Slot,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+ls: W.Locals,+copied: W.Slot,+m: Nat) -> S.Value:
  finish(1n+S.rows(t),turns(n,ready(r,x,i,ls),copied,m),m)

def advanced(+r: W.Slot,+rows: Nat,+first: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+ls: W.Locals) -> W.Locals:
  +table : W.Slot = W.Rows{first,24n,X.columns(),t}
  W.SetAt{6n,W.Long{D.next(i)},W.SetAt{13n,W.row_pointer(first,24n,X.columns(),t,i),W.SetAt{12n,W.Frame{0n},
    W.SetAt{7n,W.Long{S.rows(t)},W.SetAt{5n,table,W.SetAt{12n,W.Header{rows,table},ready(r,x,i,ls)}}}}}}

def after(k: Nat,+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
          +x: Nat,+i: Nat,+ls: W.Locals,+m: Nat) -> S.Value:
  +r = X.receiver(record,X.cells(header,data,rows,first,n,xs,t))
  attempt(k,r,t,x,D.next(i),advanced(r,rows,first,t,x,i,ls),W.project(X.columns(),S.row_at(t,i)),m)

def step(+k: Nat,+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
         +x: Nat,+i: Nat,+ls: W.Locals,+copied: W.Slot,+m: Nat) ->
  {attempt(1n+k,X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),t,x,i,ls,copied,m) ==
   J.one(J.Copied{},False{},i,S.rows(t),t,Q.query(x),after(k,record,header,data,rows,first,n,xs,t,x,i,ls,m)) : S.Value}:
  {==}

# Remaining backedges. The test can still leave when none are left.
def scanned(n: Nat,+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n1: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
            +x: Nat,+i: Nat,+ls: W.Locals,+copied: W.Slot,+m: Nat) ->
  {attempt(n,X.receiver(record,X.cells(header,data,rows,first,n1,xs,t)),t,x,i,ls,copied,m) ==
   D.run(1n+n,S.Modulo{m},False{},i,S.rows(t),t,Q.query(x)) : S.Value}:
  match n:
    case 0n:
      %J.agrees(J.Copied{},False{},i,S.rows(t),t,Q.query(x),S.Fault{}) :
        {attempt(0n,X.receiver(record,X.cells(header,data,rows,first,n1,xs,t)),t,x,i,ls,copied,m) == _ : S.Value}
      {==}
    case 1n+j:
      +k = j
      +r = X.receiver(record,X.cells(header,data,rows,first,n1,xs,t))
      ih = scanned(k,record,header,data,rows,first,n1,xs,t,x,D.next(i),advanced(r,rows,first,t,x,i,ls),W.project(X.columns(),S.row_at(t,i)),m)
      +more = after(k,record,header,data,rows,first,n1,xs,t,x,i,ls,m)
      %ih : {attempt(1n+k,r,t,x,i,ls,copied,m) == D.enter(False{},i,S.rows(t),t,Q.query(x),_) : S.Value}
      %J.agrees(J.Copied{},False{},i,S.rows(t),t,Q.query(x),more) : {attempt(1n+k,r,t,x,i,ls,copied,m) == _ : S.Value}
      step(k,record,header,data,rows,first,n1,xs,t,x,i,ls,copied,m)

# The locals when the loop is entered.
def before(+r: W.Slot,+rows: Nat,+first: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+args: W.Locals) -> W.Locals:
  +table : W.Slot = W.Rows{first,24n,X.columns(),t}
  W.SetAt{7n,W.Long{S.rows(t)},W.SetAt{6n,W.Long{0n},W.SetAt{5n,table,W.SetAt{12n,W.Header{rows,table},W.SetAt{10n,r,
    W.SetAt{11n,W.Flag{False{}},W.SetAt{4n,W.Long{x},W.SetAt{10n,r,
      W.SetAt{9n,W.Frame{0n},W.SetAt{9n,W.Frame{24n},W.SetAt{8n,W.Frame{0n},args}}}}}}}}}}}

def guard(+x: Nat,rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(x,0n))),rest,S.Good{S.Limit{True{},0n}})

def opened(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
            +x: Nat,+statics: W.Locals,+m: Nat) ->
  {W.search_run(X.cut(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,statics),m,1n+S.rows(t)) ==
   guard(x,finish(1n+S.rows(t),Flow.execute(True{},W.End{},turns(S.rows(t),
     ready(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,0n,
       before(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),rows,first,t,x,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,statics))),
     W.Unknown{},m),m,1n+S.rows(t)),m)) : S.Value}:
  {==}

def rejected(+order: Cmp,+rest: S.Value,+q: M.Query) ->
  {S.choose(S.bit(Cmp.is_ge(order)),rest,S.Good{M.fallback(q)}) == Ch.reject(Cmp.is_lt(order),q,rest) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def searched(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
             +x: Nat,+statics: W.Locals,+m: Nat) ->
  {W.search_run(X.cut(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,statics),m,1n+S.rows(t)) ==
   Q.search(S.Modulo{m},t,x) : S.Value}:
  +r = X.receiver(record,X.cells(header,data,rows,first,n,xs,t))
  +inputs = X.args(r,x,statics)
  +run = W.search_run(X.cut(W.search_parts(N.refer_code())),3n,8n,inputs,m,1n+S.rows(t))
  +ls = before(r,rows,first,t,x,inputs)
  +flow = turns(S.rows(t),ready(r,x,0n,ls),W.Unknown{},m)
  +scan = D.run(1n+S.rows(t),S.Modulo{m},False{},0n,S.rows(t),t,Q.query(x))
  %rejected(Z.compare(x,0n),scan,Q.query(x)) : {run == _ : S.Value}
  %scanned(S.rows(t),record,header,data,rows,first,n,xs,t,x,0n,ls,W.Unknown{},m) : {run == guard(x,_) : S.Value}
  %Flow.ended(True{},flow,m,1n+S.rows(t)) : {run == guard(x,finish(1n+S.rows(t),_,m)) : S.Value}
  opened(record,header,data,rows,first,n,xs,t,x,statics,m)


# The text of both ends.
def same_text(+n: Nat,+x: Nat,+header: Nat,fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {S.concat(F.text(X.calls(n,x,header)),Q.closing()) == Q.text(n,x) : List<&2,Nat>}:
  +rest : P.Parts = P.ClosingBytes{Q.closing()}
  %Equal.sym(List<&2,Nat>,S.concat(F.text(X.calls(n,x,header)),P.text(rest)),P.text(F.ordered(X.calls(n,x,header),rest)),F.in_order(X.calls(n,x,header),rest)) :
    {_ == Q.text(n,x) : List<&2,Nat>}
  +a = B.low(64n,n)
  +b = B.low(64n,x)
  +between = S.concat(Q.equals(),S.concat(Q.address(),Q.value()))
  %Equal.sym(Nat,a,n,fn) : {S.concat(Q.front(),S.concat(S.signed_digits(_),S.concat(between,S.concat(S.signed_digits(b),Q.closing())))) == Q.text(n,x) : List<&2,Nat>}
  %Equal.sym(Nat,b,x,fx) : {S.concat(Q.front(),S.concat(S.signed_digits(n),S.concat(between,S.concat(S.signed_digits(_),Q.closing())))) == Q.text(n,x) : List<&2,Nat>}
  {==}

# The text of an end is a variable here, so its calls are not evaluated.
def shown(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+m: Nat,
          +end: W.Ended,+ys: List<&2,Nat>,+next: Nat,done: {W.field_result_of(end,xs,m) == P.result(xs,ys) : S.Value}) ->
  {W.counted_result(W.Counted{S.word(n),X.lent(record,header,rows,first,next,t),end},xs,m,9n,0n,Q.entry(xs,n,t)) ==
   S.Good{S.Pair{S.Word{n},Q.body(xs,ys,next,t)}} : S.Value}:
  %Equal.sym(S.Value,W.field_result_of(end,xs,m),P.result(xs,ys),done) :
    {S.apply(~S.pair,S.word(n),S.update(_,S.update(S.word(next),Q.entry(xs,n,t),9n),0n)) == S.Good{S.Pair{S.Word{n},Q.body(xs,ys,next,t)}} : S.Value}
  {==}

def respelled(+v: S.Value,+ys: List<&2,Nat>,+zs: List<&2,Nat>,+xs: List<&2,Nat>,same: {ys == zs : List<&2,Nat>},
              done: {v == P.result(xs,ys) : S.Value}) -> {v == P.result(xs,zs) : S.Value}:
  %same : {v == P.result(xs,_) : S.Value}
  done

def ended(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,+m: Nat,fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {W.counted_result(X.ending(record,header,rows,first,n,t,x),xs,m,9n,0n,Q.entry(xs,n,t)) == S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)} : S.Value}:
  shown(record,header,rows,first,n,xs,t,m,W.Ended{F.slots(T.writer0(),X.calls(n,x,header)),P.result(Nil{},Q.closing())},Q.text(n,x),S.sum(64n,n,1n),
    respelled(W.field_result_of(W.Ended{F.slots(T.writer0(),X.calls(n,x,header)),P.result(Nil{},Q.closing())},xs,m),
      S.concat(F.text(X.calls(n,x,header)),Q.closing()),Q.text(n,x),xs,same_text(n,x,header,fn,fx),
      F.finished(W.Ended{F.slots(T.writer0(),X.calls(n,x,header)),P.result(Nil{},Q.closing())},X.calls(n,x,header),T.writer0(),Q.closing(),xs,m,
        {==},Caller.written(X.calls(n,x,header),m))))

def left(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+y: Nat,+m: Nat) ->
  {W.counted_result(X.leaving(record,header,rows,first,n,t,y),xs,m,9n,0n,Q.entry(xs,n,t)) == S.Good{S.Pair{S.Word{y},Q.body(xs,Nil{},n,t)}} : S.Value}:
  {==}

def reads(b: Bool,+one: W.Counted,+two: W.Counted,+xs: List<&2,Nat>,+m: Nat,+record: S.Value,+p: S.Atom,+q: S.Atom,
          a: {W.counted_result(one,xs,m,9n,0n,record) == S.Good{p} : S.Value},c: {W.counted_result(two,xs,m,9n,0n,record) == S.Good{q} : S.Value}) ->
  {W.counted_result(Bool.pick(W.Counted,b,one,two),xs,m,9n,0n,record) == S.Good{Bool.pick(S.Atom,b,p,q)} : S.Value}:
  match b:
    case True{}: a
    case False{}: c

# The code and its locals are variables while the two answers are read.
def numbered(hit: Bool,+y: Nat,+code: W.Code,+ls: W.Locals,+m: Nat,+xs: List<&2,Nat>,+record: S.Value,+one: W.Counted,+two: W.Counted,
             +p: S.Atom,+q: S.Atom,prefix: {W.field_prefix(W.get(ls,0n)) == xs : List<&2,Nat>},
             yes: {W.searched_writes(code,3n,8n,ls,m,N.room(),W.Long{y}) == one : W.Counted},
             no: {W.searched_writes(code,3n,8n,ls,m,N.room(),W.Limit{True{},0n}) == two : W.Counted},
             a: {W.counted_result(one,xs,m,9n,0n,record) == S.Good{p} : S.Value},
             c: {W.counted_result(two,xs,m,9n,0n,record) == S.Good{q} : S.Value}) ->
  {W.searched_number(S.Good{Q.given(hit,y)},code,3n,8n,ls,m,N.room(),9n,0n,record) == S.Good{Bool.pick(S.Atom,hit,p,q)} : S.Value}:
  match hit:
    case True{}:
      %Equal.sym(List<&2,Nat>,W.field_prefix(W.get(ls,0n)),xs,prefix) :
        {W.counted_result(W.searched_writes(code,3n,8n,ls,m,N.room(),W.Long{y}),_,m,9n,0n,record) == S.Good{p} : S.Value}
      %Equal.sym(W.Counted,W.searched_writes(code,3n,8n,ls,m,N.room(),W.Long{y}),one,yes) : {W.counted_result(_,xs,m,9n,0n,record) == S.Good{p} : S.Value}
      a
    case False{}:
      %Equal.sym(List<&2,Nat>,W.field_prefix(W.get(ls,0n)),xs,prefix) :
        {W.counted_result(W.searched_writes(code,3n,8n,ls,m,N.room(),W.Limit{True{},0n}),_,m,9n,0n,record) == S.Good{q} : S.Value}
      %Equal.sym(W.Counted,W.searched_writes(code,3n,8n,ls,m,N.room(),W.Limit{True{},0n}),two,no) : {W.counted_result(_,xs,m,9n,0n,record) == S.Good{q} : S.Value}
      c

def outcomes(hit: Bool,+y: Nat,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {S.Good{Bool.pick(S.Atom,hit,Bool.pick(S.Atom,Q.negative(y),Q.written(xs,n,S.sum(64n,n,1n),t,x),S.Pair{S.Word{y},Q.body(xs,Nil{},n,t)}),Q.written(xs,n,S.sum(64n,n,1n),t,x))} ==
   S.Good{Q.outcome(Q.given(hit,y),xs,n,t,x)} : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def written(+hit: Bool,+y: Nat,+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
  +x: Nat,+pics: N.Images,+m: Nat,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {W.searched_number(S.Good{Q.given(hit,y)},X.writes(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),9n,0n,Q.entry(xs,n,t)) == S.Good{Q.outcome(Q.given(hit,y),xs,n,t,x)} : S.Value}:
  Equal.trans(S.Value,W.searched_number(S.Good{Q.given(hit,y)},X.writes(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),9n,0n,Q.entry(xs,n,t)),
    S.Good{Bool.pick(S.Atom,hit,Bool.pick(S.Atom,Q.negative(y),Q.written(xs,n,S.sum(64n,n,1n),t,x),S.Pair{S.Word{y},Q.body(xs,Nil{},n,t)}),Q.written(xs,n,S.sum(64n,n,1n),t,x))},
    S.Good{Q.outcome(Q.given(hit,y),xs,n,t,x)},
    numbered(hit,y,X.writes(W.search_parts(N.refer_code())),X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,xs,Q.entry(xs,n,t),Bool.pick(W.Counted,Q.negative(y),X.ending(record,header,rows,first,n,t,x),X.leaving(record,header,rows,first,n,t,y)),X.ending(record,header,rows,first,n,t,x),
      Bool.pick(S.Atom,Q.negative(y),Q.written(xs,n,S.sum(64n,n,1n),t,x),S.Pair{S.Word{y},Q.body(xs,Nil{},n,t)}),Q.written(xs,n,S.sum(64n,n,1n),t,x),{==},
      X.hits(record,header,data,rows,first,n,xs,t,x,pics,m,y),X.misses(record,header,data,rows,first,n,xs,t,x,pics,m),
      reads(Q.negative(y),X.ending(record,header,rows,first,n,t,x),X.leaving(record,header,rows,first,n,t,y),xs,m,Q.entry(xs,n,t),Q.written(xs,n,S.sum(64n,n,1n),t,x),S.Pair{S.Word{y},Q.body(xs,Nil{},n,t)},
        ended(record,header,rows,first,n,xs,t,x,m,fn,fx),left(record,header,rows,first,n,xs,t,y,m)),
      ended(record,header,rows,first,n,xs,t,x,m,fn,fx)),
    outcomes(hit,y,xs,n,t,x))

def both(+v: S.Value,ok: Q.Answers(v),+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
  +x: Nat,+up: G.Env,+pics: N.Images,+m: Nat,
         +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {W.searched_number(v,X.writes(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),9n,0n,Q.entry(xs,n,t)) == E.follows(v,xs,n,t,x,up,m) : S.Value}:
  match v ok:
    case S.Fault{} ok: {==}
    case S.Good{+atom} ok:
      (hit,(y,same)) = ok
      +hit = hit
      +y = y
      %Equal.sym(S.Atom,atom,Q.given(hit,y),same) :
        {W.searched_number(S.Good{_},X.writes(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),9n,0n,Q.entry(xs,n,t)) == E.follows(S.Good{_},xs,n,t,x,up,m) : S.Value}
      Equal.trans(S.Value,W.searched_number(S.Good{Q.given(hit,y)},X.writes(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),9n,0n,Q.entry(xs,n,t)),
        S.Good{Q.outcome(Q.given(hit,y),xs,n,t,x)},E.follows(S.Good{Q.given(hit,y)},xs,n,t,x,up,m),
        written(hit,y,record,header,data,rows,first,n,xs,t,x,pics,m,fn,fx),
        Equal.sym(S.Value,E.follows(S.Good{Q.given(hit,y)},xs,n,t,x,up,m),S.Good{Q.outcome(Q.given(hit,y),xs,n,t,x)},E.answered(hit,y,xs,n,t,x,up,m,fn,fx)))

# The machine and the source as two stages.
def split(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
  +x: Nat,+pics: N.Images,+m: Nat) ->
  {W.search_counter(N.refer_code(),X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),t,9n,0n,Q.entry(xs,n,t)) ==
   S.within(W.keeps(X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),X.cut(W.search_parts(N.refer_code()))),W.searched_number(W.search_run(X.cut(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,1n+S.rows(t)),X.writes(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),9n,0n,Q.entry(xs,n,t))) : S.Value}:
  {==}

def kept(+r: W.Slot,+x: Nat,+pics: N.Images) ->
  {W.keeps(X.args(r,x,N.statics(pics)),X.cut(W.search_parts(N.refer_code()))) == True{} : Bool}:
  {==}

def allowed(b: Bool,+v: S.Value,+w: S.Value,yes: {b == True{} : Bool},same: {v == w : S.Value}) -> {S.within(b,v) == w : S.Value}:
  %Equal.sym(Bool,b,True{},yes) : {S.within(_,v) == w : S.Value}
  same

# Every fact holds for closed programs, so they are joined as variables.
def linked(+whole: S.Value,+source: S.Value,+keep: Bool,+one: S.Value,+two: S.Value,
           a: {whole == S.within(keep,one) : S.Value},b: {keep == True{} : Bool},c: {one == two : S.Value},d: {source == two : S.Value}) ->
  {whole == source : S.Value}:
  %Equal.sym(S.Value,source,two,d) : {whole == _ : S.Value}
  %Equal.sym(S.Value,whole,S.within(keep,one),a) : {_ == two : S.Value}
  allowed(keep,one,two,b,c)

def searches(+found: S.Value,+answer: S.Value,+code: W.Code,+ls: W.Locals,+m: Nat,+record: S.Value,+goal: S.Value,
             same: {found == answer : S.Value},
             done: {W.searched_number(answer,code,3n,8n,ls,m,N.room(),9n,0n,record) == goal : S.Value}) ->
  {W.searched_number(found,code,3n,8n,ls,m,N.room(),9n,0n,record) == goal : S.Value}:
  %Equal.sym(S.Value,found,answer,same) : {W.searched_number(_,code,3n,8n,ls,m,N.room(),9n,0n,record) == goal : S.Value}
  done

def machine(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
  +x: Nat,+up: G.Env,+pics: N.Images,+m: Nat,
             +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {W.search_counter(N.refer_code(),X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),t,9n,0n,Q.entry(xs,n,t)) == E.follows(Q.search(S.Modulo{m},t,x),xs,n,t,x,up,m) : S.Value}:
  linked(W.search_counter(N.refer_code(),X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),t,9n,0n,Q.entry(xs,n,t)),E.follows(Q.search(S.Modulo{m},t,x),xs,n,t,x,up,m),W.keeps(X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),X.cut(W.search_parts(N.refer_code()))),
    W.searched_number(W.search_run(X.cut(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,1n+S.rows(t)),X.writes(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),9n,0n,Q.entry(xs,n,t)),E.follows(Q.search(S.Modulo{m},t,x),xs,n,t,x,up,m),split(record,header,data,rows,first,n,xs,t,x,pics,m),
    kept(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,pics),
    searches(W.search_run(X.cut(W.search_parts(N.refer_code())),3n,8n,X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,1n+S.rows(t)),Q.search(S.Modulo{m},t,x),X.writes(W.search_parts(N.refer_code())),X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,Q.entry(xs,n,t),E.follows(Q.search(S.Modulo{m},t,x),xs,n,t,x,up,m),
      searched(record,header,data,rows,first,n,xs,t,x,N.statics(pics),m),
      both(Q.search(S.Modulo{m},t,x),Q.answers(S.Modulo{m},t,x),record,header,data,rows,first,n,xs,t,x,up,pics,m,fn,fx)),
    {==})

def compiled(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,
  +x: Nat,+up: G.Env,+pics: N.Images,+m: Nat,
             +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {W.search_counter(N.refer_code(),X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),t,9n,0n,Q.entry(xs,n,t)) == G.eval(N.refer(),E.env(xs,n,t,x,up),S.Modulo{m}) : S.Value}:
  Equal.trans(S.Value,W.search_counter(N.refer_code(),X.args(X.receiver(record,X.cells(header,data,rows,first,n,xs,t)),x,N.statics(pics)),m,N.room(),t,9n,0n,Q.entry(xs,n,t)),E.follows(Q.search(S.Modulo{m},t,x),xs,n,t,x,up,m),G.eval(N.refer(),E.env(xs,n,t,x,up),S.Modulo{m}),
    machine(record,header,data,rows,first,n,xs,t,x,up,pics,m,fn,fx),
    Equal.sym(S.Value,G.eval(N.refer(),E.env(xs,n,t,x,up),S.Modulo{m}),E.follows(Q.search(S.Modulo{m},t,x),xs,n,t,x,up,m),E.source(xs,n,t,x,up,m)))
