import Base
import ./BINDINGS.bend as N
import ./ArrayRef.bend as A
import ./ArrayRefCode.bend as K
import ./ArrayRefQuery.bend as Z
import ./ArrayRefRun.bend as R
import ./ArrayRefSource.bend as Source
import ./Bits.bend as B
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./ImageTypeRule.bend as I
import ./Parts.bend as Parts
import ./SearchCounter.bend as Q
import ./SearchCounterCall.bend as H
import ./SearchCounterRun.bend as X
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./SizeReturn.bend as Rows
import ./Target.bend as T
import ./Wasm.bend as W

# The text of the first writer. The two numbers are variables here.
def grouped(+d: List<&2,Nat>,+e: List<&2,Nat>) ->
  {S.concat(S.concat(S.concat(Q.front(),S.concat(d,A.zero())),S.concat(Q.value(),S.concat(d,Q.equals()))),S.concat(A.opening(),S.concat(Q.value(),S.concat(e,A.base())))) ==
   S.concat(Q.front(),S.concat(d,S.concat(S.concat(A.zero(),Q.value()),S.concat(d,S.concat(S.concat(Q.equals(),S.concat(A.opening(),Q.value())),S.concat(e,A.base())))))) : List<&2,Nat>}:
  +c = S.concat(A.opening(),S.concat(Q.value(),S.concat(e,A.base())))
  +b = S.concat(Q.value(),S.concat(d,Q.equals()))
  +goal = S.concat(Q.front(),S.concat(d,S.concat(S.concat(A.zero(),Q.value()),S.concat(d,S.concat(Q.equals(),c)))))
  %Equal.sym(List<&2,Nat>,S.concat(S.concat(S.concat(Q.front(),S.concat(d,A.zero())),b),c),S.concat(S.concat(Q.front(),S.concat(d,A.zero())),S.concat(b,c)),Parts.assoc(S.concat(Q.front(),S.concat(d,A.zero())),b,c)) :
    {_ == goal : List<&2,Nat>}
  %Equal.sym(List<&2,Nat>,S.concat(S.concat(d,A.zero()),S.concat(b,c)),S.concat(d,S.concat(A.zero(),S.concat(b,c))),Parts.assoc(d,A.zero(),S.concat(b,c))) :
    {S.concat(Q.front(),_) == goal : List<&2,Nat>}
  %Equal.sym(List<&2,Nat>,S.concat(S.concat(d,Q.equals()),c),S.concat(d,S.concat(Q.equals(),c)),Parts.assoc(d,Q.equals(),c)) :
    {S.concat(Q.front(),S.concat(d,S.concat(A.zero(),S.concat(Q.value(),_)))) == goal : List<&2,Nat>}
  {==}

def same_text(+n: Nat,+x: Nat,+header: Nat,fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {S.concat(F.text(R.calls(n,x,header)),A.base()) == A.text(n,x) : List<&2,Nat>}:
  +rest : P.Parts = P.ClosingBytes{A.base()}
  %Equal.sym(List<&2,Nat>,S.concat(F.text(R.calls(n,x,header)),P.text(rest)),P.text(F.ordered(R.calls(n,x,header),rest)),F.in_order(R.calls(n,x,header),rest)) :
    {_ == A.text(n,x) : List<&2,Nat>}
  +a = B.low(64n,n)
  +b = B.low(64n,x)
  +middle = S.concat(A.zero(),Q.value())
  +between = S.concat(Q.equals(),S.concat(A.opening(),Q.value()))
  %Equal.sym(Nat,a,n,fn) : {S.concat(Q.front(),S.concat(S.signed_digits(_),S.concat(middle,S.concat(S.signed_digits(_),S.concat(between,S.concat(S.signed_digits(b),A.base())))))) == A.text(n,x) : List<&2,Nat>}
  %Equal.sym(Nat,b,x,fx) : {S.concat(Q.front(),S.concat(S.signed_digits(n),S.concat(middle,S.concat(S.signed_digits(n),S.concat(between,S.concat(S.signed_digits(_),A.base())))))) == A.text(n,x) : List<&2,Nat>}
  Equal.sym(List<&2,Nat>,A.text(n,x),S.concat(Q.front(),S.concat(S.signed_digits(n),S.concat(middle,S.concat(S.signed_digits(n),S.concat(between,S.concat(S.signed_digits(x),A.base())))))),
    grouped(S.signed_digits(n),S.signed_digits(x)))

def ended(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+os: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,+m: Nat,fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {W.counted_result(R.ending(record,header,rows,first,n,t,x),os,m,9n,0n,Q.entry(os,n,t)) == S.Good{A.stored(os,n,t,x)} : S.Value}:
  H.shown(record,header,rows,first,n,os,t,m,W.Ended{F.slots(T.writer0(),R.calls(n,x,header)),P.result(Nil{},A.base())},A.text(n,x),S.sum(64n,n,1n),
    H.respelled(W.field_result_of(W.Ended{F.slots(T.writer0(),R.calls(n,x,header)),P.result(Nil{},A.base())},os,m),
      S.concat(F.text(R.calls(n,x,header)),A.base()),A.text(n,x),os,same_text(n,x,header,fn,fx),
      F.finished(W.Ended{F.slots(T.writer0(),R.calls(n,x,header)),P.result(Nil{},A.base())},R.calls(n,x,header),T.writer0(),A.base(),os,m,
        {==},Caller.written(R.calls(n,x,header),m))))

# The rule of the first writer, with its program and locals as variables.
def observed(+code: W.Code,+ls: W.Locals,+m: Nat,+out: W.Counted,+os: List<&2,Nat>,+record: S.Value,+v: S.Value,
             prefix: {W.field_prefix(W.get(ls,0n)) == os : List<&2,Nat>},
             run: {W.lending_counted(code,ls,m,N.room()) == out : W.Counted},
             ok: {W.counted_result(out,os,m,9n,0n,record) == v : S.Value}) ->
  {W.lending_counter(code,ls,m,N.room(),9n,0n,record) == v : S.Value}:
  %Equal.sym(List<&2,Nat>,W.field_prefix(W.get(ls,0n)),os,prefix) : {W.counted_result(W.lending_counted(code,ls,m,N.room()),_,m,9n,0n,record) == v : S.Value}
  %Equal.sym(W.Counted,W.lending_counted(code,ls,m,N.room()),out,run) : {W.counted_result(_,os,m,9n,0n,record) == v : S.Value}
  ok

def separate() -> {Bool.not(Bool.or(W.assigns(W.first_writer(K.chosen(K.cut()),4n),0n),W.assigns(W.first_writer(K.chosen(K.cut()),4n),1n))) == True{} : Bool}:
  {==}

# The runner of the first writer, one step for any code and locals.
def started(+yes: W.Code,+code: W.Code,+ls: W.Locals,+ms: W.Locals,+m: Nat,+room: Nat,+key: Nat,+out: Nat,+record: S.Value,
            a: {W.renamed(yes) == code : W.Code},b: {W.SetAt{0n,W.get(ls,1n),ls} == ms : W.Locals}) ->
  {W.first_counter(yes,ls,m,room,key,out,record) ==
   S.within(Bool.not(Bool.or(W.assigns(yes,0n),W.assigns(yes,1n))),W.lending_counter(code,ms,m,room,key,out,record)) : S.Value}:
  %a : {W.first_counter(yes,ls,m,room,key,out,record) ==
   S.within(Bool.not(Bool.or(W.assigns(yes,0n),W.assigns(yes,1n))),W.lending_counter(_,ms,m,room,key,out,record)) : S.Value}
  %b : {W.first_counter(yes,ls,m,room,key,out,record) ==
   S.within(Bool.not(Bool.or(W.assigns(yes,0n),W.assigns(yes,1n))),W.lending_counter(W.renamed(yes),_,m,room,key,out,record)) : S.Value}
  {==}

def opened(+owner: W.Slot,+receiver: W.Slot,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat,+record: S.Value) ->
  {W.first_counter(W.first_writer(K.chosen(K.cut()),4n),K.args(owner,receiver,i,x,pics),m,N.room(),9n,0n,record) ==
   S.within(Bool.not(Bool.or(W.assigns(W.first_writer(K.chosen(K.cut()),4n),0n),W.assigns(W.first_writer(K.chosen(K.cut()),4n),1n))),
     W.lending_counter(R.code(),W.SetAt{0n,receiver,K.args(owner,receiver,i,x,pics)},m,N.room(),9n,0n,record)) : S.Value}:
  started(W.first_writer(K.chosen(K.cut()),4n),R.code(),K.args(owner,receiver,i,x,pics),W.SetAt{0n,receiver,K.args(owner,receiver,i,x,pics)},m,N.room(),9n,0n,record,{==},{==})

def writes(+data: Nat,+os: List<&2,Nat>,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {W.first_counter(W.first_writer(K.chosen(K.cut()),4n),K.args(W.Record{p,0n,held},X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),m,N.room(),9n,0n,Q.entry(os,n,t)) == S.Good{A.stored(os,n,t,x)} : S.Value}:
  Equal.trans(S.Value,W.first_counter(W.first_writer(K.chosen(K.cut()),4n),K.args(W.Record{p,0n,held},X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),m,N.room(),9n,0n,Q.entry(os,n,t)),
    S.within(Bool.not(Bool.or(W.assigns(W.first_writer(K.chosen(K.cut()),4n),0n),W.assigns(W.first_writer(K.chosen(K.cut()),4n),1n))),
      W.lending_counter(R.code(),R.given(data,os,p,held,record,header,rows,first,n,t,x,i,pics),m,N.room(),9n,0n,Q.entry(os,n,t))),
    S.Good{A.stored(os,n,t,x)},
    opened(W.Record{p,0n,held},X.receiver(record,X.cells(header,data,rows,first,n,os,t)),x,i,pics,m,Q.entry(os,n,t)),
    H.allowed(Bool.not(Bool.or(W.assigns(W.first_writer(K.chosen(K.cut()),4n),0n),W.assigns(W.first_writer(K.chosen(K.cut()),4n),1n))),
      W.lending_counter(R.code(),R.given(data,os,p,held,record,header,rows,first,n,t,x,i,pics),m,N.room(),9n,0n,Q.entry(os,n,t)),S.Good{A.stored(os,n,t,x)},separate(),
      observed(R.code(),R.given(data,os,p,held,record,header,rows,first,n,t,x,i,pics),m,R.ending(record,header,rows,first,n,t,x),os,Q.entry(os,n,t),S.Good{A.stored(os,n,t,x)},{==},
        R.counted(data,os,p,held,record,header,rows,first,n,t,x,i,pics,m),ended(record,header,rows,first,n,os,t,x,m,fn,fx))))

# The columns of a record in memory.
def fields(s: W.Slot) -> W.Slot:
  match s:
    case W.Record{_,_,cs}: cs
    case _: W.Unknown{}

# The same writes for any owner. The owner stays a variable, so no checker
# runs the program to compare the two.
def owned(+owner: W.Slot,+data: Nat,+os: List<&2,Nat>,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat,
          same: {owner == W.Record{p,0n,held} : W.Slot},+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {W.first_counter(W.first_writer(K.chosen(K.cut()),4n),K.args(owner,X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),m,N.room(),9n,0n,Q.entry(os,n,t)) == S.Good{A.stored(os,n,t,x)} : S.Value}:
  %Equal.sym(W.Slot,owner,W.Record{p,0n,held},same) : {W.first_counter(W.first_writer(K.chosen(K.cut()),4n),K.args(_,X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),m,N.room(),9n,0n,Q.entry(os,n,t)) == S.Good{A.stored(os,n,t,x)} : S.Value}
  writes(data,os,p,held,record,header,rows,first,n,t,x,i,pics,m,fn,fx)

# The parts of the caller, all variables here.
def joined(+whole: S.Value,+source: S.Value,+r: I.Reply,+found: S.Value,+one: S.Value,+two: S.Value,+yes: S.Value,+no: S.Value,+xs: List<&2,List<&2,Nat>>,
           cut: {whole == W.queried_result(found,one,two) : S.Value},a: {found == I.value(xs,r) : S.Value},b: {one == yes : S.Value},c: {two == no : S.Value},
           from: {source == A.selected(r,xs,yes,no) : S.Value}) ->
  {whole == source : S.Value}:
  %Equal.sym(S.Value,whole,W.queried_result(found,one,two),cut) : {_ == source : S.Value}
  %Equal.sym(S.Value,source,A.selected(r,xs,yes,no),from) : {W.queried_result(found,one,two) == _ : S.Value}
  Z.selects(r,found,one,two,yes,no,xs,a,b,c)

# The two cuts of a caller, for any code. Its parts stay variables, so
# joining them runs none of them.
def parted(+cut: W.Asked,+second: W.Second,+query: W.Code,+yes: W.Code,+b: Nat,+body: W.Code,+r: Nat,+ids: List<&2,W.Immediate>,+ls: W.Locals,+h: W.Locals,+g: W.Locals,+m: Nat,+room: Nat,+rows: List<&2,List<&2,Nat>>,+links: List<&2,List<&2,Nat>>,+cache: Nat,+program: S.Value,+table: List<&2,List<&2,Nat>>,+key: Nat,+out: Nat,+record: S.Value,
           cuts: {cut == W.Asked{query,yes} : W.Asked},send: {second == W.Second{b,body} : W.Second},
           asks: {W.SetAt{1n,W.Unknown{},ls} == h : W.Locals},gives: {W.SetAt{1n,W.get(ls,b),W.SetAt{0n,W.get(ls,1n),W.shared(ls)}} == g : W.Locals}) ->
  {W.queried_run(cut,second,r,ids,ls,m,room,rows,links,cache,program,table,key,out,record) == W.queried_result(W.nested_queries(query,h,m,ids,rows,cache,program,links),W.first_counter(W.first_writer(yes,r),ls,m,room,key,out,record),W.search_counter(body,g,m,room,table,key,out,record)) : S.Value}:
  %Equal.sym(W.Asked,cut,W.Asked{query,yes},cuts) : {W.queried_run(_,second,r,ids,ls,m,room,rows,links,cache,program,table,key,out,record) == W.queried_result(W.nested_queries(query,h,m,ids,rows,cache,program,links),W.first_counter(W.first_writer(yes,r),ls,m,room,key,out,record),W.search_counter(body,g,m,room,table,key,out,record)) : S.Value}
  %Equal.sym(W.Second,second,W.Second{b,body},send) : {W.queried_run(W.Asked{query,yes},_,r,ids,ls,m,room,rows,links,cache,program,table,key,out,record) == W.queried_result(W.nested_queries(query,h,m,ids,rows,cache,program,links),W.first_counter(W.first_writer(yes,r),ls,m,room,key,out,record),W.search_counter(body,g,m,room,table,key,out,record)) : S.Value}
  %asks : {W.queried_run(W.Asked{query,yes},W.Second{b,body},r,ids,ls,m,room,rows,links,cache,program,table,key,out,record) == W.queried_result(W.nested_queries(query,_,m,ids,rows,cache,program,links),W.first_counter(W.first_writer(yes,r),ls,m,room,key,out,record),W.search_counter(body,g,m,room,table,key,out,record)) : S.Value}
  %gives : {W.queried_run(W.Asked{query,yes},W.Second{b,body},r,ids,ls,m,room,rows,links,cache,program,table,key,out,record) == W.queried_result(W.nested_queries(query,W.SetAt{1n,W.Unknown{},ls},m,ids,rows,cache,program,links),W.first_counter(W.first_writer(yes,r),ls,m,room,key,out,record),W.search_counter(body,_,m,room,table,key,out,record)) : S.Value}
  {==}

def opens(+code: W.Code,+first: W.Code,+second: W.Code,+query: W.Code,+yes: W.Code,+b: Nat,+body: W.Code,+r: Nat,+ids: List<&2,W.Immediate>,+ls: W.Locals,+h: W.Locals,+g: W.Locals,+m: Nat,+room: Nat,+rows: List<&2,List<&2,Nat>>,+links: List<&2,List<&2,Nat>>,+cache: Nat,+program: S.Value,+table: List<&2,List<&2,Nat>>,+key: Nat,+out: Nat,+record: S.Value,
          whole: {code == W.Block{W.Block{first,second},W.Step{W.Get{r},W.End{}}} : W.Code},
          cuts: {W.query_parts(first) == W.Asked{query,yes} : W.Asked},send: {W.second_writer(second,r) == W.Second{b,body} : W.Second},
          asks: {W.SetAt{1n,W.Unknown{},ls} == h : W.Locals},gives: {W.SetAt{1n,W.get(ls,b),W.SetAt{0n,W.get(ls,1n),W.shared(ls)}} == g : W.Locals}) ->
  {W.queried_counter(code,ids,ls,m,room,rows,links,cache,program,table,key,out,record) == W.queried_result(W.nested_queries(query,h,m,ids,rows,cache,program,links),W.first_counter(W.first_writer(yes,r),ls,m,room,key,out,record),W.search_counter(body,g,m,room,table,key,out,record)) : S.Value}:
  %Equal.sym(W.Code,code,W.Block{W.Block{first,second},W.Step{W.Get{r},W.End{}}},whole) : {W.queried_counter(_,ids,ls,m,room,rows,links,cache,program,table,key,out,record) == W.queried_result(W.nested_queries(query,h,m,ids,rows,cache,program,links),W.first_counter(W.first_writer(yes,r),ls,m,room,key,out,record),W.search_counter(body,g,m,room,table,key,out,record)) : S.Value}
  parted(W.query_parts(first),W.second_writer(second,r),query,yes,b,body,r,ids,ls,h,g,m,room,rows,links,cache,program,table,key,out,record,cuts,send,asks,gives)

# The whole caller. Its query gets the first record, its writers the second.
def split(+owner: W.Slot,+receiver: W.Slot,+x: Nat,+i: Nat,+pics: N.Images,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+t: List<&2,List<&2,Nat>>,+record: S.Value,+m: Nat) ->
  {W.queried_counter(T.code(),T.queries(),K.args(owner,receiver,i,x,pics),m,N.room(),ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,record) ==
   W.queried_result(W.nested_queries(K.asked(K.cut()),Z.hidden(owner,receiver,i,x,pics),m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
     W.first_counter(W.first_writer(K.chosen(K.cut()),4n),K.args(owner,receiver,i,x,pics),m,N.room(),9n,0n,record),
     W.search_counter(N.refer_code(),X.args(receiver,x,N.statics(pics)),m,N.room(),t,9n,0n,record)) : S.Value}:
  opens(T.code(),K.inside(K.inside(T.code())),K.after(K.inside(T.code())),K.asked(K.cut()),K.chosen(K.cut()),2n,N.refer_code(),4n,
    T.queries(),K.args(owner,receiver,i,x,pics),Z.hidden(owner,receiver,i,x,pics),X.args(receiver,x,N.statics(pics)),
    m,N.room(),ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,record,{==},{==},{==},{==},{==})

def machine(+p: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +data: Nat,+os: List<&2,Nat>,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+pics: N.Images,+m: Nat,
            +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {W.queried_counter(T.code(),T.queries(),K.args(Z.owner(p,d,h,e,g,xs,ys),X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),m,N.room(),ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,Q.entry(os,n,t)) ==
   G.eval(Source.program(),Source.input(xs,ys,i,os,n,t,x),S.Modulo{m}) : S.Value}:
  joined(W.queried_counter(T.code(),T.queries(),K.args(Z.owner(p,d,h,e,g,xs,ys),X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),m,N.room(),ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,Q.entry(os,n,t)),
    G.eval(Source.program(),Source.input(xs,ys,i,os,n,t,x),S.Modulo{m}),I.run(S.Modulo{m},xs,ys,i),
    W.nested_queries(K.asked(K.cut()),Z.hidden(Z.owner(p,d,h,e,g,xs,ys),X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    W.first_counter(W.first_writer(K.chosen(K.cut()),4n),K.args(Z.owner(p,d,h,e,g,xs,ys),X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),m,N.room(),9n,0n,Q.entry(os,n,t)),
    W.search_counter(N.refer_code(),X.args(X.receiver(record,X.cells(header,data,rows,first,n,os,t)),x,N.statics(pics)),m,N.room(),t,9n,0n,Q.entry(os,n,t)),
    S.Good{A.stored(os,n,t,x)},E.follows(Q.search(S.Modulo{m},t,x),os,n,t,x,G.EmptyEnv{},m),xs,
    split(Z.owner(p,d,h,e,g,xs,ys),X.receiver(record,X.cells(header,data,rows,first,n,os,t)),x,i,pics,xs,ys,t,Q.entry(os,n,t),m),
    Z.asks(K.asked(K.cut()),Z.hidden(Z.owner(p,d,h,e,g,xs,ys),X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics),Rows.Header{p,d,h,e,g,ys},X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics,xs,ys,m,{==},{==},{==}),
    owned(Z.owner(p,d,h,e,g,xs,ys),data,os,p,fields(Z.owner(p,d,h,e,g,xs,ys)),record,header,rows,first,n,t,x,i,pics,m,{==},fn,fx),
    H.machine(record,header,data,rows,first,n,os,t,x,G.EmptyEnv{},pics,m,fn,fx),
    Source.machine(xs,ys,i,os,n,t,x,m,G.EmptyEnv{},fn,fx))
