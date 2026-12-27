import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Record.bend as R
import ./Visit.bend as V
import ./Position.bend as P
import ./Write.bend as O
import ./DiagnosticCall.bend as C
import ./DiagnosticMessage.bend as D
import ./CallerTarget.bend as T

# W.allowance has a 48-byte floor. The actual live frame is smaller.
def frames(+ls: W.Locals,+m: Nat) ->
  {C.ran(T.frame(),W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m) ==
   W.Run{C.framed(ls),W.EmptyStack{},W.Copying{W.Saved{},32n,W.Unknown{}}} : W.Flow}:
  C.allocated(ls,m)

# The two callers share the program and the input message. The token
# table, with all three observed columns, stays present at offset 12.
def owner(+s: V.Site,d: Nat) -> C.Owner:
  text : W.Slot = W.Header{V.text_at(s),W.Packed{V.text_at(s),S.count(V.text(s)),V.text(s)}}
  messages : W.Slot = W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),V.messages(s)}}
  C.At{V.owner(s),text,messages,W.Header{V.files_at(s),V.files(s)},d,V.table(s),V.others(s)}

type Context is Data:
  Origin{site: V.Site,depth: Nat,header: Nat,data: Nat,rows: List<&2,List<&2,Nat>>}

def site(c: Context) -> V.Site:
  match c:
    case Origin{s,_,_,_,_}: s

def depth(c: Context) -> Nat:
  match c:
    case Origin{_,d,_,_,_}: d

def header(c: Context) -> Nat:
  match c:
    case Origin{_,_,h,_,_}: h

def data(c: Context) -> Nat:
  match c:
    case Origin{_,_,_,b,_}: b

def rows(c: Context) -> List<&2,List<&2,Nat>>:
  match c:
    case Origin{_,_,_,_,xs}: xs

def program(+c: Context) -> W.Slot:
  C.program(owner(site(c),depth(c)),header(c),data(c),rows(c))

def message(c: Context,q: Nat) -> W.Slot:
  C.message(q,V.message(site(c)))

# Positions are determined by the source range test. The result ignores
# the original site's position and severity.
def at(+c: Context,+position: List<&2,Nat>) -> V.Site:
  +s = site(c)
  fields : W.Slot = W.Cell{12n,C.header(header(c),data(c),rows(c)),V.others(s)}
  V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),S.cell(position,0n),S.cell(position,1n),S.cell(position,2n),
    V.message_at(s),V.message(s),1n}

def chosen(+c: Context,i: Nat) -> V.Site:
  at(c,T.source(rows(c),i))

def receive(s: W.Stack) -> W.Locals:
  match s:
    case W.Push{msg,W.Push{end,W.Push{start,W.Push{src,W.Push{p,W.EmptyStack{}}}}}}:
      W.SetAt{4n,msg,W.SetAt{3n,end,W.SetAt{2n,start,W.SetAt{1n,src,W.SetAt{0n,p,W.BaseLocals{}}}}}}
    case _: W.BaseLocals{}

def sent(+c: Context,i: Nat,q: Nat,m: Nat) -> W.Locals:
  receive(C.operands(C.reached(program(c),i,message(c,q),m)))

def pick(+c: Context,+i: Nat,inside: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,inside,T.fields(S.row_at(rows(c),i)),T.otherwise())

def both(+c: Context,+i: Nat,+q: Nat,+inside: Bool) ->
  {receive(C.arguments(program(c),pick(c,i,inside),message(c,q))) ==
   D.start(at(c,pick(c,i,inside)),depth(c),q) : W.Locals}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def entered(+c: Context,+i: Nat,+q: Nat,+m: Nat) ->
  {sent(c,i,q,m) == D.start(chosen(c,i),depth(c),q) : W.Locals}:
  +args = C.arguments(program(c),T.source(rows(c),i),message(c,q))
  %Equal.sym(W.Stack,C.operands(C.reached(program(c),i,message(c,q),m)),args,
    C.passed(owner(site(c),depth(c)),header(c),data(c),rows(c),i,q,V.message(site(c)),m)) :
    {receive(_) == D.start(chosen(c,i),depth(c),q) : W.Locals}
  both(c,i,q,Bool.and(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(rows(c))))))

# Start diagnose_at with exactly those five operands. The nonpositive
# depth branch hands the copy of the input slice to record_diagnostic.
def run(ls: W.Locals,+m: Nat,fresh: Nat) -> W.Locals:
  D.handoff(D.follow(D.guard(ls,m),m),fresh)

def line(+s: V.Site,x: Nat) -> Nat:
  Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x)

def output(+s: V.Site) -> O.Left:
  R.source(S.rows(V.rows(s)),V.text(s),V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),V.message(s),1n,V.rows(s),0n)

def recorded(+c: Context,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             +skip: {Cmp.is_le(Z.compare(depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(site(c))))) == True{} : Bool},
             +ok: {P.valid(V.text(site(c)),V.sources(site(c)),V.source(chosen(c,i)),V.start(chosen(c,i))) == True{} : Bool},
             +room: {Nat.is_le(S.count(V.message(site(c))),spare) == True{} : Bool}) ->
  {R.runs(run(sent(c,i,q,m),m,V.message_at(site(c))),1n+Nat.add(S.rows(V.rows(site(c))),y),line(chosen(c,i),x),spare,m) ==
   output(chosen(c,i)) : O.Left}:
  +s = chosen(c,i)
  %Equal.sym(W.Locals,sent(c,i,q,m),D.start(s,depth(c),q),entered(c,i,q,m)) :
    {R.runs(run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),line(s,x),spare,m) == output(s) : O.Left}
  D.recorded(s,depth(c),q,x,y,spare,m,skip,small,ok,room)
