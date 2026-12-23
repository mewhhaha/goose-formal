import Base
import ./Capture.bend as C
import ./Emission.bend as N
import ./EmissionMachine.bend as H
import ./EventMachine.bend as E
import ./Fields.bend as Y
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./Parts.bend as P
import ./PROOF.bend as Source
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Everything a call leaves alone.
type Setup is Data:
  Setup{on: Bool, params: Nat, base: Nat, node: Nat, wide: Bool, r: Nat, d: Nat, h: Nat, b: Nat, k: Nat, m: Nat}

def cells(layout: W.Slot, events: List<&2,List<&2,Nat>>, code: List<&2,Nat>, c: Setup) -> W.Slot:
  match c:
    case Setup{on,params,i,j,wide,r,d,h,b,k,m}: H.fields(layout,events,code,on,params,d,h,b,k)

def locals(record: W.Slot, c: Setup) -> W.Locals:
  match c:
    case Setup{on,params,i,j,wide,r,d,h,b,k,m}:
      W.SetAt{2n,W.Long{j},W.SetAt{1n,W.Long{i},W.SetAt{0n,record,W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}}}

def addr(c: Setup) -> Nat:
  match c:
    case Setup{on,params,i,j,wide,r,d,h,b,k,m}: r

def modulus(c: Setup) -> Nat:
  match c:
    case Setup{on,params,i,j,wide,r,d,h,b,k,m}: m

def sites() -> List<&2,W.Site>:
  [W.Events{W.Groups{101n, 14n}, [0n, 4n, 5n, 115n], 11n}, W.Bytes{W.Groups{107n, 14n}, 1n}]

def keys() -> List<&2,Nat>:
  [0n,1n,2n,25n]

def reader() -> W.Code:
  Target.callee1893()

def program(+read: W.Code) -> W.Code:
  H.install(Target.code(),W.Groups{101n,14n},read)

def start(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +c: Setup) -> W.Locals:
  locals(W.Record{addr(c),0n,cells(W.Batch{2n,H.row()},events,code,c)},c)

def begin(+read: W.Code, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +c: Setup) -> S.Value:
  W.run_emission(program(read),start(events,code,c),modulus(c),sites(),keys(),36n)

# The caller waits for a read. Its own frame of eight bytes stays live.
def waiting(+read: W.Code, value: S.Value, fuel: Nat, ops: Nat, +rows: Nat, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +old: Nat, +room: Nat, +c: Setup) -> S.Value:
  +fs = cells(W.Batch{rows,H.row()},events,code,c)
  W.emission_run(fuel,W.Visit{W.Called{value,
      W.SetAt{4n,W.Frame{0n},W.SetAt{4n,W.Frame{8n},W.SetAt{3n,W.Frame{0n},locals(W.Record{addr(c),0n,W.open_fields(fs,old)},c)}}},8n,room},
      H.after(ops,H.main_block(program(read))),[H.epilogue(program(read))]},
    addr(c),fs,sites(),keys(),modulus(c))

def access(fn: W.Code, slot: Nat, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, c: Setup) -> S.Value:
  match c:
    case Setup{on,params,i,j,wide,r,d,h,b,k,m}:
      W.emit(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n)

def first(+read: W.Code, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +on: Bool, +params: Nat, +i: Nat, +j: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {begin(read,events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}) == waiting(read,access(read,i,events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}),543n,3n,2n,events,code,36n,25n,Setup{on,params,i,j,wide,r,d,h,b,k,m}) : S.Value}:
  {==}

def second(+read: W.Code, +events: List<&2,List<&2,Nat>>, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +y: Nat, +ys: List<&2,Nat>, +on: Bool, +params: Nat, +i: Nat, +j: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {waiting(read,N.appended(rows,xs,y <> ys),543n,3n,2n,events,xs,36n,25n,Setup{on,params,i,j,wide,r,d,h,b,k,m}) ==
   waiting(read,access(read,j,rows,S.concat(xs,y <> ys),Setup{on,params,i,j,wide,r,d,h,b,k,m}),538n,6n,1n,rows,S.concat(xs,y <> ys),25n,14n,Setup{on,params,i,j,wide,r,d,h,b,k,m}) : S.Value}:
  {==}

# The remaining bytes: three written by the caller, and wa_op's.
def written(xs: List<&2,Nat>, wide: Bool) -> List<&2,Nat>:
  match wide:
    case True{}: S.concat(S.concat(xs,[66n,9n,134n]),[124n])
    case False{}: S.concat(S.concat(xs,[66n,9n,134n,167n]),[106n])

def third(+read: W.Code, +events: List<&2,List<&2,Nat>>, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +y: Nat, +ys: List<&2,Nat>, +on: Bool, +params: Nat, +i: Nat, +j: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {waiting(read,N.appended(rows,xs,y <> ys),538n,6n,1n,events,xs,25n,14n,Setup{on,params,i,j,wide,r,d,h,b,k,m}) ==
   S.Good{N.record(rows,on,written(S.concat(xs,y <> ys),wide),params)} : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def together(+xs: List<&2,Nat>, wide: Bool) -> {written(xs,wide) == S.concat(xs,L.scaled(wide)) : List<&2,Nat>}:
  match wide:
    case True{}: P.assoc(xs,[66n,9n,134n],[124n])
    case False{}: P.assoc(xs,[66n,9n,134n,167n],[106n])

def ran(+read: W.Code, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +on: Bool, +params: Nat, +i: Nat, +j: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
        one: {access(read,i,events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}) == N.accessed(events,on,params,code,32n,i) : S.Value},
        two: {access(read,j,N.logged(events,on,params,code,32n,i),S.concat(code,N.instruction(32n,i)),Setup{on,params,i,j,wide,r,d,h,b,k,m}) == N.accessed(N.logged(events,on,params,code,32n,i),on,params,S.concat(code,N.instruction(32n,i)),32n,j) : S.Value}) ->
  {begin(read,events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}) == S.Good{L.addressed(events,on,code,params,i,j,wide)} : S.Value}:
  +want : S.Value = S.Good{L.addressed(events,on,code,params,i,j,wide)}
  +rows = N.logged(events,on,params,code,32n,i)
  +xs = S.concat(code,N.instruction(32n,i))
  +last = N.logged(N.logged(events,on,params,code,32n,i),on,params,S.concat(code,N.instruction(32n,i)),32n,j)
  +ys = S.concat(xs,N.instruction(32n,j))
  %Equal.sym(S.Value,begin(read,events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}),waiting(read,access(read,i,events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}),543n,3n,2n,events,code,36n,25n,Setup{on,params,i,j,wide,r,d,h,b,k,m}),
    first(read,events,code,on,params,i,j,wide,r,d,h,b,k,m)) : {_ == want : S.Value}
  %Equal.sym(S.Value,access(read,i,events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}),N.accessed(events,on,params,code,32n,i),one) :
    {waiting(read,_,543n,3n,2n,events,code,36n,25n,Setup{on,params,i,j,wide,r,d,h,b,k,m}) == want : S.Value}
  %Equal.sym(S.Value,waiting(read,N.accessed(events,on,params,code,32n,i),543n,3n,2n,events,code,36n,25n,Setup{on,params,i,j,wide,r,d,h,b,k,m}),
      waiting(read,access(read,j,rows,xs,Setup{on,params,i,j,wide,r,d,h,b,k,m}),538n,6n,1n,rows,xs,25n,14n,Setup{on,params,i,j,wide,r,d,h,b,k,m}),
      second(read,events,rows,code,32n,P.unsigned(i),on,params,i,j,wide,r,d,h,b,k,m)) : {_ == want : S.Value}
  %Equal.sym(S.Value,access(read,j,rows,xs,Setup{on,params,i,j,wide,r,d,h,b,k,m}),N.accessed(rows,on,params,xs,32n,j),two) :
    {waiting(read,_,538n,6n,1n,rows,xs,25n,14n,Setup{on,params,i,j,wide,r,d,h,b,k,m}) == want : S.Value}
  %together(ys,wide) : {waiting(read,N.accessed(rows,on,params,xs,32n,j),538n,6n,1n,rows,xs,25n,14n,Setup{on,params,i,j,wide,r,d,h,b,k,m}) == S.Good{N.record(last,on,_,params)} : S.Value}
  third(read,rows,last,xs,32n,P.unsigned(j),on,params,i,j,wide,r,d,h,b,k,m)

def accessed_in(+fuel: Nat, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +on: Bool, +params: Nat, +slot: Nat,
                +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {W.emit_with(reader(),W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n,fuel) ==
   E.paths_in(events,on,code,params,slot,32n,Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},fuel,k,m) : S.Value}:
  {==}

# The body is an input here, so the statement never runs it.
def performed(+fn: W.Code, +slot: Nat, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +on: Bool, +params: Nat, +i: Nat, +j: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
              actual: {W.emit_with(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n,10n) ==
                       E.paths_in(events,on,code,params,slot,32n,Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},10n,k,m) : S.Value}) ->
  {access(fn,slot,events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}) == N.accessed(events,on,params,code,32n,slot) : S.Value}:
  H.accessed(fn,32n,events,on,code,params,slot,r,d,h,b,k,m,actual)

def compiled(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +on: Bool, +params: Nat, +i: Nat, +j: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {begin(reader(),events,code,Setup{on,params,i,j,wide,r,d,h,b,k,m}) == S.Good{L.addressed(events,on,code,params,i,j,wide)} : S.Value}:
  ran(reader(),events,code,on,params,i,j,wide,r,d,h,b,k,m,
    performed(reader(),i,events,code,on,params,i,j,wide,r,d,h,b,k,m,accessed_in(10n,events,code,on,params,i,r,d,h,b,k,m)),
    performed(reader(),j,N.logged(events,on,params,code,32n,i),S.concat(code,N.instruction(32n,i)),on,params,i,j,wide,r,d,h,b,k,m,accessed_in(10n,N.logged(events,on,params,code,32n,i),S.concat(code,N.instruction(32n,i)),on,params,j,r,d,h,b,k,m)))

def meant(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(events,on,code,params,base,node,wide),S.Modulo{m}) == S.Good{L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)} : S.Value}:
  Source.addressed(False{},S.Modulo{m},events,on,code,params,base,node,wide,Source.base_wrapped(m,events,on,code,params,base,node,wide),
    Source.node_wrapped(m,N.logged(events,on,params,code,32n,S.bits64(base)),on,S.concat(code,N.instruction(32n,S.bits64(base))),params,base,node,wide))

# Move the result to the emitted function, input by input. Comparing the
# two whole runs would execute both of them.
def placed(+read: W.Code, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +c: Setup, +out: S.Value,
           +body: W.Code, +ls: W.Locals, +n: Nat, +ss: List<&2,W.Site>, +ks: List<&2,Nat>,
           one: {program(read) == body : W.Code}, two: {start(events,code,c) == ls : W.Locals},
           three: {sites() == ss : List<&2,W.Site>}, four: {keys() == ks : List<&2,Nat>}, modulo: {modulus(c) == n : Nat},
           ran: {begin(read,events,code,c) == out : S.Value}) ->
  {W.run_emission(body,ls,n,ss,ks,36n) == out : S.Value}:
  %one : {W.run_emission(_,ls,n,ss,ks,36n) == out : S.Value}
  %two : {W.run_emission(program(read),_,n,ss,ks,36n) == out : S.Value}
  %three : {W.run_emission(program(read),start(events,code,c),n,_,ks,36n) == out : S.Value}
  %four : {W.run_emission(program(read),start(events,code,c),n,sites(),_,36n) == out : S.Value}
  %modulo : {W.run_emission(program(read),start(events,code,c),_,sites(),keys(),36n) == out : S.Value}
  ran

def Target.execution(events,on,code,params,base,node,wide,r,d,h,b,k,m):
  +events = events
  +on = on
  +code = code
  +params = params
  +base = base
  +node = node
  +wide = wide
  +r = r
  +d = d
  +h = h
  +b = b
  +k = k
  +m = m
  +want : S.Value = S.Good{L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)}
  Equal.trans(S.Value,W.run_emission(Target.code(),Target.inputs(events,on,code,params,base,node,wide,r,d,h,b,k),m,[W.Events{W.Groups{101n, 14n}, [0n, 4n, 5n, 115n], 11n}, W.Bytes{W.Groups{107n, 14n}, 1n}],[0n,1n,2n,25n],36n),
    want,G.eval(C.tree(),C.inputs(events,on,code,params,base,node,wide),S.Modulo{m}),
    placed(reader(),events,code,Setup{on,params,S.bits64(base),S.bits64(node),wide,r,d,h,b,k,m},want,Target.code(),Target.inputs(events,on,code,params,base,node,wide,r,d,h,b,k),m,[W.Events{W.Groups{101n, 14n}, [0n, 4n, 5n, 115n], 11n}, W.Bytes{W.Groups{107n, 14n}, 1n}],[0n,1n,2n,25n],
      {==},{==},{==},{==},{==},compiled(events,code,on,params,S.bits64(base),S.bits64(node),wide,r,d,h,b,k,m)),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(events,on,code,params,base,node,wide),S.Modulo{m}),want,meant(events,on,code,params,base,node,wide,m)))
