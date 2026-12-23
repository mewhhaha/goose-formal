import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Emission.bend as N
import ./EmissionMachine.bend as H
import ./EventMachine.bend as E
import ./Fields.bend as Y
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./Parts.bend as P
import ./Semantics.bend as S
import ./SignedAddress.bend as A
import ./SignedAddressMachine.bend as U
import ./SignedConst.bend as V
import ./SignedConstMachine.bend as M
import ./PROOF.bend as Source
import ./Target.bend as Target
import ./Wasm.bend as W

# Everything a call leaves alone.
type Setup is Data:
  Setup{on: Bool, params: Nat, cursor: Nat, amount: Nat, wide: Bool, r: Nat, d: Nat, h: Nat, b: Nat, k: Nat, m: Nat}

def cells(layout: W.Slot, events: List<&2, List<&2, Nat>>, code: List<&2,Nat>, c: Setup) -> W.Slot:
  match c:
    case Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}: H.fields(layout,events,code,on,params,d,h,b,k)

def locals(record: W.Slot, c: Setup) -> W.Locals:
  match c:
    case Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}:
      W.SetAt{2n,W.Long{amount},W.SetAt{1n, W.Long{cursor}, W.SetAt{0n, record, W.FlagAt{78n, 52n, 1n, wide, W.BaseLocals{}}}}}

def addr(c: Setup) -> Nat:
  match c:
    case Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}: r

def modulus(c: Setup) -> Nat:
  match c:
    case Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}: m

def sites() -> List<&2,W.Site>:
  [W.Events{W.Groups{101n,14n},[0n,4n,5n,115n],11n},W.Events{W.Groups{102n,14n},[0n,4n,5n,115n],11n},
   W.Constant{W.Groups{106n,14n},11n},W.Bytes{W.Groups{107n,14n},1n}]

def keys() -> List<&2,Nat>:
  [0n,1n,2n,25n]

# The caller's own instructions never look inside the callees, so their
# steps are checked with the four bodies left abstract.
type Callees is Data:
  Callees{read: W.Code, constant: W.Code, op: W.Code, write: W.Code}

def shape(read: W.Code, constant: W.Code, op: W.Code, write: W.Code) -> W.Code:
  W.Block{W.Step{W.Get{0n},
    W.Step{W.Get{1n},
    W.Call{W.Groups{101n, 14n}, 2n, read,
    W.Step{W.Get{0n},
    W.Step{W.Large32{W.Groups{105n, 2n}},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Small32{5n},
    W.Step{W.Add32{},
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Load32{0n},
    W.Step{W.Get{2n},
    W.Call{W.Groups{106n, 14n}, 2n, constant,
    W.Step{W.Get{0n},
    W.Step{W.Large32{W.Groups{105n, 2n}},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Small32{5n},
    W.Step{W.Add32{},
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Load32{0n},
    W.Step{W.Const64{106n},
    W.Call{W.Groups{107n, 14n}, 2n, op,
    W.Step{W.Get{0n},
    W.Step{W.Get{1n},
    W.Call{W.Groups{102n, 14n}, 2n, write,
    W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    W.End{}}

def program(f: Callees) -> W.Code:
  match f:
    case Callees{read,constant,op,write}: shape(read,constant,op,write)

def begin(+f: Callees, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +c: Setup) -> S.Value:
  W.run_emission(program(f),locals(W.Record{addr(c),0n,cells(W.Batch{2n,H.row()},events,code,c)},c),modulus(c),sites(),keys(),34n)

# The caller waits for one callee's result. The room is what remains after it.
def waiting(+f: Callees, v: S.Value, fuel: Nat, ops: Nat, +rows: Nat, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +old: Nat, +room: Nat, +c: Setup) -> S.Value:
  +fs = cells(W.Batch{rows,H.row()},events,code,c)
  W.emission_run(fuel,W.Visit{W.Called{v,locals(W.Record{addr(c),0n,W.open_fields(fs,old)},c),0n,room},H.after(ops,H.body(program(f))),[W.End{}]},
    addr(c),fs,sites(),keys(),modulus(c))

def reader(f: Callees) -> W.Code:
  match f:
    case Callees{read,constant,op,write}: read

def writer(f: Callees) -> W.Code:
  match f:
    case Callees{read,constant,op,write}: write

def buffer_inputs(xs: List<&2,Nat>, value: W.Slot, wide: Bool, k: Nat, room: Nat) -> W.Locals:
  W.SetAt{1n,value,W.SetAt{0n,W.Output{k,xs,room,W.Unknown{}},W.FlagAt{78n, 52n, 1n, wide, W.BaseLocals{}}}}

def constant(f: Callees, xs: List<&2,Nat>, amount: Nat, wide: Bool, k: Nat, m: Nat) -> S.Value:
  match f:
    case Callees{read,constant,op,write}: W.signed_const(constant,buffer_inputs(xs,W.Wide{amount},wide,k,11n),m)

def opcode(f: Callees, xs: List<&2,Nat>, wide: Bool, k: Nat, m: Nat) -> S.Value:
  match f:
    case Callees{read,constant,op,write}: W.run(op,buffer_inputs(xs,W.Wide{106n},wide,k,1n),m)

def access(fn: W.Code, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, c: Setup) -> S.Value:
  match c:
    case Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}:
      W.emit(fn,W.SetAt{1n,W.Long{cursor},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n)

def first(+f: Callees, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +c: Setup) ->
  {begin(f,events,code,c) == waiting(f,access(reader(f),events,code,c),48n,3n,2n,events,code,34n,23n,c) : S.Value}:
  match f c:
    case Callees{read,constant,op,write} Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}: {==}

def second(+f: Callees, +events: List<&2,List<&2,Nat>>, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +y: Nat, +ys: List<&2,Nat>,
           +on: Bool, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {waiting(f,N.appended(rows,xs,y <> ys),48n,3n,2n,events,xs,34n,23n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) ==
   waiting(f,constant(f,S.concat(xs,y <> ys),amount,wide,k,m),31n,15n,1n,rows,S.concat(xs,y <> ys),23n,12n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) : S.Value}:
  match f:
    case Callees{read,constant,op,write}: {==}

def third(+f: Callees, +events: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +y: Nat, +ys: List<&2,Nat>,
          +on: Bool, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {waiting(f,S.Good{S.Buffer{xs,y <> ys}},31n,15n,1n,events,xs,23n,12n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) ==
   waiting(f,opcode(f,S.concat(xs,y <> ys),wide,k,m),14n,27n,1n,events,S.concat(xs,y <> ys),12n,11n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) : S.Value}:
  match f:
    case Callees{read,constant,op,write}: {==}

def fourth(+f: Callees, +events: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +y: Nat, +ys: List<&2,Nat>,
           +on: Bool, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {waiting(f,S.Good{S.Buffer{xs,y <> ys}},14n,27n,1n,events,xs,12n,11n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) ==
   waiting(f,access(writer(f),events,S.concat(xs,y <> ys),Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),9n,30n,1n,events,S.concat(xs,y <> ys),11n,0n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) : S.Value}:
  match f:
    case Callees{read,constant,op,write}: {==}

def last(+f: Callees, +events: List<&2,List<&2,Nat>>, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +y: Nat, +ys: List<&2,Nat>,
         +on: Bool, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {waiting(f,N.appended(rows,xs,y <> ys),9n,30n,1n,events,xs,11n,0n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) ==
   S.Good{N.record(rows,on,S.concat(xs,y <> ys),params)} : S.Value}:
  match f:
    case Callees{read,constant,op,write}: {==}

# The two register accesses. Neither has an assumption on its inputs.
def body_for(set: Bool) -> W.Code:
  Bool.pick(W.Code,set,Target.callee1894(),Target.callee1893())

def callees() -> Callees:
  Callees{Target.callee1893(),Target.callee1898(),Target.callee1899(),Target.callee1894()}

def tag(set: Bool) -> Nat:
  Bool.pick(Nat,set,33n,32n)

def accessed_in(+set: Bool, +fuel: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat,
                +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {W.emit_with(body_for(set),W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n,fuel) ==
   E.paths_in(events,on,code,params,slot,tag(set),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},fuel,k,m) : S.Value}:
  match set:
    case True{}: {==}
    case False{}: {==}

def number(f: Callees) -> W.Code:
  match f:
    case Callees{read,constant,op,write}: constant

def constant_paths(+xs: List<&2,Nat>, +amount: Nat, +wide: Bool, +k: Nat, +m: Nat) ->
  {W.constant_result(number(callees()),buffer_inputs(xs,W.Wide{amount},wide,k,11n),m) == U.paths(xs,amount,wide) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def constant_space() -> {W.reservation(number(callees())) == 56n : Nat}:
  {==}

def constant_from(+f: Callees, +xs: List<&2,Nat>, +amount: Nat, +wide: Bool, +k: Nat, +m: Nat,
                  space: {W.reservation(number(f)) == 56n : Nat},
                  paths: {W.constant_result(number(f),buffer_inputs(xs,W.Wide{amount},wide,k,11n),m) == U.paths(xs,amount,wide) : S.Value}) ->
  {constant(f,xs,amount,wide,k,m) == S.Good{S.Buffer{xs,A.bytes(amount,wide)}} : S.Value}:
  match f:
    case Callees{read,+code,op,write}:
      +ls = buffer_inputs(xs,W.Wide{amount},wide,k,11n)
      +out = W.constant_result(code,ls,m)
      +want : S.Value = S.Good{S.Buffer{xs,A.bytes(amount,wide)}}
      Equal.trans(S.Value,W.signed_const(code,ls,m),out,want,M.checked(code,ls,m,space),
        Equal.trans(S.Value,out,U.paths(xs,amount,wide),want,paths,U.emitted(xs,amount,wide)))

def constant_run(+xs: List<&2,Nat>, +amount: Nat, +wide: Bool, +k: Nat, +m: Nat) ->
  {constant(callees(),xs,amount,wide,k,m) == S.Good{S.Buffer{xs,A.bytes(amount,wide)}} : S.Value}:
  constant_from(callees(),xs,amount,wide,k,m,constant_space(),constant_paths(xs,amount,wide,k,m))

def opcode_run(+xs: List<&2,Nat>, +wide: Bool, +k: Nat, +m: Nat) ->
  {opcode(callees(),xs,wide,k,m) == S.Good{S.Buffer{xs,[A.opcode(wide)]}} : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

# The remaining caller after each callee's proved result.
def after_op(+f: Callees, +events: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +on: Bool, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
             op: {opcode(f,xs,wide,k,m) == S.Good{S.Buffer{xs,[A.opcode(wide)]}} : S.Value},
             set: {access(writer(f),events,S.concat(xs,[A.opcode(wide)]),Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) == N.accessed(events,on,params,S.concat(xs,[A.opcode(wide)]),33n,cursor) : S.Value}) ->
  {waiting(f,opcode(f,xs,wide,k,m),14n,27n,1n,events,xs,12n,11n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) ==
   S.Good{N.record(N.logged(events,on,params,S.concat(xs,[A.opcode(wide)]),33n,cursor),on,S.concat(S.concat(xs,[A.opcode(wide)]),N.instruction(33n,cursor)),params)} : S.Value}:
  +c = S.concat(xs,[A.opcode(wide)])
  +rows = N.logged(events,on,params,c,33n,cursor)
  +want : S.Value = S.Good{N.record(rows,on,S.concat(c,N.instruction(33n,cursor)),params)}
  %Equal.sym(S.Value,opcode(f,xs,wide,k,m),S.Good{S.Buffer{xs,[A.opcode(wide)]}},op) :
    {waiting(f,_,14n,27n,1n,events,xs,12n,11n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) == want : S.Value}
  %Equal.sym(S.Value,waiting(f,S.Good{S.Buffer{xs,[A.opcode(wide)]}},14n,27n,1n,events,xs,12n,11n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),
      waiting(f,access(writer(f),events,c,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),9n,30n,1n,events,c,11n,0n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),
      fourth(f,events,xs,A.opcode(wide),Nil{},on,params,cursor,amount,wide,r,d,h,b,k,m)) : {_ == want : S.Value}
  %Equal.sym(S.Value,access(writer(f),events,c,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),N.accessed(events,on,params,c,33n,cursor),set) :
    {waiting(f,_,9n,30n,1n,events,c,11n,0n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) == want : S.Value}
  last(f,events,rows,c,B.low(8n,33n),P.unsigned(cursor),on,params,cursor,amount,wide,r,d,h,b,k,m)

def to_op(+f: Callees, +events: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +v: Nat, +on: Bool, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {waiting(f,S.Good{S.Buffer{xs,A.bytes(v,wide)}},31n,15n,1n,events,xs,23n,12n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) ==
   waiting(f,opcode(f,S.concat(xs,A.bytes(v,wide)),wide,k,m),14n,27n,1n,events,S.concat(xs,A.bytes(v,wide)),12n,11n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) : S.Value}:
  match wide:
    case True{}: third(f,events,xs,66n,V.bytes(v),on,params,cursor,amount,True{},r,d,h,b,k,m)
    case False{}: third(f,events,xs,65n,V.bytes(V.wide(v)),on,params,cursor,amount,False{},r,d,h,b,k,m)

def ran(+f: Callees, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +on: Bool, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
        get: {access(reader(f),events,code,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) == N.accessed(events,on,params,code,32n,cursor) : S.Value},
        number: {constant(f,S.concat(code,N.instruction(32n,cursor)),amount,wide,k,m) ==
                 S.Good{S.Buffer{S.concat(code,N.instruction(32n,cursor)),A.bytes(amount,wide)}} : S.Value},
        op: {opcode(f,S.concat(S.concat(code,N.instruction(32n,cursor)),A.bytes(amount,wide)),wide,k,m) ==
             S.Good{S.Buffer{S.concat(S.concat(code,N.instruction(32n,cursor)),A.bytes(amount,wide)),[A.opcode(wide)]}} : S.Value},
        set: {access(writer(f),N.logged(events,on,params,code,32n,cursor),L.summed(code,cursor,amount,wide),Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) ==
              N.accessed(N.logged(events,on,params,code,32n,cursor),on,params,L.summed(code,cursor,amount,wide),33n,cursor) : S.Value}) ->
  {begin(f,events,code,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) == S.Good{L.advanced(events,on,code,params,cursor,amount,wide)} : S.Value}:
  +want : S.Value = S.Good{L.advanced(events,on,code,params,cursor,amount,wide)}
  +rows = N.logged(events,on,params,code,32n,cursor)
  +one = S.concat(code,N.instruction(32n,cursor))
  +two = S.concat(one,A.bytes(amount,wide))
  %Equal.sym(S.Value,begin(f,events,code,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),waiting(f,access(reader(f),events,code,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),48n,3n,2n,events,code,34n,23n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),
    first(f,events,code,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m})) : {_ == want : S.Value}
  %Equal.sym(S.Value,access(reader(f),events,code,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),N.accessed(events,on,params,code,32n,cursor),get) :
    {waiting(f,_,48n,3n,2n,events,code,34n,23n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) == want : S.Value}
  %Equal.sym(S.Value,waiting(f,N.accessed(events,on,params,code,32n,cursor),48n,3n,2n,events,code,34n,23n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),
      waiting(f,constant(f,one,amount,wide,k,m),31n,15n,1n,rows,one,23n,12n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),
      second(f,events,rows,code,B.low(8n,32n),P.unsigned(cursor),on,params,cursor,amount,wide,r,d,h,b,k,m)) : {_ == want : S.Value}
  %Equal.sym(S.Value,constant(f,one,amount,wide,k,m),S.Good{S.Buffer{one,A.bytes(amount,wide)}},number) :
    {waiting(f,_,31n,15n,1n,rows,one,23n,12n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}) == want : S.Value}
  %Equal.sym(S.Value,waiting(f,S.Good{S.Buffer{one,A.bytes(amount,wide)}},31n,15n,1n,rows,one,23n,12n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),
      waiting(f,opcode(f,two,wide,k,m),14n,27n,1n,rows,two,12n,11n,Setup{on,params,cursor,amount,wide,r,d,h,b,k,m}),to_op(f,rows,one,amount,on,params,cursor,amount,wide,r,d,h,b,k,m)) : {_ == want : S.Value}
  after_op(f,rows,two,on,params,cursor,amount,wide,r,d,h,b,k,m,op,set)

# State the result for either access at once, with its body and opcode as
# separate inputs. The caller below then gets exactly the statement it
# needs, and the checker never runs the body to compare the two.
def performed(+set: Bool, +fn: W.Code, +t: Nat, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +on: Bool, +params: Nat, +i: Nat, +v: Nat, +wide: Bool,
              +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, body: {body_for(set) == fn : W.Code}, same: {tag(set) == t : Nat}) ->
  {access(fn,events,code,Setup{on,params,i,v,wide,r,d,h,b,k,m}) == N.accessed(events,on,params,code,t,i) : S.Value}:
  %body : {access(_,events,code,Setup{on,params,i,v,wide,r,d,h,b,k,m}) == N.accessed(events,on,params,code,t,i) : S.Value}
  %same : {access(body_for(set),events,code,Setup{on,params,i,v,wide,r,d,h,b,k,m}) == N.accessed(events,on,params,code,_,i) : S.Value}
  H.accessed(body_for(set),tag(set),events,on,code,params,i,r,d,h,b,k,m,
    accessed_in(set,10n,events,on,code,params,i,r,d,h,b,k,m))

def compiled(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +on: Bool, +params: Nat, +i: Nat, +v: Nat, +wide: Bool,
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {begin(callees(),events,code,Setup{on,params,i,v,wide,r,d,h,b,k,m}) == S.Good{L.advanced(events,on,code,params,i,v,wide)} : S.Value}:
  ran(callees(),events,code,on,params,i,v,wide,r,d,h,b,k,m,
    performed(False{},reader(callees()),32n,events,code,on,params,i,v,wide,r,d,h,b,k,m,{==},{==}),
    constant_run(S.concat(code,N.instruction(32n,i)),v,wide,k,m),
    opcode_run(S.concat(S.concat(code,N.instruction(32n,i)),A.bytes(v,wide)),wide,k,m),
    performed(True{},writer(callees()),33n,N.logged(events,on,params,code,32n,i),L.summed(code,i,v,wide),on,params,i,v,wide,r,d,h,b,k,m,{==},{==}))

def meant(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Modulo{m}) ==
   S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}:
  +i = S.bits64(cursor)
  Source.advanced(False{},S.Modulo{m},events,on,code,params,cursor,amount,wide,
    Source.get_wrapped(m,events,on,code,params,cursor,amount,wide),
    Source.set_wrapped(m,N.logged(events,on,params,code,32n,i),on,L.summed(code,i,S.bits64(amount),wide),params,cursor,amount,wide))

def Same(f: Callees, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +c: Setup,
         body: W.Code, ls: W.Locals, ss: List<&2,W.Site>, ks: List<&2,Nat>) -> Type:
  {program(f) == body : W.Code} & ({locals(W.Record{addr(c),0n,cells(W.Batch{2n,H.row()},events,code,c)},c) == ls : W.Locals} &
    ({sites() == ss : List<&2,W.Site>} & {keys() == ks : List<&2,Nat>}))

# Move the result to the emitted function, input by input. Comparing the
# two whole runs would execute both of them.
def placed(+f: Callees, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +c: Setup, +out: S.Value,
           +body: W.Code, +ls: W.Locals, +n: Nat, +ss: List<&2,W.Site>, +ks: List<&2,Nat>,
           same: Same(f,events,code,c,body,ls,ss,ks), modulo: {modulus(c) == n : Nat},
           ran: {begin(f,events,code,c) == out : S.Value}) ->
  {W.run_emission(body,ls,n,ss,ks,34n) == out : S.Value}:
  (one,(two,(three,four))) = same
  +start = locals(W.Record{addr(c),0n,cells(W.Batch{2n,H.row()},events,code,c)},c)
  %one : {W.run_emission(_,ls,n,ss,ks,34n) == out : S.Value}
  %two : {W.run_emission(program(f),_,n,ss,ks,34n) == out : S.Value}
  %three : {W.run_emission(program(f),start,n,_,ks,34n) == out : S.Value}
  %four : {W.run_emission(program(f),start,n,sites(),_,34n) == out : S.Value}
  %modulo : {W.run_emission(program(f),start,_,sites(),keys(),34n) == out : S.Value}
  ran

def Target.execution(events,on,code,params,cursor,amount,wide,r,d,h,b,k,m):
  +events = events
  +on = on
  +code = code
  +params = params
  +cursor = cursor
  +amount = amount
  +wide = wide
  +r = r
  +d = d
  +h = h
  +b = b
  +k = k
  +m = m
  +want : S.Value = S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)}
  Equal.trans(S.Value,
    W.run_emission(Target.code(),Target.inputs(events,on,code,params,cursor,amount,wide,r,d,h,b,k),m,
      [W.Events{W.Groups{101n, 14n}, [0n, 4n, 5n, 115n], 11n}, W.Events{W.Groups{102n, 14n}, [0n, 4n, 5n, 115n], 11n}, W.Constant{W.Groups{106n, 14n}, 11n}, W.Bytes{W.Groups{107n, 14n}, 1n}],[0n,1n,2n,25n],34n),
    want,G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Modulo{m}),
    placed(callees(),events,code,Setup{on,params,S.bits64(cursor),S.bits64(amount),wide,r,d,h,b,k,m},want,
      Target.code(),Target.inputs(events,on,code,params,cursor,amount,wide,r,d,h,b,k),m,
      [W.Events{W.Groups{101n, 14n}, [0n, 4n, 5n, 115n], 11n}, W.Events{W.Groups{102n, 14n}, [0n, 4n, 5n, 115n], 11n}, W.Constant{W.Groups{106n, 14n}, 11n}, W.Bytes{W.Groups{107n, 14n}, 1n}],[0n,1n,2n,25n],
      ({==},({==},({==},{==}))),{==},
      compiled(events,code,on,params,S.bits64(cursor),S.bits64(amount),wide,r,d,h,b,k,m)),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Modulo{m}),want,meant(events,on,code,params,cursor,amount,wide,m)))
