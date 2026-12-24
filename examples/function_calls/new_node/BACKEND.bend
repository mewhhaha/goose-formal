import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./CallSteps.bend as Steps
import ./Emission.bend as N
import ./EmissionMachine.bend as H
import ./EventMachine.bend as E
import ./Fields.bend as Y
import ./Goose.bend as G
import ./Immediate.bend as U
import ./ImmediateMachine.bend as IM
import ./Leb.bend as D
import ./CallMachine.bend as M
import ./LebAlone.bend as Alone
import ./AccessCall.bend as Get
import ./LebCall.bend as Call
import ./LebMachine.bend as LM
import ./PROOF.bend as User
import ./Parts.bend as Parts
import ./ProcedureSteps.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def getter() -> W.Code:
  Target.callee1893()

# cg_get and the number writer are variables of the caller's code.
def program(+get: W.Code, +leb: W.Code) -> W.Code:
  H.install(H.install(Target.code(),W.Groups{101n,14n},get),W.Groups{73n,19n},leb)

def spare() -> W.Slot:
  W.Reserved{W.Batch{3n,H.row()}}

def cells(+events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, params: Nat, d: Nat, h: Nat, b: Nat, k: Nat) -> W.Slot:
  W.Cell{0n,W.Header{h,W.Rows{d,9n,spare(),events}},W.Cell{4n,W.Flag{on},W.Cell{5n,W.Header{k,W.Packed{b,S.count(code),code}},W.Cell{115n,W.Long{params},W.Unknown{}}}}}

def around(r: Nat, m: Nat) -> P.Around:
  P.Around{0n,r,[0n,1n,2n,25n],m,144n}

def fuel() -> Nat:
  Nat.add(W.code_size(program(W.End{},W.End{})),W.plan_size(Target.plan()))

def locals(+fields: W.Slot, spans: Nat, spc: Nat, checked: Bool, at: Nat, r0: Nat, r: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{at},W.SetAt{2n,W.Flag{checked},W.SetAt{1n,W.Record{r,0n,fields},W.SetAt{0n,W.Record{r0,0n,W.ReadOnly{W.Cell{500n,W.Long{spans},W.Cell{588n,W.Long{spc},W.Unknown{}}}}},W.BaseLocals{}}}}}

# The path "safe". Each stop waits before the next call.
def safe_begin(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> S.Value:
  P.running(fuel(),W.Walk{W.Resting{W.EmptyStack{},locals(cells(events,on,code,params,d,h,b,k),spans,spc,True{},at,r0,r),0n,55n},program(get,leb),Target.plan(),Nil{}},cells(events,on,code,params,d,h,b,k),around(r,m))

def safe_q0(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([True{},False{},False{},True{},True{},True{},True{}],P.pause(fuel(),W.Walk{W.Resting{W.EmptyStack{},locals(cells(events,on,code,params,d,h,b,k),spans,spc,True{},at,r0,r),0n,55n},program(get,leb),Target.plan(),Nil{}},cells(events,on,code,params,d,h,b,k),around(r,m)))

def safe_q1(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([False{}],P.next(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(events,on,params,code,32n,0n),around(r,m)))

def safe_q2(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([],P.next(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(User.safe_rows1(spans,spc,events,on,code,params,at),on,params,User.safe_code1(spans,spc,events,on,code,params,at),32n,1n),around(r,m)))

def safe_q3(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([True{},True{},True{},True{},True{},True{}],P.next(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(User.safe_rows2(spans,spc,events,on,code,params,at),on,params,User.safe_code2(spans,spc,events,on,code,params,at),32n,at),around(r,m)))

# The path "bare". Each stop waits before the next call.
def bare_begin(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> S.Value:
  P.running(fuel(),W.Walk{W.Resting{W.EmptyStack{},locals(cells(events,on,code,params,d,h,b,k),spans,spc,False{},at,r0,r),0n,55n},program(get,leb),Target.plan(),Nil{}},cells(events,on,code,params,d,h,b,k),around(r,m))

def bare_q0(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([True{},False{},False{},True{},True{},True{},True{}],P.pause(fuel(),W.Walk{W.Resting{W.EmptyStack{},locals(cells(events,on,code,params,d,h,b,k),spans,spc,False{},at,r0,r),0n,55n},program(get,leb),Target.plan(),Nil{}},cells(events,on,code,params,d,h,b,k),around(r,m)))

def bare_q1(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([True{},True{},True{},True{},True{},True{},True{}],P.next(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(events,on,params,code,32n,0n),around(r,m)))

# Bytes of stack that are left for a callee.
def small(code: W.Code) -> Bool:
  Nat.is_le(W.stack_need(code),120n)

def safe_call0(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.callee(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == W.emit(get,Get.input(events,on,code,params,0n,r,d,h,b,k),m,11n) : S.Value}:
  {==}

def safe_fits0(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, ok: {small(get) == True{} : Bool}) ->
  {P.fits(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == True{} : Bool}:
  ok

def safe_call1(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.callee(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == W.emit(get,Get.input(User.safe_rows1(spans,spc,events,on,code,params,at),on,User.safe_code1(spans,spc,events,on,code,params,at),params,1n,r,d,h,b,k),m,11n) : S.Value}:
  {==}

def safe_fits1(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, ok: {small(get) == True{} : Bool}) ->
  {P.fits(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == True{} : Bool}:
  ok

def safe_call2(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.callee(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == W.emit(get,Get.input(User.safe_rows2(spans,spc,events,on,code,params,at),on,User.safe_code2(spans,spc,events,on,code,params,at),params,at,r,d,h,b,k),m,11n) : S.Value}:
  {==}

def safe_fits2(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, ok: {small(get) == True{} : Bool}) ->
  {P.fits(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == True{} : Bool}:
  ok

def safe_start(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {safe_begin(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m) == P.ahead(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) : S.Value}:
  {==}

def safe_next0(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.resumed(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(events,on,params,code,32n,0n),around(r,m)) == P.ahead(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) : S.Value}:
  {==}

def safe_next1(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.resumed(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(User.safe_rows1(spans,spc,events,on,code,params,at),on,params,User.safe_code1(spans,spc,events,on,code,params,at),32n,1n),around(r,m)) == P.ahead(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) : S.Value}:
  {==}

def safe_next2(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.resumed(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(User.safe_rows2(spans,spc,events,on,code,params,at),on,params,User.safe_code2(spans,spc,events,on,code,params,at),32n,at),around(r,m)) == P.ahead(safe_q3(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) : S.Value}:
  {==}

# The last number is long, and its writer is called.
def safe_long(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([True{},True{},True{},True{},True{},True{},False{},True{},False{},True{},True{},True{},True{}],safe_q3(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m))

def safe_split(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.ahead(safe_q3(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == LM.select(spc,N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n,LM.low(spc)]),params),N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n,LM.leading(spc),LM.low(S.signed_shift(spc,7n))]),params),P.ahead(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m))) : S.Value}:
  {==}

def safe_call3(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.callee(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == W.run(leb,LM.arguments_in(W.BaseLocals{},k,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),B.low(64n,spc)),m) : S.Value}:
  {==}

def safe_fits3(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, ok: {small(leb) == True{} : Bool}) ->
  {P.fits(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == True{} : Bool}:
  ok

def safe_back(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +ys: List<&2,Nat>) ->
  {P.resumed(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),S.Good{S.Buffer{S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),ys}},around(r,m)) == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.joined(S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),ys),params) : S.Value}:
  {==}

def safe_last(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, ok: {small(leb) == True{} : Bool}, put: {W.run(leb,LM.arguments_in(W.BaseLocals{},k,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),B.low(64n,spc)),m) == S.Good{S.Buffer{S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spc))}} : S.Value}) ->
  {P.ahead(safe_q3(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}:
  +slow = P.ahead(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m))
  %Equal.sym(S.Value,P.ahead(safe_q3(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),LM.select(spc,N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n,LM.low(spc)]),params),N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n,LM.leading(spc),LM.low(S.signed_shift(spc,7n))]),params),slow),safe_split(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m)) : {_ == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}
  M.instruction(User.safe_rows3(spans,spc,events,on,code,params,at),on,params,User.safe_code3(spans,spc,events,on,code,params,at),16n,spc,slow,
    Equal.trans(S.Value,slow,P.resumed(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),S.Good{S.Buffer{S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spc))}},around(r,m)),N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params),
    P.called(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m),S.Good{S.Buffer{S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spc))}},safe_fits3(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,ok),Unit{},Equal.trans(S.Value,P.callee(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),W.run(leb,LM.arguments_in(W.BaseLocals{},k,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),B.low(64n,spc)),m),S.Good{S.Buffer{S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spc))}},safe_call3(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),put)),
    Equal.trans(S.Value,P.resumed(safe_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),S.Good{S.Buffer{S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spc))}},around(r,m)),N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.joined(S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spc))),params),N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params),
    safe_back(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,D.encode(10n,B.low(64n,spc))),
    M.slowly(User.safe_rows3(spans,spc,events,on,code,params,at),on,params,User.safe_code3(spans,spc,events,on,code,params,at),16n,spc))))

def safe_ran(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +ok: {small(get) == True{} : Bool}, fine: {small(leb) == True{} : Bool},
    got0: {W.emit(get,Get.input(events,on,code,params,0n,r,d,h,b,k),m,11n) == N.accessed(events,on,params,code,32n,0n) : S.Value}, got1: {W.emit(get,Get.input(User.safe_rows1(spans,spc,events,on,code,params,at),on,User.safe_code1(spans,spc,events,on,code,params,at),params,1n,r,d,h,b,k),m,11n) == N.accessed(User.safe_rows1(spans,spc,events,on,code,params,at),on,params,User.safe_code1(spans,spc,events,on,code,params,at),32n,1n) : S.Value}, got2: {W.emit(get,Get.input(User.safe_rows2(spans,spc,events,on,code,params,at),on,User.safe_code2(spans,spc,events,on,code,params,at),params,at,r,d,h,b,k),m,11n) == N.accessed(User.safe_rows2(spans,spc,events,on,code,params,at),on,params,User.safe_code2(spans,spc,events,on,code,params,at),32n,at) : S.Value}, put: {W.run(leb,LM.arguments_in(W.BaseLocals{},k,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),B.low(64n,spc)),m) == S.Good{S.Buffer{S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spc))}} : S.Value}) ->
  {safe_begin(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m) == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}:
  %Equal.sym(S.Value,safe_begin(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),P.ahead(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),safe_start(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m)) : {_ == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}
  %Equal.sym(S.Value,P.ahead(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),P.resumed(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(events,on,params,code,32n,0n),around(r,m)),P.called(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m),N.accessed(events,on,params,code,32n,0n),safe_fits0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,ok),Unit{},Equal.trans(S.Value,P.callee(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),W.emit(get,Get.input(events,on,code,params,0n,r,d,h,b,k),m,11n),N.accessed(events,on,params,code,32n,0n),safe_call0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),got0))) : {_ == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}
  %Equal.sym(S.Value,P.resumed(safe_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(events,on,params,code,32n,0n),around(r,m)),P.ahead(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),safe_next0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m)) : {_ == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}
  %Equal.sym(S.Value,P.ahead(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),P.resumed(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(User.safe_rows1(spans,spc,events,on,code,params,at),on,params,User.safe_code1(spans,spc,events,on,code,params,at),32n,1n),around(r,m)),P.called(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m),N.accessed(User.safe_rows1(spans,spc,events,on,code,params,at),on,params,User.safe_code1(spans,spc,events,on,code,params,at),32n,1n),safe_fits1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,ok),Unit{},Equal.trans(S.Value,P.callee(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),W.emit(get,Get.input(User.safe_rows1(spans,spc,events,on,code,params,at),on,User.safe_code1(spans,spc,events,on,code,params,at),params,1n,r,d,h,b,k),m,11n),N.accessed(User.safe_rows1(spans,spc,events,on,code,params,at),on,params,User.safe_code1(spans,spc,events,on,code,params,at),32n,1n),safe_call1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),got1))) : {_ == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}
  %Equal.sym(S.Value,P.resumed(safe_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(User.safe_rows1(spans,spc,events,on,code,params,at),on,params,User.safe_code1(spans,spc,events,on,code,params,at),32n,1n),around(r,m)),P.ahead(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),safe_next1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m)) : {_ == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}
  %Equal.sym(S.Value,P.ahead(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),P.resumed(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(User.safe_rows2(spans,spc,events,on,code,params,at),on,params,User.safe_code2(spans,spc,events,on,code,params,at),32n,at),around(r,m)),P.called(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m),N.accessed(User.safe_rows2(spans,spc,events,on,code,params,at),on,params,User.safe_code2(spans,spc,events,on,code,params,at),32n,at),safe_fits2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,ok),Unit{},Equal.trans(S.Value,P.callee(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),W.emit(get,Get.input(User.safe_rows2(spans,spc,events,on,code,params,at),on,User.safe_code2(spans,spc,events,on,code,params,at),params,at,r,d,h,b,k),m,11n),N.accessed(User.safe_rows2(spans,spc,events,on,code,params,at),on,params,User.safe_code2(spans,spc,events,on,code,params,at),32n,at),safe_call2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),got2))) : {_ == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}
  %Equal.sym(S.Value,P.resumed(safe_q2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(User.safe_rows2(spans,spc,events,on,code,params,at),on,params,User.safe_code2(spans,spc,events,on,code,params,at),32n,at),around(r,m)),P.ahead(safe_q3(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),safe_next2(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m)) : {_ == N.state(User.safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(User.safe_code3(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spc)),params) : S.Value}
  safe_last(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,fine,put)

def bare_call0(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.callee(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == W.emit(get,Get.input(events,on,code,params,0n,r,d,h,b,k),m,11n) : S.Value}:
  {==}

def bare_fits0(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, ok: {small(get) == True{} : Bool}) ->
  {P.fits(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == True{} : Bool}:
  ok

def bare_start(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {bare_begin(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m) == P.ahead(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) : S.Value}:
  {==}

def bare_next0(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.resumed(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(events,on,params,code,32n,0n),around(r,m)) == P.ahead(bare_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) : S.Value}:
  {==}

# The last number is long, and its writer is called.
def bare_long(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([True{},True{},True{},True{},True{},True{},False{},True{},False{},True{},True{},True{},True{}],bare_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m))

def bare_split(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.ahead(bare_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == LM.select(spans,N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n,LM.low(spans)]),params),N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n,LM.leading(spans),LM.low(S.signed_shift(spans,7n))]),params),P.ahead(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m))) : S.Value}:
  {==}

def bare_call1(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {P.callee(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == W.run(leb,LM.arguments_in(W.BaseLocals{},k,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),B.low(64n,spans)),m) : S.Value}:
  {==}

def bare_fits1(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, ok: {small(leb) == True{} : Bool}) ->
  {P.fits(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == True{} : Bool}:
  ok

def bare_back(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +ys: List<&2,Nat>) ->
  {P.resumed(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),S.Good{S.Buffer{S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),ys}},around(r,m)) == N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.joined(S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),ys),params) : S.Value}:
  {==}

def bare_last(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, ok: {small(leb) == True{} : Bool}, put: {W.run(leb,LM.arguments_in(W.BaseLocals{},k,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),B.low(64n,spans)),m) == S.Good{S.Buffer{S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spans))}} : S.Value}) ->
  {P.ahead(bare_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)) == N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spans)),params) : S.Value}:
  +slow = P.ahead(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m))
  %Equal.sym(S.Value,P.ahead(bare_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),LM.select(spans,N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n,LM.low(spans)]),params),N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n,LM.leading(spans),LM.low(S.signed_shift(spans,7n))]),params),slow),bare_split(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m)) : {_ == N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spans)),params) : S.Value}
  M.instruction(User.bare_rows1(spans,spc,events,on,code,params,at),on,params,User.bare_code1(spans,spc,events,on,code,params,at),16n,spans,slow,
    Equal.trans(S.Value,slow,P.resumed(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),S.Good{S.Buffer{S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spans))}},around(r,m)),N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spans)),params),
    P.called(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m),S.Good{S.Buffer{S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spans))}},bare_fits1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,ok),Unit{},Equal.trans(S.Value,P.callee(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),W.run(leb,LM.arguments_in(W.BaseLocals{},k,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),B.low(64n,spans)),m),S.Good{S.Buffer{S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spans))}},bare_call1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),put)),
    Equal.trans(S.Value,P.resumed(bare_long(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),S.Good{S.Buffer{S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spans))}},around(r,m)),N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.joined(S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spans))),params),N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spans)),params),
    bare_back(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,D.encode(10n,B.low(64n,spans))),
    M.slowly(User.bare_rows1(spans,spc,events,on,code,params,at),on,params,User.bare_code1(spans,spc,events,on,code,params,at),16n,spans))))

def bare_ran(+get: W.Code, +leb: W.Code, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +ok: {small(get) == True{} : Bool}, fine: {small(leb) == True{} : Bool},
    got0: {W.emit(get,Get.input(events,on,code,params,0n,r,d,h,b,k),m,11n) == N.accessed(events,on,params,code,32n,0n) : S.Value}, put: {W.run(leb,LM.arguments_in(W.BaseLocals{},k,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),B.low(64n,spans)),m) == S.Good{S.Buffer{S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),D.encode(10n,B.low(64n,spans))}} : S.Value}) ->
  {bare_begin(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m) == N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spans)),params) : S.Value}:
  %Equal.sym(S.Value,bare_begin(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),P.ahead(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),bare_start(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m)) : {_ == N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spans)),params) : S.Value}
  %Equal.sym(S.Value,P.ahead(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),P.resumed(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(events,on,params,code,32n,0n),around(r,m)),P.called(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m),N.accessed(events,on,params,code,32n,0n),bare_fits0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,ok),Unit{},Equal.trans(S.Value,P.callee(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),W.emit(get,Get.input(events,on,code,params,0n,r,d,h,b,k),m,11n),N.accessed(events,on,params,code,32n,0n),bare_call0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),got0))) : {_ == N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spans)),params) : S.Value}
  %Equal.sym(S.Value,P.resumed(bare_q0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),N.accessed(events,on,params,code,32n,0n),around(r,m)),P.ahead(bare_q1(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m),around(r,m)),bare_next0(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m)) : {_ == N.state(User.bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(User.bare_code1(spans,spc,events,on,code,params,at),16n <> Parts.unsigned(spans)),params) : S.Value}
  bare_last(get,leb,spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,fine,put)

def spare_stack() -> Nat:
  Nat.sub(LM.allowance(getter()),9n)

def got_in(+fuel: Nat, +rows: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {W.emit_with(getter(),Get.input(rows,on,code,params,slot,r,d,h,b,k),m,11n,fuel) == E.paths_in(rows,on,code,params,slot,32n,Y.Procedure{Call.code(),9n+spare_stack(),W.BaseLocals{}},fuel,k,m) : S.Value}:
  {==}

def got(+rows: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {W.emit(getter(),Get.input(rows,on,code,params,slot,r,d,h,b,k),m,11n) == N.accessed(rows,on,params,code,32n,slot) : S.Value}:
  Get.accessed(spare_stack(),getter(),32n,rows,on,code,params,slot,r,d,h,b,k,m,got_in(10n,rows,on,code,params,slot,r,d,h,b,k,m))

def number() -> {Target.callee2505() == Target.writer0() : W.Code}:
  {==}

def put(+xs: List<&2,Nat>, +x: Nat, +k: Nat, +m: Nat) ->
  {W.run(Target.callee2505(),LM.arguments_in(W.BaseLocals{},k,xs,B.low(64n,x)),m) == S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  %Equal.sym(W.Code,Target.callee2505(),Target.writer0(),number()) : {W.run(_,LM.arguments_in(W.BaseLocals{},k,xs,B.low(64n,x)),m) == S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}
  Alone.ran(W.BaseLocals{},xs,x,k,m)

def get_small() -> {small(getter()) == True{} : Bool}:
  {==}

def leb_small() -> {small(Target.callee2505()) == True{} : Bool}:
  {==}

def enough() -> {Nat.is_le(W.stack_need(Target.code()),144n) == True{} : Bool}:
  {==}

def size() -> {fuel() == Nat.add(W.code_size(Target.code()),W.plan_size(Target.plan())) : Nat}:
  {==}

def same() -> {program(getter(),Target.callee2505()) == Target.code() : W.Code}:
  {==}

def Target.execution(spans,spc,events,on,code,params,checked,at,r0,r,d,h,b,k,m):
  match checked:
    case True{}:
      +spans = spans
      +spc = spc
      +events = events
      +on = on
      +code = code
      +params = params
      +at = at
      +r0 = r0
      +r = r
      +d = d
      +h = h
      +b = b
      +k = k
      +m = m
      Equal.trans(S.Value,W.run_beside(1n,0n,Target.code(),Target.inputs(spans,spc,events,on,code,params,True{},at,r0,r,d,h,b,k),m,Target.plan(),[0n,1n,2n,25n],55n,144n),S.Good{User.safe_end(spans,spc,events,on,code,params,at)},G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,True{},at),S.Modulo{m}),
        M.beside(1n,program(getter(),Target.callee2505()),Target.code(),Target.plan(),Target.inputs(spans,spc,events,on,code,params,True{},at,r0,r,d,h,b,k),locals(cells(events,on,code,params,d,h,b,k),spans,spc,True{},at,r0,r),cells(events,on,code,params,d,h,b,k),W.Header{h,W.Rows{d,9n,spare(),events}},W.Cell{4n,W.Flag{on},W.Cell{5n,W.Header{k,W.Packed{b,S.count(code),code}},W.Cell{115n,W.Long{params},W.Unknown{}}}},
          fuel(),r,m,[0n,1n,2n,25n],55n,144n,S.Good{User.safe_end(spans,spc,events,on,code,params,at)},same(),size(),{==},{==},{==},enough(),
          safe_ran(getter(),Target.callee2505(),spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,get_small(),leb_small(),
            got(events,on,code,params,0n,r,d,h,b,k,m),
            got(User.safe_rows1(spans,spc,events,on,code,params,at),on,User.safe_code1(spans,spc,events,on,code,params,at),params,1n,r,d,h,b,k,m),
            got(User.safe_rows2(spans,spc,events,on,code,params,at),on,User.safe_code2(spans,spc,events,on,code,params,at),params,at,r,d,h,b,k,m),
            put(S.concat(User.safe_code3(spans,spc,events,on,code,params,at),[16n]),spc,k,m))),
        Equal.sym(S.Value,G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,True{},at),S.Modulo{m}),S.Good{User.safe_end(spans,spc,events,on,code,params,at)},User.wrapping(spans,spc,events,on,code,params,True{},at,m)))
    case False{}:
      +spans = spans
      +spc = spc
      +events = events
      +on = on
      +code = code
      +params = params
      +at = at
      +r0 = r0
      +r = r
      +d = d
      +h = h
      +b = b
      +k = k
      +m = m
      Equal.trans(S.Value,W.run_beside(1n,0n,Target.code(),Target.inputs(spans,spc,events,on,code,params,False{},at,r0,r,d,h,b,k),m,Target.plan(),[0n,1n,2n,25n],55n,144n),S.Good{User.bare_end(spans,spc,events,on,code,params,at)},G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,False{},at),S.Modulo{m}),
        M.beside(1n,program(getter(),Target.callee2505()),Target.code(),Target.plan(),Target.inputs(spans,spc,events,on,code,params,False{},at,r0,r,d,h,b,k),locals(cells(events,on,code,params,d,h,b,k),spans,spc,False{},at,r0,r),cells(events,on,code,params,d,h,b,k),W.Header{h,W.Rows{d,9n,spare(),events}},W.Cell{4n,W.Flag{on},W.Cell{5n,W.Header{k,W.Packed{b,S.count(code),code}},W.Cell{115n,W.Long{params},W.Unknown{}}}},
          fuel(),r,m,[0n,1n,2n,25n],55n,144n,S.Good{User.bare_end(spans,spc,events,on,code,params,at)},same(),size(),{==},{==},{==},enough(),
          bare_ran(getter(),Target.callee2505(),spans,spc,events,on,code,params,at,r0,r,d,h,b,k,m,get_small(),leb_small(),
            got(events,on,code,params,0n,r,d,h,b,k,m),
            put(S.concat(User.bare_code1(spans,spc,events,on,code,params,at),[16n]),spans,k,m))),
        Equal.sym(S.Value,G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,False{},at),S.Modulo{m}),S.Good{User.bare_end(spans,spc,events,on,code,params,at)},User.wrapping(spans,spc,events,on,code,params,False{},at,m)))

