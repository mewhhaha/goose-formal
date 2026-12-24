import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./EmissionMachine.bend as H
import ./Emission.bend as N
import ./EventMachine.bend as E
import ./EventInstruction.bend as I
import ./Fields.bend as Y
import ./LebCall.bend as Call
import ./Parts.bend as Parts
import ./LebWrite.bend as LW
import ./SignedAddress.bend as A
import ./SignedAddressMachine.bend as AM
import ./SignedConst.bend as SC
import ./SignedConstMachine.bend as SM
import ./Refine.bend as Refine
import ./ProcedureSteps.bend as P
import ./Target.bend as Target
import ./LebMachine.bend as LM
import ./Leb.bend as D
import ./Bits.bend as B
import ./Octet.bend as Octet
import ./Wasm.bend as W

import ./PROOF.bend as User
def around(r: Nat, m: Nat) -> P.Around:
  P.Around{0n,r,[0n,1n,2n,25n,33n,35n],m,96n}

def cells(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, params: Nat, frame: Nat, needs: Bool, d: Nat, h: Nat, b: Nat, k: Nat) -> W.Slot:
  W.Cell{0n,W.Header{h,W.Rows{d,9n,W.Reserved{H.row()},events}},W.Cell{4n,W.Flag{on},W.Cell{5n,W.Header{k,W.Packed{b,S.count(code),code}},
    W.Cell{115n,W.Long{params},W.Cell{172n,W.Long{frame},W.Cell{188n,W.Flag{needs},W.Unknown{}}}}}}}

def locals(r: Nat, fields: W.Slot, offset: Nat, wide: Bool) -> W.Locals:
  W.SetAt{1n,W.Long{offset},W.SetAt{0n,W.Record{r,0n,fields},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}}

def program(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code) -> W.Code:
  W.Block{W.Step{W.Get{0n},
    W.Step{W.Large32{W.Groups{105n, 2n}},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Small32{188n},
    W.Step{W.Add32{},
    W.Step{W.True32{},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Set{2n},
    W.Step{W.True32{},
    W.Step{W.Set{3n},
    W.Step{W.Get{2n},
    W.Step{W.True32{},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Get{3n},
    W.Step{W.StoreByte{},
    W.Step{W.Get{0n},
    W.Step{W.Get{0n},
    W.Step{W.Large32{W.Groups{105n, 2n}},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Small32{172n},
    W.Step{W.Add32{},
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, Target.callee3069(),
    W.Step{W.Load64{},
    W.Call{W.Groups{101n, 14n}, 2n, f1893,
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
    W.Step{W.Set{2n},
    W.Step{W.Get{1n},
    W.Step{W.Set{4n},
    W.Step{W.ReadAliases{},
    W.Step{W.Set{3n},
    W.Block{W.Block{W.Step{W.Get{4n},
    W.Step{W.Const64{0n},
    W.Step{W.Eq64{},
    W.Step{W.BrIf{0n},
    W.Step{W.Get{2n},
    W.Step{W.Get{4n},
    W.Call{W.Groups{106n, 14n}, 2n, f1898,
    W.Step{W.Get{2n},
    W.Step{W.Const64{106n},
    W.Call{W.Groups{107n, 14n}, 2n, f1899,
    W.End{}}}}}}}}}}},
    W.Step{W.Get{3n},
    W.Step{W.RestoreAliases{},
    W.Step{W.Br{0n},
    W.End{}}}}},
    W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    W.End{}}


def fuel() -> Nat: Nat.add(W.code_size(program(W.End{},W.End{},W.End{})),W.plan_size(Target.plan()))


def begin(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +ls: W.Locals, +fields: W.Slot, +r: Nat, +m: Nat) -> S.Value:
  P.running(fuel(),W.Walk{W.Resting{W.EmptyStack{},ls,0n,23n},program(f1893,f1898,f1899),Target.plan(),Nil{}},fields,around(r,m))

def p1(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +ls: W.Locals, +fields: W.Slot, +r: Nat, +m: Nat) -> P.Stop:
  P.pause(fuel(),W.Walk{W.Resting{W.EmptyStack{},ls,0n,23n},program(f1893,f1898,f1899),Target.plan(),Nil{}},fields,around(r,m))

def q1(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> P.Stop:
  P.taken([True{}, True{}, True{}, True{}, True{}, True{}],p1(f1893,f1898,f1899,locals(r,cells(events,on,code,params,frame,needs,d,h,b,k),offset,wide),cells(events,on,code,params,frame,needs,d,h,b,k),r,m))

def n2(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>) -> P.Stop:
  P.next(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),N.appended(rows,code,y <> ys),around(r,m))

def q2(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>) -> P.Stop:
  P.taken([True{}, True{}, True{}, False{}],n2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys))

def n3(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>) -> P.Stop:
  P.next(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},around(r,m))

def q3(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>) -> P.Stop:
  P.taken([],n3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs))

def n4(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> P.Stop:
  P.next(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),S.Good{S.Buffer{S.concat(S.concat(code,y <> ys),z <> zs),[w]}},around(r,m))


def w0(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> {begin(f1893,f1898,f1899,locals(r,cells(events,on,code,params,frame,needs,d,h,b,k),offset,wide),cells(events,on,code,params,frame,needs,d,h,b,k),r,m) == P.ahead(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)) : S.Value}:
  {==}

def w1(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>) -> {P.resumed(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),N.appended(rows,code,y <> ys),around(r,m)) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},P.ahead(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),around(r,m))) : S.Value}:
  {==}

def w2(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>) -> {P.resumed(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},around(r,m)) == P.ahead(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),around(r,m)) : S.Value}:
  {==}

def w3(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {P.resumed(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),S.Good{S.Buffer{S.concat(S.concat(code,y <> ys),z <> zs),[w]}},around(r,m)) == S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(S.concat(code,y <> ys),z <> zs),[w]),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}} : S.Value}:
  {==}

def glued(+xs: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {S.concat(S.concat(xs,z <> zs),[w]) == S.concat(xs,z <> S.append(zs,w)) : List<&2,Nat>}:
  %Equal.sym(List<&2,Nat>,S.append(zs,w),S.concat(zs,[w]),LW.last(zs,w)) : {S.concat(S.concat(xs,z <> zs),[w]) == S.concat(xs,z <> _) : List<&2,Nat>}
  Parts.assoc(xs,z <> zs,[w])

# The run of the caller, for callees given by their results.
def wasm(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat,
         fit1: {P.fits(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)) == True{} : Bool}, get: {P.callee(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)) == N.appended(rows,code,y <> ys) : S.Value},
         fit2: {P.fits(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),around(r,m)) == True{} : Bool}, constant: {P.callee(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),around(r,m)) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}} : S.Value},
         fit3: {P.fits(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),around(r,m)) == True{} : Bool}, op: {P.callee(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),around(r,m)) == S.Good{S.Buffer{S.concat(S.concat(code,y <> ys),z <> zs),[w]}} : S.Value}) ->
  {begin(f1893,f1898,f1899,locals(r,cells(events,on,code,params,frame,needs,d,h,b,k),offset,wide),cells(events,on,code,params,frame,needs,d,h,b,k),r,m) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  %glued(S.concat(code,y <> ys),z,zs,w) : {begin(f1893,f1898,f1899,locals(r,cells(events,on,code,params,frame,needs,d,h,b,k),offset,wide),cells(events,on,code,params,frame,needs,d,h,b,k),r,m) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{_,Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}
  +to : S.Value = S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(S.concat(code,y <> ys),z <> zs),[w]),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}})
  +third = Equal.trans(S.Value,P.ahead(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),around(r,m)),P.resumed(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),S.Good{S.Buffer{S.concat(S.concat(code,y <> ys),z <> zs),[w]}},around(r,m)),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(S.concat(code,y <> ys),z <> zs),[w]),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},P.called(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),around(r,m),S.Good{S.Buffer{S.concat(S.concat(code,y <> ys),z <> zs),[w]}},fit3,Unit{},op),w3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w))
  +second = Equal.trans(S.Value,P.ahead(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),around(r,m)),P.resumed(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},around(r,m)),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(S.concat(code,y <> ys),z <> zs),[w]),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},P.called(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),around(r,m),S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},fit2,Unit{},constant),
    Equal.trans(S.Value,P.resumed(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},around(r,m)),P.ahead(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),around(r,m)),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(S.concat(code,y <> ys),z <> zs),[w]),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},w2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),third))
  Equal.trans(S.Value,begin(f1893,f1898,f1899,locals(r,cells(events,on,code,params,frame,needs,d,h,b,k),offset,wide),cells(events,on,code,params,frame,needs,d,h,b,k),r,m),P.ahead(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)),to,w0(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),
    Equal.trans(S.Value,P.ahead(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)),P.resumed(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),N.appended(rows,code,y <> ys),around(r,m)),to,P.called(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m),N.appended(rows,code,y <> ys),fit1,Unit{},get),
      %second : {P.resumed(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),N.appended(rows,code,y <> ys),around(r,m)) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},_) : S.Value}
      w1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys)))

def called0(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> {P.callee(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)) == W.emit(f1893,W.SetAt{1n,W.Long{frame},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n) : S.Value}:
  {==}

def called1(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>) -> {P.callee(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),around(r,m)) == W.signed_const(f1898,W.SetAt{1n,W.Wide{offset},W.SetAt{0n,W.Output{k,S.concat(code,y <> ys),11n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) : S.Value}:
  {==}

def called2(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>) -> {P.callee(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),around(r,m)) == W.run(f1899,W.SetAt{1n,W.Wide{106n},W.SetAt{0n,W.Output{k,S.concat(S.concat(code,y <> ys),z <> zs),1n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) : S.Value}:
  {==}

def fit0(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, it: {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(f1893)), 96n)) == True{} : Bool}) -> {P.fits(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)) == True{} : Bool}:
  it

def fit1(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, it: {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(f1898)), 96n)) == True{} : Bool}) -> {P.fits(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys),around(r,m)) == True{} : Bool}:
  it

def fit2(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, it: {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(f1899)), 96n)) == True{} : Bool}) -> {P.fits(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs),around(r,m)) == True{} : Bool}:
  it

def small0() -> {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(Target.callee1893())), 96n)) == True{} : Bool}:
  {==}

def small1() -> {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(Target.callee1898())), 96n)) == True{} : Bool}:
  {==}

def small2() -> {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(Target.callee1899())), 96n)) == True{} : Bool}:
  {==}
def leb_space() -> Nat:
  LM.allowance(Target.callee1893())

def leb_k() -> LM.Layout:
  LM.layout_in(Target.writer0(),leb_space())

def leb_ops() -> W.Code:
  LM.body(Target.writer0())

def leb_emitted(+base: W.Locals, +fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {W.run_in(Target.writer0(),LM.arguments_in(base,ptr,xs,x),m,fuel,leb_space()) == LM.entry_in(base,leb_k(),leb_ops(),ptr,xs,x,m,fuel,fuel) : S.Value}:
  {==}

def leb_start(+base: W.Locals, +n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {LM.section_in(base,leb_k(),leb_ops(),ptr,xs,x,m,10n,n) == LM.run(n,leb_k(),leb_ops(),LM.start_in(base,leb_k(),ptr,xs,x),ptr,xs,Nil{},x,m) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+i:
      {==}

def leb_step(n: Nat, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat, +i: Nat, +m: Nat) ->
  {LM.attempt(1n+n,leb_k(),leb_ops(),ls,ptr,xs,ys,x,i,i,m) == LM.transition(n,leb_k(),leb_ops(),ls,ptr,xs,ys,x,i,m) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      {==}

law leb_traversal:
  for +n: Nat
  for +ls: W.Locals
  for +ptr: Nat
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +x: Nat
  for +m: Nat
  for fit: D.Fits(n,x)
  for room: LM.Room(n,S.count(ys))
  {LM.run(n,leb_k(),leb_ops(),ls,ptr,xs,ys,x,m) == S.Good{S.Buffer{xs,S.concat(ys,D.encode(n,x))}} : S.Value}

def leb_traversal(n,ls,ptr,xs,ys,x,m,fit,room):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      +rhs : S.Value = S.Good{S.Buffer{xs,S.concat(ys,D.encode(1n+i,x))}}
      +a = LM.run(1n+i,leb_k(),leb_ops(),ls,ptr,xs,ys,x,m)
      +b = LM.transition(i,leb_k(),leb_ops(),ls,ptr,xs,ys,x,S.count(ys),m)
      Equal.trans(S.Value,a,b,rhs,leb_step(i,ls,ptr,xs,ys,x,S.count(ys),m),
        LM.advance(i,leb_k(),leb_ops(),ls,ptr,xs,ys,x,m,fit,room,
          +next => +bs => f => r => leb_traversal(i,next,ptr,xs,bs,B.high(7n,x),m,f,r)))

def leb_complete(+base: W.Locals, +n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat, fit: D.Fits(n,x), room: LM.Room(n,0n)) ->
  {LM.section_in(base,leb_k(),leb_ops(),ptr,xs,x,m,10n,n) == S.Good{S.Buffer{xs,D.encode(n,x)}} : S.Value}:
  +ls = LM.start_in(base,leb_k(),ptr,xs,x)
  +a = LM.section_in(base,leb_k(),leb_ops(),ptr,xs,x,m,10n,n)
  +b = LM.run(n,leb_k(),leb_ops(),ls,ptr,xs,Nil{},x,m)
  +c : S.Value = S.Good{S.Buffer{xs,D.encode(n,x)}}
  Equal.trans(S.Value,a,b,c,leb_start(base,n,ptr,xs,x,m),leb_traversal(n,ls,ptr,xs,Nil{},x,m,fit,room))

def leb_pick(+base: W.Locals, +fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat,
         done: {LM.section_in(base,leb_k(),leb_ops(),ptr,xs,x,m,fuel,fuel) == S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}) ->
  {W.run_in(Target.writer0(),LM.arguments_in(base,ptr,xs,x),m,fuel,leb_space()) ==
   S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}:
  +slow = LM.section_in(base,leb_k(),leb_ops(),ptr,xs,x,m,fuel,fuel)
  +expected : S.Value = S.Good{S.Buffer{xs,D.encode(10n,x)}}
  Equal.trans(S.Value,W.run_in(Target.writer0(),LM.arguments_in(base,ptr,xs,x),m,fuel,leb_space()),
    LM.entry_in(base,leb_k(),leb_ops(),ptr,xs,x,m,fuel,fuel),expected,
    leb_emitted(base,fuel,ptr,xs,x,m),LM.fast(xs,x,slow,done))

def leb_correct_in(+base: W.Locals, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_in(Target.writer0(),LM.arguments_in(base,ptr,xs,B.low(64n,x)),m,10n,leb_space()) ==
   S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  +v = B.low(64n,x)
  done = leb_complete(base,10n,ptr,xs,v,m,D.word(x),LM.capacity())
  leb_pick(base,10n,ptr,xs,v,m,done)

def leb_correct(+xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_in(Target.writer0(),LM.arguments_in(W.BaseLocals{},ptr,xs,B.low(64n,x)),m,10n,leb_space()) ==
   S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  leb_correct_in(W.BaseLocals{},xs,x,ptr,m)

def leb_checked(+base: W.Locals, +code: W.Code, +budget: Nat, +ptr: Nat, +m: Nat, +x: Nat,
            proof: {W.run_in(code,LM.arguments_in(base,ptr,Nil{},B.low(64n,x)),m,10n,budget) ==
                    S.Good{S.Buffer{Nil{},D.encode(10n,B.low(64n,x))}} : S.Value}) ->
  Y.Obligation(Y.Unsigned{x},Y.Procedure{code,budget,base},ptr,m):
  proof

def leb_all_in(+base: W.Locals, fs: List<&2,Y.Field>, +ptr: Nat, +m: Nat) -> Y.Calls(fs,Y.Procedure{Target.writer0(),leb_space(),base},ptr,m):
  match fs:
    case Nil{}:
      Unit{}
    case Y.Byte{x} <> rest:
      (Unit{},leb_all_in(base,rest,ptr,m))
    case Y.Raw{data} <> rest:
      (Unit{},leb_all_in(base,rest,ptr,m))
    case Y.Unsigned{+x} <> rest:
      (leb_checked(base,Target.writer0(),leb_space(),ptr,m,x,leb_correct_in(base,Nil{},x,ptr,m)),leb_all_in(base,rest,ptr,m))

def leb_all(fs: List<&2,Y.Field>, +ptr: Nat, +m: Nat) ->
  Y.Calls(fs,Y.Procedure{Target.writer0(),leb_space(),W.BaseLocals{}},ptr,m):
  leb_all_in(W.BaseLocals{},fs,ptr,m)

def leb_linked(+body: W.Code, +ls: W.Locals, +m: Nat, +run: S.Value, +source: S.Value, +want: S.Value,
           actual: {W.emit_with(body,ls,m,11n,10n) == run : S.Value}, proof: {run == source : S.Value},
           result: {source == want : S.Value}) -> {W.emit(body,ls,m,11n) == want : S.Value}:
  Equal.trans(S.Value,W.emit_with(body,ls,m,11n,10n),run,want,actual,Equal.trans(S.Value,run,source,want,proof,result))

def leb_writes(+t: Nat, +slot: Nat, +k: Nat, +m: Nat) -> Y.Calls(E.fields(t,slot),Y.Procedure{Target.writer0(),leb_space(),W.BaseLocals{}},k,m):
  leb_all(E.fields(t,slot),k,m)

def leb_finished_with(+w: Y.Writer, +t: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +k: Nat, +m: Nat,
                  calls: Y.Calls(E.fields(t,slot),w,k,m)) ->
  {E.paths_in(events,on,code,params,slot,t,w,10n,k,m) == E.source(events,on,code,params,slot,t) : S.Value}:
  E.completed(events,on,code,params,slot,t,w,k,m,calls)

def leb_accessed(+fn: W.Code, +t: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat,
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
             actual: {W.emit_with(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n,10n) ==
                      E.paths_in(events,on,code,params,slot,t,Y.Procedure{Target.writer0(),leb_space(),W.BaseLocals{}},10n,k,m) : S.Value}) ->
  {W.emit(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n) ==
   N.accessed(events,on,params,code,t,slot) : S.Value}:
  leb_linked(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,
    E.paths_in(events,on,code,params,slot,t,Y.Procedure{Target.writer0(),leb_space(),W.BaseLocals{}},10n,k,m),
    E.source(events,on,code,params,slot,t),N.accessed(events,on,params,code,t,slot),actual,
    leb_finished_with(Y.Procedure{Target.writer0(),leb_space(),W.BaseLocals{}},t,events,on,code,params,slot,k,m,leb_writes(t,slot,k,m)),
    N.registered(events,on,code,params,slot,t))


def get_in(+fuel: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {W.emit_with(Target.callee1893(),W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n,fuel) ==
   E.paths_in(events,on,code,params,slot,32n,Y.Procedure{Target.writer0(),leb_space(),W.BaseLocals{}},fuel,k,m) : S.Value}:
  {==}

def get_from(+fn: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, actual: {W.emit_with(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n,10n) ==
   E.paths_in(events,on,code,params,slot,32n,Y.Procedure{Target.writer0(),leb_space(),W.BaseLocals{}},10n,k,m) : S.Value}) ->
  {W.emit(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n) == N.accessed(events,on,params,code,32n,slot) : S.Value}:
  leb_accessed(fn,32n,events,on,code,params,slot,r,d,h,b,k,m,actual)
def get_ran(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {W.emit(Target.callee1893(),W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n) == N.accessed(events,on,params,code,32n,slot) : S.Value}:
  get_from(Target.callee1893(),events,on,code,params,slot,r,d,h,b,k,m,get_in(10n,events,on,code,params,slot,r,d,h,b,k,m))


def const_paths(+xs: List<&2,Nat>, +x: Nat, +wide: Bool, +ptr: Nat, +m: Nat) ->
  {W.constant_result(Target.callee1898(),W.SetAt{1n,W.Wide{x},W.SetAt{0n,W.Output{ptr,xs,11n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) == AM.paths(xs,x,wide) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}
def const_from(+code: W.Code, +ls: W.Locals, +m: Nat, +paths: S.Value, +to: S.Value, space: {W.reservation(code) == 56n : Nat},
               ran: {W.constant_result(code,ls,m) == paths : S.Value}, are: {paths == to : S.Value}) -> {W.signed_const(code,ls,m) == to : S.Value}:
  Equal.trans(S.Value,W.signed_const(code,ls,m),W.constant_result(code,ls,m),to,SM.checked(code,ls,m,space),
    Equal.trans(S.Value,W.constant_result(code,ls,m),paths,to,ran,are))

def const_space() -> {W.reservation(Target.callee1898()) == 56n : Nat}:
  {==}

def const_ran(+xs: List<&2,Nat>, +x: Nat, +wide: Bool, +ptr: Nat, +m: Nat) ->
  {W.signed_const(Target.callee1898(),W.SetAt{1n,W.Wide{x},W.SetAt{0n,W.Output{ptr,xs,11n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) == S.Good{S.Buffer{xs,A.bytes(x,wide)}} : S.Value}:
  const_from(Target.callee1898(),W.SetAt{1n,W.Wide{x},W.SetAt{0n,W.Output{ptr,xs,11n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m,AM.paths(xs,x,wide),S.Good{S.Buffer{xs,A.bytes(x,wide)}},const_space(),const_paths(xs,x,wide,ptr,m),AM.emitted(xs,x,wide))


def op_ran(+xs: List<&2,Nat>, +wide: Bool, +ptr: Nat, +m: Nat) ->
  {W.run(Target.callee1899(),W.SetAt{1n,W.Wide{106n},W.SetAt{0n,W.Output{ptr,xs,1n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) == S.Good{S.Buffer{xs,[A.opcode(wide)]}} : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def ran0(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, it: {W.emit(f1893,W.SetAt{1n,W.Long{frame},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n) == N.accessed(events,on,params,code,32n,frame) : S.Value}) -> {P.callee(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)) == N.accessed(events,on,params,code,32n,frame) : S.Value}:
  Equal.trans(S.Value,P.callee(q1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),around(r,m)),W.emit(f1893,W.SetAt{1n,W.Long{frame},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n),N.accessed(events,on,params,code,32n,frame),called0(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),it)

def ran1(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +it: {W.signed_const(f1898,W.SetAt{1n,W.Wide{offset},W.SetAt{0n,W.Output{k,S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),11n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),A.bytes(offset,wide)}} : S.Value}) -> {P.callee(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame)),around(r,m)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)}} : S.Value}:
  %User.spelled(offset,wide) : {P.callee(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame)),around(r,m)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),_}} : S.Value}
  Equal.trans(S.Value,P.callee(q2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame)),around(r,m)),W.signed_const(f1898,W.SetAt{1n,W.Wide{offset},W.SetAt{0n,W.Output{k,S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),11n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m),S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),A.bytes(offset,wide)}},called1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame)),it)

def ran2(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, it: {W.run(f1899,W.SetAt{1n,W.Wide{106n},W.SetAt{0n,W.Output{k,S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)),1n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) == S.Good{S.Buffer{S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)),[A.opcode(wide)]}} : S.Value}) -> {P.callee(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide)),around(r,m)) == S.Good{S.Buffer{S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)),[A.opcode(wide)]}} : S.Value}:
  Equal.trans(S.Value,P.callee(q3(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide)),around(r,m)),W.run(f1899,W.SetAt{1n,W.Wide{106n},W.SetAt{0n,W.Output{k,S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)),1n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m),S.Good{S.Buffer{S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)),[A.opcode(wide)]}},called2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide)),it)

def wrote1(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> {User.ask1(C.body8(),S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)}} : S.Value}:
  %User.spelled(offset,wide) : {User.ask1(C.body8(),S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),_}} : S.Value}
  User.meant1(S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide))

def compiled(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
           room0: {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(f1893)), 96n)) == True{} : Bool}, +it0: {W.emit(f1893,W.SetAt{1n,W.Long{frame},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n) == N.accessed(events,on,params,code,32n,frame) : S.Value},
           room1: {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(f1898)), 96n)) == True{} : Bool}, +it1: {W.signed_const(f1898,W.SetAt{1n,W.Wide{offset},W.SetAt{0n,W.Output{k,S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),11n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),A.bytes(offset,wide)}} : S.Value},
           room2: {Cmp.is_le(Nat.cmp(W.peak(W.stack_use(f1899)), 96n)) == True{} : Bool}, +it2: {W.run(f1899,W.SetAt{1n,W.Wide{106n},W.SetAt{0n,W.Output{k,S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)),1n,W.Unknown{}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}},m) == S.Good{S.Buffer{S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)),[A.opcode(wide)]}} : S.Value}) -> {begin(f1893,f1898,f1899,locals(r,cells(events,on,code,params,frame,needs,d,h,b,k),offset,wide),cells(events,on,code,params,frame,needs,d,h,b,k),r,m) == User.result(events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m) : S.Value}:
  wasm(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide),fit0(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,room0),ran0(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,it0),fit1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),room1),ran1(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,it1),fit2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),room2),ran2(f1893,f1898,f1899,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,it2))

def captured(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> {G.eval(C.tree(),User.e0(S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide)),S.Modulo{m}) == User.result(events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m) : S.Value}:
  +env = User.e0(S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide))
  %Equal.sym(G.Expr,G.prepare(C.tree(),env),User.shape(User.unrolled(),C.body8(),C.body13()),User.ready(env)) : {G.execute(_,env,S.Modulo{m}) == User.result(events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m) : S.Value}
  User.source(User.unrolled(),C.body8(),C.body13(),S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide),User.meant0(events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide)),wrote1(events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m),User.meant2(S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),User.tag(wide),User.digits(offset,wide),A.opcode(wide)))

def ran(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> {begin(Target.callee1893(),Target.callee1898(),Target.callee1899(),locals(r,cells(events,on,code,params,frame,needs,d,h,b,k),offset,wide),cells(events,on,code,params,frame,needs,d,h,b,k),r,m) == User.result(events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m) : S.Value}:
  compiled(Target.callee1893(),Target.callee1898(),Target.callee1899(),events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,small0(),get_ran(events,on,code,params,frame,r,d,h,b,k,m),small1(),const_ran(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),offset,wide,k,m),small2(),op_ran(S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),User.tag(wide) <> User.digits(offset,wide)),wide,k,m))

def filled(+size: Nat, +fuel: Nat, sized: {size == fuel : Nat}, +fields: W.Slot, +cells: W.Slot, fields_are: {fields == cells : W.Slot},
           +walk: W.Walk, +d: Nat, +r: Nat, +keys: List<&2,Nat>, +m: Nat, +limit: Nat, +to: S.Value,
           run: {P.running(fuel,walk,fields,P.Around{d,r,keys,m,limit}) == to : S.Value}) ->
  {W.procedure_run(d,size,walk,r,cells,keys,m,limit) == to : S.Value}:
  %fields_are : {W.procedure_run(d,size,walk,r,_,keys,m,limit) == to : S.Value}
  %Equal.sym(Nat,size,fuel,sized) : {W.procedure_run(d,_,walk,r,fields,keys,m,limit) == to : S.Value}
  run

# The run of the same code under the name that the target gives it.
def named(+code: W.Code, +body: W.Code, body_is: {body == code : W.Code}, +given: W.Locals, +ls: W.Locals, ls_is: {ls == given : W.Locals},
          +plan: W.Plan, +fuel: Nat, sized: {Nat.add(W.code_size(body),W.plan_size(plan)) == fuel : Nat},
          +d: Nat, +r: Nat, +at: Nat, +value: W.Slot, +rest: W.Slot, +fields: W.Slot, fields_are: {fields == W.Cell{at,value,rest} : W.Slot},
          +m: Nat, +keys: List<&2,Nat>, +room: Nat, +limit: Nat, +to: S.Value,
          input: {W.get(ls,0n) == W.Record{r,0n,W.Cell{at,value,rest}} : W.Slot},
          enough: {Nat.is_le(W.stack_need(body),limit) == True{} : Bool},
          run: {P.running(fuel,W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},body,plan,Nil{}},fields,P.Around{d,r,keys,m,limit}) == to : S.Value}) ->
  {W.run_procedure(d,code,given,m,plan,keys,room,limit) == to : S.Value}:
  %body_is : {W.run_procedure(d,_,given,m,plan,keys,room,limit) == to : S.Value}
  %ls_is : {W.run_procedure(d,body,_,m,plan,keys,room,limit) == to : S.Value}
  P.opened(body,plan,ls,d,r,at,value,rest,m,keys,room,limit,to,input,enough,
    filled(Nat.add(W.code_size(body),W.plan_size(plan)),fuel,sized,fields,W.Cell{at,value,rest},fields_are,
      W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},body,plan,Nil{}},d,r,keys,m,limit,to,run))

def begun(+f1893: W.Code, +f1898: W.Code, +f1899: W.Code, +ls: W.Locals, +fields: W.Slot, +r: Nat, +m: Nat, +to: S.Value, it: {begin(f1893,f1898,f1899,ls,fields,r,m) == to : S.Value}) ->
  {P.running(fuel(),W.Walk{W.Resting{W.EmptyStack{},ls,0n,23n},program(f1893,f1898,f1899),Target.plan(),Nil{}},fields,P.Around{0n,r,[0n,1n,2n,25n,33n,35n],m,96n}) == to : S.Value}:
  it

def is_code() -> {program(Target.callee1893(),Target.callee1898(),Target.callee1899()) == Target.code() : W.Code}:
  {==}

def is_sized() -> {Nat.add(W.code_size(program(Target.callee1893(),Target.callee1898(),Target.callee1899())),W.plan_size(Target.plan())) == fuel() : Nat}:
  {==}

def is_enough() -> {Nat.is_le(W.stack_need(program(Target.callee1893(),Target.callee1898(),Target.callee1899())),96n) == True{} : Bool}:
  {==}

def answered(+p0: List<&2,List<&2,Nat>>, +p1: Bool, +p2: List<&2,Nat>, +p3: Nat, +p4: Nat, +p5: Bool, +p6: Nat, +p7: Bool, +record: Nat, +data0: Nat, +header0: Nat, +data2: Nat, +header2: Nat, +m: Nat) -> {begin(Target.callee1893(),Target.callee1898(),Target.callee1899(),locals(record,cells(p0,p1,p2,p3,p4,p5,data0,header0,data2,header2),S.bits64(p6),p7),cells(p0,p1,p2,p3,p4,p5,data0,header0,data2,header2),record,m) == G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7),S.Modulo{m}) : S.Value}:
  Equal.trans(S.Value,begin(Target.callee1893(),Target.callee1898(),Target.callee1899(),locals(record,cells(p0,p1,p2,p3,p4,p5,data0,header0,data2,header2),S.bits64(p6),p7),cells(p0,p1,p2,p3,p4,p5,data0,header0,data2,header2),record,m),User.result(p0,p1,p2,p3,p4,p5,S.bits64(p6),p7,record,data0,header0,data2,header2,m),G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7),S.Modulo{m}),ran(p0,p1,p2,p3,p4,p5,S.bits64(p6),p7,record,data0,header0,data2,header2,m),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7),S.Modulo{m}),User.result(p0,p1,p2,p3,p4,p5,S.bits64(p6),p7,record,data0,header0,data2,header2,m),captured(p0,p1,p2,p3,p4,p5,S.bits64(p6),p7,record,data0,header0,data2,header2,m)))

def Target.execution(p0,p1,p2,p3,p4,p5,p6,p7,record,data0,header0,data2,header2,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  +p5 = p5
  +p6 = p6
  +p7 = p7
  +record = record
  +data0 = data0
  +header0 = header0
  +data2 = data2
  +header2 = header2
  +m = m
  named(Target.code(),program(Target.callee1893(),Target.callee1898(),Target.callee1899()),is_code(),Target.inputs(p0,p1,p2,p3,p4,p5,p6,p7,record,data0,header0,data2,header2),locals(record,cells(p0,p1,p2,p3,p4,p5,data0,header0,data2,header2),S.bits64(p6),p7),{==},Target.plan(),fuel(),is_sized(),0n,record,0n,
    W.Header{header0,W.Rows{data0,9n,W.Reserved{H.row()},p0}},
    W.Cell{4n,W.Flag{p1},W.Cell{5n,W.Header{header2,W.Packed{data2,S.count(p2),p2}},W.Cell{115n,W.Long{p3},W.Cell{172n,W.Long{p4},W.Cell{188n,W.Flag{p5},W.Unknown{}}}}}},
    cells(p0,p1,p2,p3,p4,p5,data0,header0,data2,header2),{==},m,[0n,1n,2n,25n,33n,35n],23n,96n,G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7),S.Modulo{m}),{==},is_enough(),
    begun(Target.callee1893(),Target.callee1898(),Target.callee1899(),locals(record,cells(p0,p1,p2,p3,p4,p5,data0,header0,data2,header2),S.bits64(p6),p7),cells(p0,p1,p2,p3,p4,p5,data0,header0,data2,header2),record,m,G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7),S.Modulo{m}),answered(p0,p1,p2,p3,p4,p5,p6,p7,record,data0,header0,data2,header2,m)))
