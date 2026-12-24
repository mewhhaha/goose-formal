import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Emission.bend as N
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./Goose.bend as G
import ./Immediate.bend as IM
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Parts.bend as Parts
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SignedAddress.bend as A
import ./SignedConst.bend as SC
import ./Token.bend as Token

def shape(+b1: G.Expr, +b2: G.Expr, +b3: G.Expr) -> G.Expr:
  G.Block{G.Let{0n, G.Share{G.Update{0n, 35n, G.Boolean{True{}}}}, G.Let{24n, G.Share{G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Member{0n, 33n}, b1}}}}, G.Let{0n, G.Update{0n, 0n, G.First{G.Name{24n}}}, G.Let{0n, G.Update{0n, 2n, G.Settle{G.Second{G.Name{24n}}}}, G.Let{0n, G.Update{0n, 2n, G.Settle{G.Call{7n, G.Let{25n, G.Member{0n, 2n}, G.Let{26n, G.Name{1n}, G.Block{G.Return{G.If{G.Binary{S.Ne{}, G.Name{26n}, G.Integer{0n}}, G.Block{G.Let{25n, G.Call{8n, G.Let{27n, G.Name{25n}, G.Let{28n, G.Name{26n}, b2}}}, G.Let{25n, G.Call{13n, G.Let{44n, G.Name{25n}, G.Let{45n, G.Integer{106n}, b3}}}, G.Name{25n}}}}, G.Name{25n}}}}}}}}}, G.Name{0n}}}}}}}

def e0(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  G.Bind{29n,S.bit(wide),G.Bind{1n,S.word(offset),G.Bind{0n,S.put(0n,S.table(events),S.put(1n,S.bit(on),S.put(2n,S.buffer(code),S.put(25n,S.word(params),S.put(33n,S.word(frame),S.put(35n,S.bit(needs),S.blank())))))),G.EmptyEnv{}}}}

def after0(+b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  G.execute(shape(b1,b2,b3),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p)

def ask0(+called: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  G.execute(called,G.Bind{3n, S.Good{S.Word{frame}}, G.Bind{2n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}},p)

def after1(+v: S.Value, +b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  S.chain(v, +v24 => S.chain(S.update(S.first(v24), S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, 0n), +v25 => S.chain(S.update(S.settle(S.second(v24)), v25, 2n), +v26 => S.chain(S.update(S.settle(S.seq(S.member(v26, 2n), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(offset, 0n)))}}, S.chain(S.seq(S.member(v26, 2n), G.execute(b2, G.Bind{28n, S.Good{S.Word{offset}}, G.Bind{27n, S.member(v26, 2n), G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.member(v26, 2n), G.Bind{0n, v26, G.Bind{0n, v25, G.Bind{24n, v24, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}}, p)), +v27 => S.chain(S.seq(v27, G.execute(b3, G.Bind{45n, S.Good{S.Word{106n}}, G.Bind{44n, v27, G.Bind{25n, v27, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.member(v26, 2n), G.Bind{0n, v26, G.Bind{0n, v25, G.Bind{24n, v24, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}}}, p)), +v28 => v28)), S.member(v26, 2n)))), v26, 2n), +v27 => v27))))

def ask1(+called: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  G.execute(called,G.Bind{28n, S.Good{S.Word{offset}}, G.Bind{27n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{24n, S.Good{S.Pair{S.Table{rows}, S.Buffer{code, y <> ys}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}},p)

def after2(+v: S.Value, +b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  S.chain(S.update(S.settle(S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(offset, 0n)))}}, S.chain(v, +v24 => S.chain(S.seq(v24, G.execute(b3, G.Bind{45n, S.Good{S.Word{106n}}, G.Bind{44n, v24, G.Bind{25n, v24, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{24n, S.Good{S.Pair{S.Table{rows}, S.Buffer{code, y <> ys}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}}}, p)), +v25 => v25)), S.Good{S.Buffer{S.concat(code, y <> ys), []}})), S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, 2n), +v24 => v24)

def ask2(+called: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  G.execute(called,G.Bind{45n, S.Good{S.Word{106n}}, G.Bind{44n, S.Good{S.Buffer{S.concat(code, y <> ys), z <> zs}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), z <> zs}}, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{24n, S.Good{S.Pair{S.Table{rows}, S.Buffer{code, y <> ys}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}}},p)

def after3(+v: S.Value, +b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  S.chain(S.update(S.settle(S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(offset, 0n)))}}, S.chain(v, +v24 => v24), S.Good{S.Buffer{S.concat(code, y <> ys), []}})), S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, 2n), +v24 => v24)

def step0(+b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {after0(b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == after1(ask0(b1,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) : S.Value}:
  {==}

def step1(+b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {after1(N.appended(rows,code,y <> ys),b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == after2(ask1(b2,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) : S.Value}:
  {==}

def step2(+b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {after2(S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == after3(ask2(b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) : S.Value}:
  {==}


def fork(test: Cmp, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {S.chain(S.update(S.settle(S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(test))}}, S.Good{S.Buffer{S.concat(code, y <> ys), z <> S.append(zs, w)}}, S.Good{S.Buffer{S.concat(code, y <> ys), Nil{}}})), S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), Nil{}}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, 2n), +v => v) == S.choose(S.bit(Cmp.is_eq(test)),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  match test:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def last(+b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {after3(S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,w)}},b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  fork(Nat.cmp(offset,0n),p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)


# The captured body, for calls given by their results.
def source(+b1: G.Expr, +b2: G.Expr, +b3: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat,
           done0: {ask0(b1,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == N.appended(rows,code,y <> ys) : S.Value}, done1: {ask1(b2,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}} : S.Value}, done2: {ask2(b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,w)}} : S.Value}) ->
  {G.execute(shape(b1,b2,b3),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  +to : S.Value = S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}})
  %Equal.sym(S.Value,after0(b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),after1(ask0(b1,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),step0(b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)) : {_ == to : S.Value}
  %Equal.sym(S.Value,ask0(b1,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),N.appended(rows,code,y <> ys),done0) : {after1(_,b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == to : S.Value}
  %Equal.sym(S.Value,after1(N.appended(rows,code,y <> ys),b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),after2(ask1(b2,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),step1(b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)) : {_ == to : S.Value}
  %Equal.sym(S.Value,ask1(b2,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},done1) : {after2(_,b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == to : S.Value}
  %Equal.sym(S.Value,after2(S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),after3(ask2(b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),step2(b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)) : {_ == to : S.Value}
  %Equal.sym(S.Value,ask2(b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,w)}},done2) : {after3(_,b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == to : S.Value}
  last(b1,b2,b3,p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)


# The first call has a loop with a fixed number of rounds.
def unrolled() -> G.Expr:
  G.expand(C.body1(),G.EmptyEnv{})

def ready(+env: G.Env) -> {G.prepare(C.tree(),env) == shape(unrolled(),C.body8(),C.body13()) : G.Expr}:
  {==}

def ready1(+env: G.Env) -> {G.prepare(C.body8(),env) == C.body8() : G.Expr}:
  {==}

def meant0(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {ask0(unrolled(),S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == N.accessed(events,on,params,code,32n,frame) : S.Value}:
  N.registered(events,on,code,params,frame,32n)

def exact1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {G.eval(C.body8(),G.Bind{28n, S.Good{S.Word{offset}}, G.Bind{27n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{24n, S.Good{S.Pair{S.Table{rows}, S.Buffer{code, y <> ys}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}},S.Exact{}) == S.Good{S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)}} : S.Value}:
  A.emitted(S.concat(code,y <> ys),offset,wide)

def meant1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {ask1(C.body8(),p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)}} : S.Value}:
  %ready1(G.Bind{28n, S.Good{S.Word{offset}}, G.Bind{27n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{24n, S.Good{S.Pair{S.Table{rows}, S.Buffer{code, y <> ys}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}}) : {G.execute(_,G.Bind{28n, S.Good{S.Word{offset}}, G.Bind{27n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{24n, S.Good{S.Pair{S.Table{rows}, S.Buffer{code, y <> ys}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}},p) == S.Good{S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)}} : S.Value}
  N.under(C.body8(),G.Bind{28n, S.Good{S.Word{offset}}, G.Bind{27n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{24n, S.Good{S.Pair{S.Table{rows}, S.Buffer{code, y <> ys}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}},p,S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)},exact1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w))

def meant2(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {ask2(C.body13(),p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,A.opcode(wide))}} : S.Value}:
  match p wide:
    case S.Exact{} True{}: {==}
    case S.Exact{} False{}: {==}
    case S.Modulo{x} True{}: {==}
    case S.Modulo{x} False{}: {==}

def tag(wide: Bool) -> Nat:
  Bool.pick(Nat,wide,66n,65n)

def digits(+x: Nat, wide: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,wide,SC.bytes(x),SC.bytes(SC.wide(x)))

def spelled(+x: Nat, wide: Bool) -> {A.bytes(x,wide) == tag(wide) <> digits(x,wide) : List<&2,Nat>}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def result(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{N.logged(events,on,params,code,32n,frame)},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{N.logged(events,on,params,code,32n,frame)},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),tag(wide) <> S.append(digits(offset,wide),A.opcode(wide))),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}})

# The second call checks the space of the callee it writes digits with.
def checked_second() -> G.Expr:
  G.expand(K.enforce(C.body8(),Requires.rules()),G.EmptyEnv{})

def exact_checked(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {G.execute(checked_second(),G.Bind{28n, S.Good{S.Word{offset}}, G.Bind{27n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{26n, S.Good{S.Word{offset}}, G.Bind{25n, S.Good{S.Buffer{S.concat(code, y <> ys), []}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{24n, S.Good{S.Pair{S.Table{rows}, S.Buffer{code, y <> ys}}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, G.Bind{29n, S.Good{S.Bit{wide}}, G.Bind{1n, S.Good{S.Word{offset}}, G.Bind{0n, S.Good{S.Field{0n, S.Table{events}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{code, []}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{needs}, S.EmptyRecord{}}}}}}}}, G.EmptyEnv{}}}}}}}}}}}},S.Exact{}) == S.Good{S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)}} : S.Value}:
  A.emitted(S.concat(code,y <> ys),offset,wide)


def meant_checked(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {ask1(checked_second(),S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)}} : S.Value}:
  exact_checked(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)

# The body of the first call with the check of its conditions.
def checked_body() -> G.Expr:
  G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Widen32{G.Narrow{32n, G.Length{G.Member{2n, 2n}}}}, G.Length{G.Member{2n, 2n}}}, G.Binary{S.Eq{}, G.Widen32{G.Narrow{32n, G.Name{3n}}}, G.Name{3n}}},G.expand(K.enforce(C.body1(),Requires.rules()),G.EmptyEnv{}),G.Abort{}}

def ready_checked(+env: G.Env) -> {G.prepare(K.enforce(C.tree(),Requires.rules()),env) == shape(checked_body(),checked_second(),C.body13()) : G.Expr}:
  {==}

def exact0(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +ok: {E.both(E.fits(S.count(code)),E.fits(frame)) == S.bit(True{}) : S.Value}) -> {ask0(unrolled(),S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == N.accessed(events,on,params,code,32n,frame) : S.Value}:
  I.read(events,on,code,params,frame,32n,ok,{==})

def guarded0(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +ok: {E.both(E.fits(S.count(code)),E.fits(frame)) == S.bit(True{}) : S.Value}) -> {ask0(checked_body(),S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == N.accessed(events,on,params,code,32n,frame) : S.Value}:
  +a = E.fits(S.count(code))
  +c = E.fits(frame)
  Equal.trans(S.Value,ask0(checked_body(),S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)),I.source(events,I.access(params,frame),on,code,32n,frame),N.accessed(events,on,params,code,32n,frame),
    N.guarded(a,c,I.access(params,frame),on,events,I.row(events,code,32n,frame),S.bind(Parts.cast(32n),+v => IM.op(code,v,frame)),Token.yes(E.both(a,c),ok)),
    I.read(events,on,code,params,frame,32n,ok,{==}))

def written1(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> {ask1(C.body8(),S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),tag(wide) <> digits(offset,wide)}} : S.Value}:
  %spelled(offset,wide) : {ask1(C.body8(),S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),_}} : S.Value}
  meant1(S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide))

# The body with one first call or the other, on the inputs of the function.
def written_checked(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> {ask1(checked_second(),S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),tag(wide) <> digits(offset,wide)}} : S.Value}:
  %spelled(offset,wide) : {ask1(checked_second(),S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),_}} : S.Value}
  meant_checked(S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide))

def exactly(+first: G.Expr, +second: G.Expr, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, it: {ask0(first,S.Exact{},events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(S.bits64(offset),wide),A.opcode(wide)) == N.accessed(events,on,params,code,32n,frame) : S.Value},
            its: {ask1(second,S.Exact{},events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(S.bits64(offset),wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),tag(wide) <> digits(S.bits64(offset),wide)}} : S.Value}) ->
  {G.execute(shape(first,second,C.body13()),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}) == result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n) : S.Value}:
  +x = S.bits64(offset)
  source(first,second,C.body13(),S.Exact{},events,on,code,params,frame,needs,x,wide,0n,0n,0n,0n,0n,0n,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(x,wide),A.opcode(wide),it,its,meant2(S.Exact{},events,on,code,params,frame,needs,x,wide,0n,0n,0n,0n,0n,0n,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(x,wide),A.opcode(wide)))

def unchecked(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +ok: {E.both(E.fits(S.count(code)),E.fits(frame)) == S.bit(True{}) : S.Value}) -> {G.eval(C.tree(),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}) == result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n) : S.Value}:
  +env = C.inputs(events,on,code,params,frame,needs,offset,wide)
  %Equal.sym(G.Expr,G.prepare(C.tree(),env),shape(unrolled(),C.body8(),C.body13()),ready(env)) : {G.execute(_,env,S.Exact{}) == result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n) : S.Value}
  exactly(unrolled(),C.body8(),events,on,code,params,frame,needs,offset,wide,exact0(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n,ok),written1(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n))

def answer(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool) -> S.Atom:
  Bool.pick(S.Atom,Cmp.is_eq(Nat.cmp(S.bits64(offset),0n)),S.Field{0n,S.Table{N.logged(events,on,params,code,32n,frame)},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}},S.Field{0n,S.Table{N.logged(events,on,params,code,32n,frame)},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),tag(wide) <> S.append(digits(S.bits64(offset),wide),A.opcode(wide))),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}})

def picked(b: Bool, +x: S.Atom, +y: S.Atom) -> {S.choose(S.bit(b),S.Good{x},S.Good{y}) == S.Good{Bool.pick(S.Atom,b,x,y)} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def modelled(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool) -> {Model.run(events,on,code,params,frame,needs,offset,wide) == G.eval(C.tree(),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def L.defined(events,on,code,params,frame,needs,offset,wide,allowed):
  +events = events
  +on = on
  +code = code
  +params = params
  +frame = frame
  +needs = needs
  +offset = offset
  +wide = wide
  (answer(events,on,code,params,frame,needs,offset,wide),Equal.trans(S.Value,Model.run(events,on,code,params,frame,needs,offset,wide),G.eval(C.tree(),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}),S.Good{answer(events,on,code,params,frame,needs,offset,wide)},modelled(events,on,code,params,frame,needs,offset,wide),
    Equal.trans(S.Value,G.eval(C.tree(),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}),result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n),S.Good{answer(events,on,code,params,frame,needs,offset,wide)},unchecked(events,on,code,params,frame,needs,offset,wide,allowed),
      picked(Cmp.is_eq(Nat.cmp(S.bits64(offset),0n)),S.Field{0n,S.Table{N.logged(events,on,params,code,32n,frame)},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}},S.Field{0n,S.Table{N.logged(events,on,params,code,32n,frame)},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),tag(wide) <> S.append(digits(S.bits64(offset),wide),A.opcode(wide))),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}))))

def Safety.total(events,on,code,params,frame,needs,offset,wide,allowed):
  L.defined(events,on,code,params,frame,needs,offset,wide,allowed)

def Safety.satisfiable():
  (Nil{},(True{},([11n],(1n,(2n,(False{},(64n,(False{},{==}))))))))

def Safety.calls(events,on,code,params,frame,needs,offset,wide,allowed):
  +events = events
  +on = on
  +code = code
  +params = params
  +frame = frame
  +needs = needs
  +offset = offset
  +wide = wide
  +allowed = allowed
  +env = C.inputs(events,on,code,params,frame,needs,offset,wide)
  %Equal.sym(G.Expr,G.prepare(K.enforce(C.tree(),Requires.rules()),env),shape(checked_body(),checked_second(),C.body13()),ready_checked(env)) :
    {G.execute(_,env,S.Exact{}) == G.eval(C.tree(),env,S.Exact{}) : S.Value}
  Equal.trans(S.Value,G.execute(shape(checked_body(),checked_second(),C.body13()),env,S.Exact{}),result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n),G.eval(C.tree(),env,S.Exact{}),
    exactly(checked_body(),checked_second(),events,on,code,params,frame,needs,offset,wide,guarded0(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n,allowed),written_checked(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n)),Equal.sym(S.Value,G.eval(C.tree(),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}),result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n),unchecked(events,on,code,params,frame,needs,offset,wide,allowed)))
