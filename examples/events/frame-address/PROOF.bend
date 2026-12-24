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

def e0(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  G.Bind{29n,S.bit(wide),G.Bind{1n,S.word(offset),G.Bind{0n,S.put(0n,S.table(events),S.put(1n,S.bit(on),S.put(2n,S.buffer(code),S.put(25n,S.word(params),S.put(33n,S.word(frame),S.put(35n,S.bit(needs),S.blank())))))),G.EmptyEnv{}}}}

def s0_1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{0n,G.eval(G.Update{0n, 35n, G.Boolean{True{}}},e,p),e}

def s0_2(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s0_1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{2n,G.eval(G.Name{0n},e,p),e}

def s0_3(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s0_2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{3n,G.eval(G.Member{0n, 33n},e,p),e}

def ask0(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  G.eval(C.body1(),s0_3(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p)

def e1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  G.Bind{901n,N.appended(rows,code,y <> ys),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)}

def t1tree() -> G.Expr:
  G.Block{G.Let{0n, G.Share{G.Update{0n, 35n, G.Boolean{True{}}}}, G.Let{24n, G.Share{G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Member{0n, 33n}, G.Name{901n}}}}}, G.Let{0n, G.Update{0n, 0n, G.First{G.Name{24n}}}, G.Let{0n, G.Update{0n, 2n, G.Settle{G.Second{G.Name{24n}}}}, G.Let{0n, G.Update{0n, 2n, G.Settle{G.Call{7n, G.Let{25n, G.Member{0n, 2n}, G.Let{26n, G.Name{1n}, C.body7()}}}}}, G.Name{0n}}}}}}}

def s1_1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = e1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{0n,G.eval(G.Update{0n, 35n, G.Boolean{True{}}},e,p),e}

def s1_2(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s1_1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{24n,G.eval(G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Member{0n, 33n}, G.Name{901n}}}},e,p),e}

def s1_3(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s1_2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{0n,G.eval(G.Update{0n, 0n, G.First{G.Name{24n}}},e,p),e}

def s1_4(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s1_3(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{0n,G.eval(G.Update{0n, 2n, G.Settle{G.Second{G.Name{24n}}}},e,p),e}

def s1_5(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s1_4(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{25n,G.eval(G.Member{0n, 2n},e,p),e}

def s1_6(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s1_5(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{26n,G.eval(G.Name{1n},e,p),e}

def s1_7(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s1_6(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{27n,G.eval(G.Name{25n},e,p),e}

def s1_8(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s1_7(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{28n,G.eval(G.Name{26n},e,p),e}

def ask1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  G.eval(C.body8(),s1_8(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p)

def e2(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  G.Bind{902n,S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},e1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)}

def t2body7() -> G.Expr:
  G.Block{G.Return{G.If{G.Binary{S.Ne{}, G.Name{26n}, G.Integer{0n}}, G.Block{G.Let{25n, G.Call{8n, G.Let{27n, G.Name{25n}, G.Let{28n, G.Name{26n}, G.Name{902n}}}}, G.Let{25n, G.Call{13n, G.Let{44n, G.Name{25n}, G.Let{45n, G.Integer{106n}, C.body13()}}}, G.Name{25n}}}}, G.Name{25n}}}}

def t2tree() -> G.Expr:
  G.Block{G.Let{0n, G.Share{G.Update{0n, 35n, G.Boolean{True{}}}}, G.Let{24n, G.Share{G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Member{0n, 33n}, G.Name{901n}}}}}, G.Let{0n, G.Update{0n, 0n, G.First{G.Name{24n}}}, G.Let{0n, G.Update{0n, 2n, G.Settle{G.Second{G.Name{24n}}}}, G.Let{0n, G.Update{0n, 2n, G.Settle{G.Call{7n, G.Let{25n, G.Member{0n, 2n}, G.Let{26n, G.Name{1n}, t2body7()}}}}}, G.Name{0n}}}}}}}

def s2_1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = e2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{0n,G.eval(G.Update{0n, 35n, G.Boolean{True{}}},e,p),e}

def s2_2(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s2_1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{24n,G.eval(G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Member{0n, 33n}, G.Name{901n}}}},e,p),e}

def s2_3(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s2_2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{0n,G.eval(G.Update{0n, 0n, G.First{G.Name{24n}}},e,p),e}

def s2_4(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s2_3(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{0n,G.eval(G.Update{0n, 2n, G.Settle{G.Second{G.Name{24n}}}},e,p),e}

def s2_5(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s2_4(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{25n,G.eval(G.Member{0n, 2n},e,p),e}

def s2_6(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s2_5(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{26n,G.eval(G.Name{1n},e,p),e}

def s2_7(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s2_6(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{25n,G.eval(G.Call{8n, G.Let{27n, G.Name{25n}, G.Let{28n, G.Name{26n}, G.Name{902n}}}},e,p),e}

def s2_8(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s2_7(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{44n,G.eval(G.Name{25n},e,p),e}

def s2_9(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  +e = s2_8(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)
  G.Bind{45n,G.eval(G.Integer{106n},e,p),e}

def ask2(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  G.eval(C.body13(),s2_9(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p)

def e3(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> G.Env:
  G.Bind{903n,S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,w)}},e2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)}

def t3body7() -> G.Expr:
  G.Block{G.Return{G.If{G.Binary{S.Ne{}, G.Name{26n}, G.Integer{0n}}, G.Block{G.Let{25n, G.Call{8n, G.Let{27n, G.Name{25n}, G.Let{28n, G.Name{26n}, G.Name{902n}}}}, G.Let{25n, G.Call{13n, G.Let{44n, G.Name{25n}, G.Let{45n, G.Integer{106n}, G.Name{903n}}}}, G.Name{25n}}}}, G.Name{25n}}}}

def t3tree() -> G.Expr:
  G.Block{G.Let{0n, G.Share{G.Update{0n, 35n, G.Boolean{True{}}}}, G.Let{24n, G.Share{G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Member{0n, 33n}, G.Name{901n}}}}}, G.Let{0n, G.Update{0n, 0n, G.First{G.Name{24n}}}, G.Let{0n, G.Update{0n, 2n, G.Settle{G.Second{G.Name{24n}}}}, G.Let{0n, G.Update{0n, 2n, G.Settle{G.Call{7n, G.Let{25n, G.Member{0n, 2n}, G.Let{26n, G.Name{1n}, t3body7()}}}}}, G.Name{0n}}}}}}}


def fork(test: Cmp, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {S.chain(S.update(S.settle(S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(test))}}, S.Good{S.Buffer{S.concat(code, y <> ys), z <> S.append(zs, w)}}, S.Good{S.Buffer{S.concat(code, y <> ys), Nil{}}})), S.Good{S.Field{0n, S.Table{rows}, S.Field{1n, S.Bit{on}, S.Field{2n, S.Buffer{S.concat(code, y <> ys), Nil{}}, S.Field{25n, S.Word{params}, S.Field{33n, S.Word{frame}, S.Field{35n, S.Bit{True{}}, S.EmptyRecord{}}}}}}}}, 2n), +v => v) == S.choose(S.bit(Cmp.is_eq(test)),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  match test:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def last(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {G.eval(t3tree(),e3(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  fork(Nat.cmp(offset,0n),p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)

def src0(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) ->
  {G.eval(C.tree(),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p) == G.eval(t1tree(),G.Bind{901n,ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) : S.Value}:
  {==}

def src1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) ->
  {G.eval(t1tree(),e1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p) == G.eval(t2tree(),G.Bind{902n,ask1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) : S.Value}:
  {==}

def src2(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) ->
  {G.eval(t2tree(),e2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p) == G.eval(t3tree(),G.Bind{903n,ask2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) : S.Value}:
  {==}

# The captured body, for calls given by their results.
def source(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat,
           get: {ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == N.appended(rows,code,y <> ys) : S.Value}, constant: {ask1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}} : S.Value},
           op: {ask2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,w)}} : S.Value}) ->
  {G.eval(C.tree(),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  +to : S.Value = S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}})
  %Equal.sym(S.Value,G.eval(C.tree(),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p),G.eval(t1tree(),G.Bind{901n,ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p),src0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)) : {_ == to : S.Value}
  %Equal.sym(S.Value,ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),N.appended(rows,code,y <> ys),get) : {G.eval(t1tree(),G.Bind{901n,_,e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) == to : S.Value}
  %Equal.sym(S.Value,G.eval(t1tree(),e1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p),G.eval(t2tree(),G.Bind{902n,ask1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p),src1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)) : {_ == to : S.Value}
  %Equal.sym(S.Value,ask1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}},constant) : {G.eval(t2tree(),G.Bind{902n,_,e1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) == to : S.Value}
  %Equal.sym(S.Value,G.eval(t2tree(),e2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p),G.eval(t3tree(),G.Bind{903n,ask2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p),src2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)) : {_ == to : S.Value}
  %Equal.sym(S.Value,ask2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,w)}},op) : {G.eval(t3tree(),G.Bind{903n,_,e2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) == to : S.Value}
  last(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)

def meant0(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {ask0(S.Modulo{m},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == N.accessed(events,on,params,code,32n,frame) : S.Value}:
  N.registered(events,on,code,params,frame,32n)

def exact1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {G.eval(C.body8(),s1_8(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),S.Exact{}) == S.Good{S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)}} : S.Value}:
  A.emitted(S.concat(code,y <> ys),offset,wide)

def meant1(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {ask1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)}} : S.Value}:
  N.under(C.body8(),s1_8(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p,S.Buffer{S.concat(code,y <> ys),A.bytes(offset,wide)},exact1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w))

def meant2(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {ask2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,A.opcode(wide))}} : S.Value}:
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

def tested0(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> S.Value:
  G.eval(G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Widen32{G.Narrow{32n, G.Length{G.Member{2n, 2n}}}}, G.Length{G.Member{2n, 2n}}}, G.Binary{S.Eq{}, G.Widen32{G.Narrow{32n, G.Name{3n}}}, G.Name{3n}}},K.enforce(C.body1(),Requires.rules()),G.Abort{}},s0_3(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p)

def split0(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) -> {G.eval(K.enforce(C.tree(),Requires.rules()),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p) == G.eval(t1tree(),G.Bind{901n,tested0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) : S.Value}:
  {==}

# Two values of the first call with the same result are interchangeable.
def same0(+p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat, tested: {tested0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == N.appended(rows,code,y <> ys) : S.Value}, +done: {G.eval(t1tree(),G.Bind{901n,ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}, get: {ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == N.appended(rows,code,y <> ys) : S.Value}) ->
  {G.eval(t1tree(),G.Bind{901n,tested0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  %Equal.sym(S.Value,tested0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),N.appended(rows,code,y <> ys),tested) : {G.eval(t1tree(),G.Bind{901n,_,e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}
  %get : {G.eval(t1tree(),G.Bind{901n,_,e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}
  done

# With the checks before each call, or without them.
def whole(t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat,
           +get: {ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == N.appended(rows,code,y <> ys) : S.Value}, tested: {tested0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == N.appended(rows,code,y <> ys) : S.Value}, constant: {ask1(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> zs}} : S.Value},
           op: {ask2(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w) == S.Good{S.Buffer{S.concat(code,y <> ys),z <> S.append(zs,w)}} : S.Value}) ->
  {G.eval(Bool.pick(G.Expr,t,K.enforce(C.tree(),Requires.rules()),C.tree()),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p) == S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}) : S.Value}:
  match t:
    case False{}: source(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w,get,constant,op)
    case True{}:
      Equal.trans(S.Value,G.eval(K.enforce(C.tree(),Requires.rules()),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p),G.eval(t1tree(),G.Bind{901n,tested0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p),S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}),split0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),
        same0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w,tested,Equal.trans(S.Value,G.eval(t1tree(),G.Bind{901n,ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p),G.eval(C.tree(),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p),S.choose(S.bit(Cmp.is_eq(Nat.cmp(offset,0n))),S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(code,y <> ys),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}},S.Good{S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,y <> ys),z <> S.append(zs,w)),Nil{}},S.Field{25n,S.Word{params},S.Field{33n,S.Word{frame},S.Field{35n,S.Bit{True{}},S.EmptyRecord{}}}}}}}}),
          Equal.sym(S.Value,G.eval(C.tree(),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),p),G.eval(t1tree(),G.Bind{901n,ask0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w),e0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)},p),src0(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w)),source(p,events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,rows,y,ys,z,zs,w,get,constant,op)),get))

def exact0(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +ok: {E.both(E.fits(S.count(code)),E.fits(frame)) == S.bit(True{}) : S.Value}) -> {ask0(S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == N.accessed(events,on,params,code,32n,frame) : S.Value}:
  I.read(events,on,code,params,frame,32n,ok,{==})

def guarded0(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat, +ok: {E.both(E.fits(S.count(code)),E.fits(frame)) == S.bit(True{}) : S.Value}) -> {tested0(S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == N.accessed(events,on,params,code,32n,frame) : S.Value}:
  +a = E.fits(S.count(code))
  +c = E.fits(frame)
  Equal.trans(S.Value,tested0(S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)),I.source(events,I.access(params,frame),on,code,32n,frame),N.accessed(events,on,params,code,32n,frame),
    N.guarded(a,c,I.access(params,frame),on,events,I.row(events,code,32n,frame),S.bind(Parts.cast(32n),+v => IM.op(code,v,frame)),Token.yes(E.both(a,c),ok)),
    I.read(events,on,code,params,frame,32n,ok,{==}))

def written1(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) -> {ask1(S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),tag(wide) <> digits(offset,wide)}} : S.Value}:
  %spelled(offset,wide) : {ask1(S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide)) == S.Good{S.Buffer{S.concat(code,B.low(8n,32n) <> Parts.unsigned(frame)),_}} : S.Value}
  meant1(S.Exact{},events,on,code,params,frame,needs,offset,wide,r,d,h,b,k,m,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(offset,wide),A.opcode(wide))

def checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +frame: Nat, +needs: Bool, +offset: Nat, +wide: Bool, +ok: {E.both(E.fits(S.count(code)),E.fits(frame)) == S.bit(True{}) : S.Value}) ->
  {G.eval(Bool.pick(G.Expr,t,K.enforce(C.tree(),Requires.rules()),C.tree()),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}) == result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n) : S.Value}:
  +x = S.bits64(offset)
  whole(t,S.Exact{},events,on,code,params,frame,needs,x,wide,0n,0n,0n,0n,0n,0n,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(x,wide),A.opcode(wide),exact0(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n,ok),guarded0(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n,ok),written1(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n),meant2(S.Exact{},events,on,code,params,frame,needs,x,wide,0n,0n,0n,0n,0n,0n,N.logged(events,on,params,code,32n,frame),B.low(8n,32n),Parts.unsigned(frame),tag(wide),digits(x,wide),A.opcode(wide)))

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
    Equal.trans(S.Value,G.eval(C.tree(),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}),result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n),S.Good{answer(events,on,code,params,frame,needs,offset,wide)},checked(False{},events,on,code,params,frame,needs,offset,wide,allowed),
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
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}),result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n),G.eval(C.tree(),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}),
    checked(True{},events,on,code,params,frame,needs,offset,wide,allowed),Equal.sym(S.Value,G.eval(C.tree(),C.inputs(events,on,code,params,frame,needs,offset,wide),S.Exact{}),result(events,on,code,params,frame,needs,S.bits64(offset),wide,0n,0n,0n,0n,0n,0n),checked(False{},events,on,code,params,frame,needs,offset,wide,allowed)))
