import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./Unwrap.bend as U
import ./ArrayPath.bend as A
import ./ArrayPathValue.bend as Q

def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.put(11n,S.table(zs),S.blank())))

def derefs(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +original: Nat, +i: Nat) ->
  {M.walk1(n,program(xs,ys,zs),S.word(original),S.word(i)) == K.unwrap(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      U.visit(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),D.value(xs,i,2n),D.value(xs,i,0n),D.value(xs,i,7n),i,
        +v => M.walk1(k,program(xs,ys,zs),S.word(original),v),K.unwrap(k,xs,j),derefs(k,xs,ys,zs,original,j))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.run(xs,ys,zs,fs,a,b,c,i) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +n = S.visits(S.table(xs))
  %Equal.sym(S.Value,M.walk1(n,program(xs,ys,zs),S.word(i),S.word(i)),K.unwrap(n,xs,i),derefs(n,xs,ys,zs,i,i)) :
    {S.bind(_,+v => Q.tail(~M.callee0,program(xs,ys,zs),xs,ys,zs,fs,a,b,c,v)) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}
  Q.joined(~M.callee0,program(xs,ys,zs),xs,ys,zs,fs,a,b,c,i,+t => derefs(n,xs,ys,zs,t,t))
