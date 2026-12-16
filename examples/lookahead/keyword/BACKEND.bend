import Base
import ./KeywordMachine.bend as KM
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Backedge.bend as Edge
import ./Iteration.bend as I
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Token.bend as T
import ./TokenCompare.bend as K
import ./Capture.bend as C
import ./PROOF.bend as User
import ./Goose.bend as G
import ./TokenWindow.bend as X
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

def continuation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat,
                 +token: Nat, +header: Nat, +ahead: Nat, +q: Nat, +m: Nat) ->
  {KM.post(KM.flag(True{}),W.SetAt{3n,W.Saved{},Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q)},m) ==
   L.follows(L.look(S.Modulo{m},id,end,kinds)) : S.Value}:
  +i = S.sum(64n,id,1n)
  L.ahead_case(Z.compare(i,end),Nat.cmp(i,S.rows(kinds)),S.cell(S.row_at(kinds,i),7n))

def Target.execution(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,m):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +record = record
  +cursor = cursor
  +p = p
  +h = h
  +token = token
  +header = header
  +ahead = ahead
  +q = q
  +m = m
  +ys = L.keyword()
  +args = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q)
  +ls : W.Locals = W.SetAt{3n,W.Saved{},args}
  +base : W.Locals = W.shared(args)
  +f = KM.run(KM.frame(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base),m)
  +proof = KM.word(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base,m)
  +value = L.check(kind,half,X.same(data,rows,id,ys))
  +next = L.look(S.Modulo{m},id,end,kinds)
  +actual = G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Modulo{m})
  %Equal.sym(S.Value,actual,User.expr(S.Modulo{m},data,rows,id,end,kinds,kind,half),User.exact(S.Modulo{m},data,rows,id,end,kinds,kind,half)) :
    {W.run(Target.code(),args,m) == _ : S.Value}
  %proof : {W.run(Target.code(),args,m) == L.test(_,next) : S.Value}
  KM.compose(f,ls,m,next,continuation(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,m),{==},
    %Equal.sym(S.Value,KM.classify(f),value,proof) : KM.Known(_)
    KM.known(kind,half,T.valid(data,rows,id),V.same(X.selected(data,rows,id),V.whole(ys))))
