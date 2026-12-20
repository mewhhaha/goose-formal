import Base
import ./GuardRule.bend as G
import ./GuardPath.bend as P
import ./GuardSelect.bend as Q
import ./GuardScanCode.bend as C
import ./LinkedGuard.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# The header bounds check and the independent address check must
# both refer to the same table length, including after a size write.
def bound(+o: Cmp,+v: P.View) ->
  {Bool.pick(P.View,Cmp.is_ge(o),P.ScanFault{},Bool.pick(P.View,Cmp.is_lt(o),v,P.ScanFault{})) ==
   Bool.pick(P.View,Cmp.is_lt(o),v,P.ScanFault{}) : P.View}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def visit(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+a: Bool,+b: Bool,+row: List<&2,Nat>) ->
  {P.visit(p,i,ys,a,b,row,S.rows(ys)) == Q.signal(p,i,ys,S.cell(row,6n),a,b,G.visit(ys,row,i,a,b)) : P.View}:
  +j = S.cell(row,6n)
  +k = D.wide(row,10n)
  +t = S.row_at(ys,k)
  +active = D.active(row)
  +inside = Nat.is_lt(k,S.rows(ys))
  +x = G.choose(t,i,S.link(True{},j),a,b)
  +y = Bool.pick(G.Action,inside,x,G.Faulted{})
  +keep = P.back(p,i,j,a,b,ys)
  +d = P.decision(p,i,ys,j,a,b,t)
  +v = Q.signal(p,i,ys,j,a,b,x)
  +lhs = P.visit(p,i,ys,a,b,row,S.rows(ys))
  %Equal.sym(P.View,Q.signal(p,i,ys,j,a,b,G.visit(ys,row,i,a,b)),
    Bool.pick(P.View,active,Q.signal(p,i,ys,j,a,b,y),keep),
    Q.select(p,i,ys,j,a,b,active,y,G.Advance{a,b})) : {lhs == _ : P.View}
  %Equal.sym(P.View,Q.signal(p,i,ys,j,a,b,y),Bool.pick(P.View,inside,v,P.ScanFault{}),
    Q.select(p,i,ys,j,a,b,inside,x,G.Faulted{})) : {lhs == Bool.pick(P.View,active,_,keep) : P.View}
  %Q.decision(p,i,ys,j,a,b,t) :
    {lhs == Bool.pick(P.View,active,Bool.pick(P.View,inside,_,P.ScanFault{}),keep) : P.View}
  %bound(Nat.cmp(k,S.rows(ys)),d) : {lhs == Bool.pick(P.View,active,_,keep) : P.View}
  {==}

def test(+s: Cmp,+o: Cmp,+yes: P.View,+end: P.View) ->
  {Bool.pick(P.View,Cmp.is_lt(s),end,Bool.pick(P.View,Cmp.is_ge(o),P.ScanFault{},
    Bool.pick(P.View,Cmp.is_lt(o),yes,P.ScanFault{}))) ==
   Bool.pick(P.View,Cmp.is_ge(s),Bool.pick(P.View,Cmp.is_lt(o),yes,P.ScanFault{}),end) : P.View}:
  match s:
    case LT{}: {==}
    case EQ{}: bound(o,yes)
    case GT{}: bound(o,yes)

def expected(+p: W.Slot,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Bool,+b: Bool) -> P.View:
  +row = S.row_at(xs,j)
  +next = Q.signal(p,i,ys,S.cell(row,6n),a,b,G.visit(ys,row,i,a,b))
  Bool.pick(P.View,D.nonnegative(j),Bool.pick(P.View,Nat.is_lt(j,S.rows(xs)),next,P.ScanFault{}),
    P.exit(p,i,a,b,True{},ys))

def step(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Bool,+b: Bool,
         len: {S.rows(ys) == S.rows(R.initial(h)) : Nat}) ->
  {P.step(h,xs,ys,i,j,a,b) == expected(R.owner(h,xs),xs,ys,i,S.link(True{},j),a,b) : P.View}:
  +p = R.owner(h,xs)
  +k = S.link(True{},j)
  +row = S.row_at(xs,k)
  +end = P.exit(p,i,a,b,True{},ys)
  +next = Q.signal(p,i,ys,S.cell(row,6n),a,b,G.visit(ys,row,i,a,b))
  +v = P.visit(p,i,ys,a,b,row,S.rows(ys))
  +rhs = expected(p,xs,ys,i,k,a,b)
  %len : {Bool.pick(P.View,Cmp.is_lt(Z.compare32(j,0n)),end,P.checked(k,S.rows(xs),P.visit(p,i,ys,a,b,row,_))) == rhs : P.View}
  %Equal.sym(Cmp,Z.compare32(j,0n),Z.compare(k,0n),H.zero(j)) :
    {Bool.pick(P.View,Cmp.is_lt(_),end,P.checked(k,S.rows(xs),v)) == rhs : P.View}
  %Equal.sym(P.View,v,next,visit(p,i,ys,a,b,row)) :
    {Bool.pick(P.View,Cmp.is_lt(Z.compare(k,0n)),end,P.checked(k,S.rows(xs),_)) == rhs : P.View}
  test(Z.compare(k,0n),Nat.cmp(k,S.rows(xs)),next,end)

def top(a: Bool,b: Bool,bottom: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},W.SetAt{6n,W.Flag{b},W.SetAt{5n,W.Flag{a},bottom}}}}

def more(a: Bool,b: Bool,j: Nat,+ls: W.Locals,bottom: W.Locals) -> W.Locals:
  top(a,b,W.SetAt{4n,W.Full32{j},W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),bottom}}})

def registers(+p: W.Slot,+i: Nat,+j: Nat,+a: Bool,+b: Bool,+ls: W.Locals,
              owner: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
              cur: {W.get(ls,4n) == W.Full32{j} : W.Slot},self: {W.get(ls,5n) == W.Flag{a} : W.Slot},
              text: {W.get(ls,6n) == W.Flag{b} : W.Slot},ok: {W.get(ls,7n) == W.Flag{True{}} : W.Slot},
              alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot}) ->
  {W.resume_locals(C.ops(),ls) == P.registers(p,i,j,a,b,ls) : W.Locals}:
  +head = W.prefix(5n,ls)
  +rhs = P.registers(p,i,j,a,b,ls)
  %Equal.sym(W.Slot,W.get(ls,8n),W.Flag{False{}},alias) : {W.SetAt{8n,_,W.prefix(8n,ls)} == rhs : W.Locals}
  %Equal.sym(W.Slot,W.get(ls,7n),W.Flag{True{}},ok) :
    {W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,_,W.prefix(7n,ls)}} == rhs : W.Locals}
  %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{b},text) :
    {W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},W.SetAt{6n,_,W.prefix(6n,ls)}}} == rhs : W.Locals}
  %Equal.sym(W.Slot,W.get(ls,5n),W.Flag{a},self) :
    {W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},W.SetAt{6n,W.Flag{b},W.SetAt{5n,_,head}}}} == rhs : W.Locals}
  %Equal.sym(W.Slot,W.get(ls,4n),W.Full32{j},cur) : {top(a,b,W.SetAt{4n,_,W.prefix(4n,ls)}) == rhs : W.Locals}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {more(a,b,j,ls,W.SetAt{1n,_,W.prefix(1n,ls)}) == rhs : W.Locals}
  %owner : {more(a,b,j,ls,W.SetAt{1n,W.Long{i},W.SetAt{0n,W.get(ls,0n),ls}}) == P.registers(_,i,j,a,b,ls) : W.Locals}
  {==}
