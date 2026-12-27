import Base
import ./FlatScanFlow.bend as F
import ./FlatScanPath.bend as P
import ./FlatScanRule.bend as G
import ./LinkedGuard.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as T
import ./Wasm.bend as W

def signal(p: W.Slot,i: Nat,a: G.Action) -> F.View:
  match a:
    case G.Fault{}: F.FlatFault{}
    case G.More{j,b,ys}: F.back(p,i,j,b,ys)
    case G.Finished{j,b,ok,ys}: F.exit(p,i,j,b,ok,ys)

def pick(r: G.Route,end: F.View,keep: F.View,stop: F.View,active: F.View) -> F.View:
  match r:
    case G.Invalid{}: F.FlatFault{}
    case G.EndScan{}: end
    case G.Skip{}: keep
    case G.Stop{}: stop
    case G.Reference{}: active

def scalar(+a: Bool,+b: Bool,+end: F.View,+keep: F.View,+stop: F.View,+active: F.View) ->
  {Bool.pick(F.View,a,keep,Bool.pick(F.View,b,keep,stop)) ==
   pick(Bool.pick(G.Route,Bool.or(a,b),G.Skip{},G.Stop{}),end,keep,stop,active) : F.View}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# The bytecode jumps away on the first failed conjunct. Length and
# pool are signed, so zero is a valid value for both fields.
def reference(+k: Cmp,+l: Cmp,+pool: Cmp,+other: G.Route,+end: F.View,+keep: F.View,+stop: F.View,+active: F.View) ->
  {Bool.pick(F.View,Bool.not(Cmp.is_eq(k)),pick(other,end,keep,stop,active),
    Bool.pick(F.View,Cmp.is_lt(l),pick(other,end,keep,stop,active),
    Bool.pick(F.View,Cmp.is_lt(pool),pick(other,end,keep,stop,active),active))) ==
   pick(Bool.pick(G.Route,Bool.and(Cmp.is_eq(k),Bool.and(Cmp.is_ge(l),Cmp.is_ge(pool))),
     G.Reference{},other),end,keep,stop,active) : F.View}:
  match k l pool:
    case LT{} _ _: {==}
    case GT{} _ _: {==}
    case EQ{} LT{} _: {==}
    case EQ{} EQ{} LT{}: {==}
    case EQ{} EQ{} EQ{}: {==}
    case EQ{} EQ{} GT{}: {==}
    case EQ{} GT{} LT{}: {==}
    case EQ{} GT{} EQ{}: {==}
    case EQ{} GT{} GT{}: {==}

def choose(+t: List<&2,Nat>,+end: F.View,+keep: F.View,+stop: F.View,+active: F.View) ->
  {P.choose(t,keep,stop,active) == pick(G.kind(t),end,keep,stop,active) : F.View}:
  +k = S.cell(t,0n)
  +a = Nat.is_eq(k,3n)
  +b = Nat.is_eq(k,2n)
  +l = Z.compare(S.cell(t,11n),0n)
  +pool = Z.compare(S.cell(t,13n),0n)
  +other = Bool.pick(G.Route,Bool.or(a,b),G.Skip{},G.Stop{})
  %Equal.sym(F.View,Bool.pick(F.View,a,keep,Bool.pick(F.View,b,keep,stop)),
    pick(other,end,keep,stop,active),scalar(a,b,end,keep,stop,active)) :
    {Bool.pick(F.View,Nat.is_ne(k,7n),_,Bool.pick(F.View,Cmp.is_lt(l),_,
      Bool.pick(F.View,Cmp.is_lt(pool),_,active))) == pick(G.kind(t),end,keep,stop,active) : F.View}
  reference(Nat.cmp(k,7n),l,pool,other,end,keep,stop,active)

def bound(+o: Cmp,+v: F.View) ->
  {Bool.pick(F.View,Cmp.is_ge(o),F.FlatFault{},Bool.pick(F.View,Cmp.is_lt(o),v,F.FlatFault{})) ==
   Bool.pick(F.View,Cmp.is_lt(o),v,F.FlatFault{}) : F.View}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def gate(+s: Cmp,+inside: Bool,+on: Bool,+valid: Bool,+kind: G.Route,
         +end: F.View,+keep: F.View,+stop: F.View,+active: F.View) ->
  {Bool.pick(F.View,Cmp.is_lt(s),end,Bool.pick(F.View,inside,
     Bool.pick(F.View,on,Bool.pick(F.View,valid,pick(kind,end,keep,stop,active),F.FlatFault{}),keep),F.FlatFault{})) ==
   pick(Bool.pick(G.Route,Cmp.is_ge(s),Bool.pick(G.Route,inside,
     Bool.pick(G.Route,on,Bool.pick(G.Route,valid,kind,G.Invalid{}),G.Skip{}),G.Invalid{}),G.EndScan{}),
     end,keep,stop,active) : F.View}:
  match s inside on valid:
    case LT{} _ _ _: {==}
    case EQ{} False{} _ _: {==}
    case GT{} False{} _ _: {==}
    case EQ{} True{} False{} _: {==}
    case GT{} True{} False{} _: {==}
    case EQ{} True{} True{} False{}: {==}
    case GT{} True{} True{} False{}: {==}
    case EQ{} True{} True{} True{}: {==}
    case GT{} True{} True{} True{}: {==}

def path(+h: R.ABI,+xs: T.Rows(),+ys: T.Rows(),+i: Nat,+j: Nat,+b: Bool,+r: G.Route,+active: F.View) -> F.View:
  +p = P.owner(h,xs)
  +n = S.cell(P.row(xs,j),6n)
  pick(r,F.exit(p,i,j,b,True{},ys),F.back(p,i,n,b,ys),F.exit(p,i,n,b,False{},ys),active)

def step(+h: R.ABI,+xs: T.Rows(),+ys: T.Rows(),+i: Nat,+j: Nat,+b: Bool,+active: F.View,
         len: {S.rows(ys) == S.rows(R.initial(h)) : Nat}) ->
  {P.step(h,xs,ys,i,j,b,active) == path(h,xs,ys,i,j,b,G.route(xs,ys,j),active) : F.View}:
  +p = P.owner(h,xs)
  +row = P.row(xs,j)
  +n = S.cell(row,6n)
  +k = D.wide(row,10n)
  +idx = S.link(True{},j)
  +end = F.exit(p,i,j,b,True{},ys)
  +keep = F.back(p,i,n,b,ys)
  +stop = F.exit(p,i,n,b,False{},ys)
  +rhs = path(h,xs,ys,i,j,b,G.route(xs,ys,j),active)
  +t = S.row_at(ys,k)
  +test = P.choose(t,keep,stop,active)
  +v = Bool.pick(F.View,D.active(row),P.checked(k,S.rows(ys),test),keep)
  +s = Z.compare(idx,0n)
  +yes = Nat.is_lt(idx,S.rows(xs))
  %len : {Bool.pick(F.View,Cmp.is_lt(Z.compare32(j,0n)),end,
    P.checked(idx,S.rows(xs),Bool.pick(F.View,D.active(row),P.checked(k,_,test),keep))) == rhs : F.View}
  %Equal.sym(Cmp,Z.compare32(j,0n),s,H.zero(j)) :
    {Bool.pick(F.View,Cmp.is_lt(_),end,P.checked(idx,S.rows(xs),v)) == rhs : F.View}
  %Equal.sym(F.View,P.checked(idx,S.rows(xs),v),Bool.pick(F.View,yes,v,F.FlatFault{}),
    bound(Nat.cmp(idx,S.rows(xs)),v)) : {Bool.pick(F.View,Cmp.is_lt(s),end,_) == rhs : F.View}
  %Equal.sym(F.View,P.checked(k,S.rows(ys),test),Bool.pick(F.View,Nat.is_lt(k,S.rows(ys)),test,F.FlatFault{}),
    bound(Nat.cmp(k,S.rows(ys)),test)) :
    {Bool.pick(F.View,Cmp.is_lt(s),end,Bool.pick(F.View,yes,
      Bool.pick(F.View,D.active(row),_,keep),F.FlatFault{})) == rhs : F.View}
  %Equal.sym(F.View,test,pick(G.kind(t),end,keep,stop,active),choose(t,end,keep,stop,active)) :
    {Bool.pick(F.View,Cmp.is_lt(s),end,Bool.pick(F.View,yes,
      Bool.pick(F.View,D.active(row),Bool.pick(F.View,Nat.is_lt(k,S.rows(ys)),_,F.FlatFault{}),keep),F.FlatFault{})) == rhs : F.View}
  gate(s,yes,D.active(row),Nat.is_lt(k,S.rows(ys)),G.kind(t),end,keep,stop,active)
