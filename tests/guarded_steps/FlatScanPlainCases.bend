import Base
import ./FlatScanAccepted.bend as A
import ./FlatScanMemoSource.bend as Q
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

# Plain evaluation has no graph test. Distinguish the two failures
# before a walk from all its exits, including an invalid declaration.
def Cast(+p: S.Policy,+ys: K.Rows(),+i: Nat,P: Type) -> Type:
  @valid: {X.outside(i,ys) == False{} : Bool} -> @bad: {D.valid_key(p,i) == False{} : Bool} -> P

def Failed(+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,P: Type) -> Type:
  @row: A.Struct(K.Plain{p},xs,ys,i) -> @bad: {X.classify(xs,ys,i,p) == D.Failed{} : D.Reply} -> P

def Visit(+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,P: Type) -> Type:
  @+zs: K.Rows() -> @row: A.Struct(K.Plain{p},xs,ys,i) -> @sized: A.Size(K.Plain{p},xs,ys,i,D.Class1{},zs) -> P

def classified(-P: Type,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+r: D.Reply,
               row: A.Struct(K.Plain{p},xs,ys,i),sized: {X.classify(xs,ys,i,p) == r : D.Reply},
               failed: Failed(p,xs,ys,i,P),skip: A.Skip(K.Plain{p},xs,ys,i,P),go: Visit(p,xs,ys,i,P)) -> P:
  match r:
    case D.Failed{}: failed(row,sized)
    case D.Sized{D.Class0{},+zs}: skip(zs,D.Class0{},row,sized,{==})
    case D.Sized{D.Class2{},+zs}: skip(zs,D.Class2{},row,sized,{==})
    case D.Sized{D.Class1{},+zs}: go(zs,row,sized)

def missed(-P: Type,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+b: Bool,
           miss: A.EmptySlot(K.Plain{p},ys,i),test: {A.kind(ys,i) == b : Bool},
           other: A.Other(K.Plain{p},ys,i,P),failed: Failed(p,xs,ys,i,P),
           skip: A.Skip(K.Plain{p},xs,ys,i,P),go: Visit(p,xs,ys,i,P)) -> P:
  match b:
    case False{}: other(miss,test)
    case True{}:
      classified(P,p,xs,ys,i,X.classify(xs,ys,i,p),(miss,test,Unit{}),{==},failed,skip,go)

def lookup(-P: Type,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: Maybe<&2,D.Class>,
           valid: A.Valid(K.Plain{p},ys,i),memo: {Q.cache(ys,i) == v : Maybe<&2,D.Class>},
           hit: A.Hit(K.Plain{p},ys,i,P),other: A.Other(K.Plain{p},ys,i,P),failed: Failed(p,xs,ys,i,P),
           skip: A.Skip(K.Plain{p},xs,ys,i,P),go: Visit(p,xs,ys,i,P)) -> P:
  match v:
    case Some{+c}: hit(c,valid,memo)
    case None{}: missed(P,p,xs,ys,i,A.kind(ys,i),(valid,memo),{==},other,failed,skip,go)

def split(-P: Type,+b: Bool,yes: @ok: {b == True{} : Bool} -> P,no: @bad: {b == False{} : Bool} -> P) -> P:
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def cases(-P: Type,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
          outside: @out: {X.outside(i,ys) == True{} : Bool} -> P,cast: Cast(p,ys,i,P),
          hit: A.Hit(K.Plain{p},ys,i,P),other: A.Other(K.Plain{p},ys,i,P),failed: Failed(p,xs,ys,i,P),
          skip: A.Skip(K.Plain{p},xs,ys,i,P),go: Visit(p,xs,ys,i,P)) -> P:
  split(P,X.outside(i,ys),outside,valid =>
    +live : {X.outside(i,ys) == False{} : Bool} = valid
    split(P,D.valid_key(p,i),
      fits => lookup(P,p,xs,ys,i,Q.cache(ys,i),(live,fits),{==},hit,other,failed,skip,go),
      bad => cast(live,bad)))
