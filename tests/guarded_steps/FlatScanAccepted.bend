import Base
import ./FlatScanArmAdmission.bend as A
import ./FlatScanMemoSource.bend as Q
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as L
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as J
import ./TailRule.bend as K

# Both true and false answers are successful. This condition refers
# only to the independent rule, including the guards of selected calls.
def accepted(r: X.Reply) -> Bool:
  match r:
    case X.Failed{}: False{}
    case X.Flagged{b,zs}: True{}

def Answer(r: X.Reply) -> Data:
  {accepted(r) == True{} : Bool}

def required(-P: Type,+a: Bool,+r: X.Reply,yes: Answer(Bool.pick(X.Reply,a,r,X.Failed{})),
             next: @ok: {a == True{} : Bool} -> @live: Answer(r) -> P) -> P:
  match a:
    case True{}: next({==},yes)
    case False{}: L.absurd(P,L.impossible(yes))

def second(-P: Type,+a: Bool,+b: Bool,+r: X.Reply,yes: Answer(Bool.pick(X.Reply,Bool.and(a,b),r,X.Failed{})),
           next: @ok: {b == True{} : Bool} -> @live: Answer(r) -> P) -> P:
  required(P,Bool.and(a,b),r,yes,both => ok => next(L.tail(a,b,L.both(a,b,both)),ok))

def Graph(m: K.Mode,b: Bool) -> Type:
  match m:
    case K.Checked{}: {b == True{} : Bool}
    case K.Plain{p}: Unit

def graph(-P: Type,+m: K.Mode,+b: Bool,+r: X.Reply,yes: Answer(K.allow(m,b,r)),
          next: @ok: Graph(m,b) -> @live: Answer(r) -> P) -> P:
  match m:
    case K.Checked{}: required(P,b,r,yes,next)
    case K.Plain{p}: next(Unit{},yes)

def complete(+i: Nat,+a: Z.Action,yes: Answer(Z.finish(i,a))) ->
  {A.complete(a) == True{} : Bool}:
  match a:
    case Z.Fault{}: yes
    case Z.More{j,b,zs}: yes
    case Z.Finished{j,b,ok,zs}: {==}

def Finished(+m: K.Mode,+xs: K.Rows(),+zs: K.Rows(),+i: Nat) -> Type:
  {Nat.is_lt(R.declaration(zs,i),S.rows(xs)) == True{} : Bool} &
  {A.complete(Z.walk(1n+S.rows(xs),m,xs,zs,R.first(xs,zs,i),False{})) == True{} : Bool}

def scan(+m: K.Mode,+xs: K.Rows(),+zs: K.Rows(),+i: Nat,yes: Answer(Z.scan(m,xs,zs,i))) ->
  Finished(m,xs,zs,i):
  +a = Z.walk(1n+S.rows(xs),m,xs,zs,R.first(xs,zs,i),False{})
  second(Finished(m,xs,zs,i),Nat.is_lt(i,S.rows(zs)),Nat.is_lt(R.declaration(zs,i),S.rows(xs)),Z.finish(i,a),yes,
    present => ok => (present,complete(i,a,ok)))

def Valid(+m: K.Mode,+ys: K.Rows(),+i: Nat) -> Type:
  {X.outside(i,ys) == False{} : Bool} & {D.valid_key(K.policy(m),i) == True{} : Bool}

def EmptySlot(+m: K.Mode,+ys: K.Rows(),+i: Nat) -> Type:
  Valid(m,ys,i) & {Q.cache(ys,i) == None{} : Maybe<&2,D.Class>}

def kind(ys: K.Rows(),i: Nat) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n)

def Struct(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat) -> Type:
  EmptySlot(m,ys,i) & {kind(ys,i) == True{} : Bool} & Graph(m,J.allowed(xs,ys,i))

def Size(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,c: D.Class,zs: K.Rows()) -> Type:
  {X.classify(xs,ys,i,K.policy(m)) == D.Sized{c,zs} : D.Reply}

# Expose the facts needed by each proof without asking the caller to
# predict any of the memo, size or traversal outcomes.
def Hit(+m: K.Mode,+ys: K.Rows(),+i: Nat,P: Type) -> Type:
  @+v: D.Class -> @valid: Valid(m,ys,i) -> @hit: {Q.cache(ys,i) == Some{v} : Maybe<&2,D.Class>} -> P

def Other(+m: K.Mode,+ys: K.Rows(),+i: Nat,P: Type) -> Type:
  @miss: EmptySlot(m,ys,i) -> @fail: {kind(ys,i) == False{} : Bool} -> P

def Skip(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,P: Type) -> Type:
  @+zs: K.Rows() -> @+c: D.Class -> @row: Struct(m,xs,ys,i) -> @sized: Size(m,xs,ys,i,c,zs) ->
    @other: {Nat.is_eq(D.size(c),1n) == False{} : Bool} -> P

def Scan(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,P: Type) -> Type:
  @+zs: K.Rows() -> @row: Struct(m,xs,ys,i) -> @sized: Size(m,xs,ys,i,D.Class1{},zs) ->
    @finished: Finished(m,xs,zs,i) -> P

def classified(-P: Type,+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+r: D.Reply,
               row: Struct(m,xs,ys,i),sized: {X.classify(xs,ys,i,K.policy(m)) == r : D.Reply},
               yes: Answer(Z.after(m,xs,i,r)),skip: Skip(m,xs,ys,i,P),go: Scan(m,xs,ys,i,P)) -> P:
  match r:
    case D.Failed{}: L.absurd(P,L.impossible(yes))
    case D.Sized{D.Class0{},+zs}: skip(zs,D.Class0{},row,sized,{==})
    case D.Sized{D.Class2{},+zs}: skip(zs,D.Class2{},row,sized,{==})
    case D.Sized{D.Class1{},+zs}: go(zs,row,sized,scan(m,xs,zs,i,yes))

def guarded(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,b: Bool) -> X.Reply:
  +r = Z.after(m,xs,i,X.classify(xs,ys,i,K.policy(m)))
  Bool.pick(X.Reply,b,K.allow(m,J.allowed(xs,ys,i),r),Z.write(ys,i,False{}))

def missed(-P: Type,+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+b: Bool,
           miss: EmptySlot(m,ys,i),test: {kind(ys,i) == b : Bool},yes: Answer(guarded(m,xs,ys,i,b)),
           other: Other(m,ys,i,P),skip: Skip(m,xs,ys,i,P),go: Scan(m,xs,ys,i,P)) -> P:
  match b:
    case False{}: other(miss,test)
    case True{}:
      +r = X.classify(xs,ys,i,K.policy(m))
      graph(P,m,J.allowed(xs,ys,i),Z.after(m,xs,i,r),yes,
        allowed => ok => classified(P,m,xs,ys,i,r,(miss,test,allowed),{==},ok,skip,go))

def lookup(-P: Type,+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: Maybe<&2,D.Class>,
           valid: Valid(m,ys,i),memo: {Q.cache(ys,i) == v : Maybe<&2,D.Class>},
           yes: Answer(X.select(ys,v,Z.miss(m,xs,ys,i))),
           hit: Hit(m,ys,i,P),other: Other(m,ys,i,P),skip: Skip(m,xs,ys,i,P),go: Scan(m,xs,ys,i,P)) -> P:
  match v:
    case Some{+c}: hit(c,valid,memo)
    case None{}: missed(P,m,xs,ys,i,kind(ys,i),(valid,memo),{==},yes,other,skip,go)

def gate(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,b: Bool) -> X.Reply:
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(m),i))
  +r = X.select(ys,Q.cache(ys,i),Z.miss(m,xs,ys,i))
  Bool.pick(X.Reply,b,X.Flagged{False{},ys},Bool.pick(X.Reply,valid,r,X.Failed{}))

def entry(-P: Type,+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+b: Bool,
          out: {X.outside(i,ys) == b : Bool},yes: Answer(gate(m,xs,ys,i,b)),
          outside: @out: {X.outside(i,ys) == True{} : Bool} -> P,
          hit: Hit(m,ys,i,P),other: Other(m,ys,i,P),skip: Skip(m,xs,ys,i,P),go: Scan(m,xs,ys,i,P)) -> P:
  match b:
    case True{}: outside(out)
    case False{}:
      +v = Q.cache(ys,i)
      +r = X.select(ys,v,Z.miss(m,xs,ys,i))
      second(P,Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(m),i),r,yes,
        fits => ok => lookup(P,m,xs,ys,i,v,(out,fits),{==},ok,hit,other,skip,go))

def cases(-P: Type,+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,yes: Answer(Z.run(m,xs,ys,i)),
          outside: @out: {X.outside(i,ys) == True{} : Bool} -> P,
          hit: Hit(m,ys,i,P),other: Other(m,ys,i,P),skip: Skip(m,xs,ys,i,P),go: Scan(m,xs,ys,i,P)) -> P:
  entry(P,m,xs,ys,i,X.outside(i,ys),{==},yes,outside,hit,other,skip,go)
