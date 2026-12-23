import Base
import ./ImageTypeExpr.bend as E
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizePlan.bend as P
import ./StageRule.bend as Rule

# The size query receives the whole self reply and its revised owner.
def Size() -> Type:
  @+pair: S.Value -> @+owner: S.Value -> S.Value

def first(self: S.Value,size: Size()) -> S.Value:
  S.chain(self,+q => S.bind(S.second(q),+r => S.choose(S.first(q),E.pair(S.bit(True{}),r),
    S.chain(size(q,r),+v => S.bind(S.second(v),+next =>
      E.pair(S.binary(S.Ne{},S.Exact{},S.first(v),S.word(0n)),next))))))

def finish(v: S.Value,yes: Nat,no: Nat) -> S.Value:
  S.chain(v,+q => S.bind(S.second(q),+r => S.choose(S.first(q),E.pair(S.word(yes),r),E.pair(S.word(no),r))))

def tags(+ys: List<&2,List<&2,Nat>>,+i: Nat,kind: S.Value) -> S.Value:
  +mode = E.column(ys,i,9n)
  S.binary(S.And{},S.Exact{},E.eq(kind,5n),E.either(E.eq(mode,3n),E.eq(mode,4n)))

def branch(+ys: List<&2,List<&2,Nat>>,+i: Nat,kind: S.Value,self: S.Value,size: Size(),image: S.Value) -> S.Value:
  S.bind(kind,+k => S.choose(tags(ys,i,k),finish(first(self,size),0n,1n),finish(image,2n,0n)))

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,self: S.Value,size: Size(),image: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),E.pair(S.word(0n),P.input(xs,ys)),
    branch(ys,i,E.kind(ys,i),self,size,image))

def imaged(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) ->
  {finish(X.value(xs,r),2n,0n) == Rule.value(xs,Rule.imaged(r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},zs}: {==}

def sized(+xs: List<&2,List<&2,Nat>>,+r: D.Reply) ->
  {finish(S.chain(D.value(xs,r),+v => S.bind(S.second(v),+next =>
      E.pair(S.binary(S.Ne{},S.Exact{},S.first(v),S.word(0n)),next))),0n,1n) ==
   Rule.value(xs,Rule.graded(r)) : S.Value}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},zs}: {==}
    case D.Sized{D.Class1{},zs}: {==}
    case D.Sized{D.Class2{},zs}: {==}

def Next(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,size: Size()) -> Type:
  @+zs: List<&2,List<&2,Nat>> -> @same: {r == X.Flagged{False{},zs} : X.Reply} ->
    {size(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs)) == D.value(xs,Rule.element(p,xs,zs,i)) : S.Value}

def after(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,size: Size(),next: Next(p,xs,i,r,size)) ->
  {finish(first(X.value(xs,r),size),0n,1n) == Rule.value(xs,Rule.after(p,xs,i,r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},+zs}:
      +reply = Rule.element(p,xs,zs,i)
      %Equal.sym(S.Value,size(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs)),D.value(xs,reply),next(zs,{==})) :
        {finish(S.chain(_,+v => S.bind(S.second(v),+w =>
            E.pair(S.binary(S.Ne{},S.Exact{},S.first(v),S.word(0n)),w))),0n,1n) ==
         Rule.value(xs,Rule.graded(reply)) : S.Value}
      sized(xs,reply)

# Each call is needed only on its own path. The premises state the
# tests that have succeeded there.
def Self(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,self: S.Value) -> Type:
  @out: {X.outside(i,ys) == False{} : Bool} -> @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
    @grow: {Rule.growing(S.row_at(ys,i)) == True{} : Bool} -> {self == R.result(p,xs,ys,i) : S.Value}

def Again(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,size: Size()) -> Type:
  @out: {X.outside(i,ys) == False{} : Bool} -> @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
    @grow: {Rule.growing(S.row_at(ys,i)) == True{} : Bool} -> Next(p,xs,i,R.run(p,xs,ys,i),size)

def Picture(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,image: S.Value) -> Type:
  @other: {Bool.and(Bool.not(X.outside(i,ys)),Rule.growing(S.row_at(ys,i))) == False{} : Bool} ->
    {image == X.result(p,xs,ys,i) : S.Value}

def tag(+a: Bool,+b: Bool,+c: Bool) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),E.either(S.bit(b),S.bit(c))) == S.bit(Bool.and(a,Bool.or(b,c))) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def kept(+a: Bool,+b: Bool,+no: {a == False{} : Bool},+other: {b == False{} : Bool}) ->
  {Bool.and(Bool.not(a),b) == False{} : Bool}:
  %Equal.sym(Bool,a,False{},no) : {Bool.and(Bool.not(_),b) == False{} : Bool}
  other

def dropped(+a: Bool,+b: Bool,+yes: {a == True{} : Bool}) -> {Bool.and(Bool.not(a),b) == False{} : Bool}:
  %Equal.sym(Bool,a,True{},yes) : {Bool.and(Bool.not(_),b) == False{} : Bool}
  {==}

def chosen(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+self: S.Value,size: Size(),+image: S.Value,
           +b: Bool,+grow: {Rule.growing(S.row_at(ys,i)) == b : Bool},
           +out: {X.outside(i,ys) == False{} : Bool},+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           one: Self(p,xs,ys,i,self),two: Again(p,xs,ys,i,size),three: Picture(p,xs,ys,i,image)) ->
  {S.choose(S.bit(b),finish(first(self,size),0n,1n),finish(image,2n,0n)) ==
   Rule.value(xs,Bool.pick(Rule.Reply,b,Rule.after(p,xs,i,R.run(p,xs,ys,i)),Rule.imaged(X.run(p,xs,ys,i)))) : S.Value}:
  match b:
    case True{}:
      +r = R.run(p,xs,ys,i)
      %Equal.sym(S.Value,self,X.value(xs,r),one(out,inside,grow)) :
        {finish(first(_,size),0n,1n) == Rule.value(xs,Rule.after(p,xs,i,r)) : S.Value}
      after(p,xs,i,r,size,two(out,inside,grow))
    case False{}:
      +r = X.run(p,xs,ys,i)
      +test = kept(X.outside(i,ys),Rule.growing(S.row_at(ys,i)),out,grow)
      %Equal.sym(S.Value,image,X.value(xs,r),three(test)) :
        {finish(_,2n,0n) == Rule.value(xs,Rule.imaged(r)) : S.Value}
      imaged(xs,r)

# With both signed bounds established, all three loads share one check.
def inner(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+self: S.Value,size: Size(),+image: S.Value,
          +b: Bool,+inside: {Nat.is_lt(i,S.rows(ys)) == b : Bool},+out: {X.outside(i,ys) == False{} : Bool},
          one: Self(p,xs,ys,i,self),two: Again(p,xs,ys,i,size),three: Picture(p,xs,ys,i,image)) ->
  {branch(ys,i,E.column(ys,i,0n),self,size,image) ==
   Rule.value(xs,Bool.pick(Rule.Reply,b,Rule.select(p,xs,ys,i),Rule.Failed{})) : S.Value}:
  match b:
    case False{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),False{},inside) :
        {branch(ys,i,S.within(_,S.word(S.cell(S.row_at(ys,i),0n))),self,size,image) == S.Fault{} : S.Value}
      {==}
    case True{}:
      +row = S.row_at(ys,i)
      +goal = Rule.value(xs,Rule.select(p,xs,ys,i))
      +a = Nat.is_eq(S.cell(row,0n),5n)
      +c = Nat.is_eq(S.cell(row,9n),3n)
      +d = Nat.is_eq(S.cell(row,9n),4n)
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
        {S.bind(S.within(_,S.word(S.cell(row,0n))),+k => S.choose(S.binary(S.And{},S.Exact{},E.eq(k,5n),
          E.either(E.eq(S.within(_,S.word(S.cell(row,9n))),3n),E.eq(S.within(_,S.word(S.cell(row,9n))),4n))),finish(first(self,size),0n,1n),finish(image,2n,0n))) == goal : S.Value}
      %Equal.sym(S.Value,S.binary(S.And{},S.Exact{},S.bit(a),E.either(S.bit(c),S.bit(d))),S.bit(Bool.and(a,Bool.or(c,d))),tag(a,c,d)) :
        {S.choose(_,finish(first(self,size),0n,1n),finish(image,2n,0n)) == goal : S.Value}
      chosen(p,xs,ys,i,self,size,image,Rule.growing(row),{==},out,inside,one,two,three)

def outer(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+self: S.Value,size: Size(),+image: S.Value,
          +a: Bool,+b: Bool,+out: {X.outside(i,ys) == Bool.or(a,b) : Bool},
          one: Self(p,xs,ys,i,self),two: Again(p,xs,ys,i,size),three: Picture(p,xs,ys,i,image)) ->
  {S.choose(S.bit(a),E.pair(S.word(0n),P.input(xs,ys)),
     branch(ys,i,S.choose(E.either(S.bit(a),S.bit(b)),S.word(0n),E.column(ys,i,0n)),self,size,image)) ==
   Rule.value(xs,Bool.pick(Rule.Reply,Bool.or(a,b),Rule.Staged{0n,ys},
     Bool.pick(Rule.Reply,Nat.is_lt(i,S.rows(ys)),Rule.select(p,xs,ys,i),Rule.Failed{}))) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}:
      +test = dropped(X.outside(i,ys),Rule.growing(S.row_at(ys,i)),out)
      %Equal.sym(S.Value,image,X.result(p,xs,ys,i),three(test)) :
        {finish(_,2n,0n) == Rule.value(xs,Rule.Staged{0n,ys}) : S.Value}
      %Equal.sym(X.Reply,X.run(p,xs,ys,i),X.Flagged{False{},ys},T.skip(p,xs,ys,i,out)) :
        {finish(X.value(xs,_),2n,0n) == Rule.value(xs,Rule.Staged{0n,ys}) : S.Value}
      {==}
    case False{} False{}:
      inner(p,xs,ys,i,self,size,image,Nat.is_lt(i,S.rows(ys)),{==},out,one,two,three)

def agree(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+self: S.Value,size: Size(),+image: S.Value,
          one: Self(p,xs,ys,i,self),two: Again(p,xs,ys,i,size),three: Picture(p,xs,ys,i,image)) ->
  {run(xs,ys,i,self,size,image) == Rule.result(p,xs,ys,i) : S.Value}:
  outer(p,xs,ys,i,self,size,image,Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),{==},one,two,three)
