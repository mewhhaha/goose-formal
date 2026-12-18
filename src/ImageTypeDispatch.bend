import Base
import ./Semantics.bend as S
import ./ImageTypeRule.bend as X
import ./ImageTypeExpr.bend as E
import ./ImageTypeCache.bend as K
import ./ImageRule.bend as I
import ./SizeClass.bend as D
import ./SizePlan.bend as P
import ./ImageTypeFields.bend as F
import ./SizeQuery.bend as C
import ./Signed.bend as Z

def key(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),0n)

def goal(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  E.gate(P.input(xs,ys),S.word(key(ys,i)),D.result(p,xs,ys,i))

def Search(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,search: E.Search()) -> Type:
  @admitted: {X.outside(i,ys) == False{} : Bool} ->
  @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  F.Good(xs,i,goal(p,xs,ys,i),search)

def modes(+a: Bool,+b: Bool,+c: Bool) ->
  {E.either(S.bit(a),S.binary(S.And{},S.Exact{},S.bit(b),S.bit(c))) ==
   S.bit(Bool.or(a,Bool.and(b,c))) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def open(+row: List<&2,Nat>) -> Bool:
  I.open(S.cell(row,9n),S.cell(row,2n))

def array(+ys: List<&2,List<&2,Nat>>,+i: Nat,inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {E.array(ys,i) == S.bit(open(S.row_at(ys,i))) : S.Value}:
  +row = S.row_at(ys,i)
  +a = S.cell(row,9n)
  +b = S.cell(row,2n)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {E.either(E.eq(S.within(_,S.word(a)),1n),S.binary(S.And{},S.Exact{},
      E.eq(S.within(_,S.word(a)),2n),S.binary(S.SignedLt{},S.Exact{},S.within(_,S.word(b)),S.word(0n)))) ==
      S.bit(open(row)) : S.Value}
  modes(Nat.is_eq(a,1n),Nat.is_eq(a,2n),Cmp.is_lt(Z.compare(b,0n)))

def kind(+ys: List<&2,List<&2,Nat>>,+i: Nat,admitted: {X.outside(i,ys) == False{} : Bool},
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {E.kind(ys,i) == S.word(key(ys,i)) : S.Value}:
  +k = key(ys,i)
  %Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),K.guard(i,ys)) :
    {S.choose(_,S.word(0n),E.column(ys,i,0n)) == S.word(k) : S.Value}
  %Equal.sym(Bool,X.outside(i,ys),False{},admitted) :
    {S.choose(S.bit(_),S.word(0n),E.column(ys,i,0n)) == S.word(k) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {S.within(_,S.word(k)) == S.word(k) : S.Value}
  {==}

def hit(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
        +h: Maybe<&2,D.Class>,search: E.Search(),valid: {D.valid_key(p,i) == True{} : Bool},
        ok: F.Good(xs,i,goal(p,xs,ys,i),search)) ->
  {E.select(p,i,P.input(xs,ys),C.encode(h),S.word(key(ys,i)),S.bit(open(S.row_at(ys,i))),D.result(p,xs,ys,i),search) ==
   X.value(xs,X.select(ys,h,X.miss(xs,ys,i,p,S.row_at(ys,i)))) : S.Value}:
  match h:
    case Some{D.Class0{}}: {==}
    case Some{D.Class1{}}: {==}
    case Some{D.Class2{}}: {==}
    case None{}:
      +k = key(ys,i)
      F.pick(v => E.save(p,i,v),xs,ys,i,k,X.classify(xs,ys,i,p),Nat.is_eq(k,5n),open(S.row_at(ys,i)),search,
        +zs => +out => K.write(p,xs,zs,i,out,valid),ok)

def split(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +skip: Bool,+inside: Bool,+fits: Bool,search: E.Search(),
          +a: {X.outside(i,ys) == skip : Bool},+b: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},
          c: {D.valid_key(p,i) == fits : Bool},ok: Search(p,xs,ys,i,search)) ->
  {S.choose(S.bit(skip),K.pair(xs,ys,Some{False{}}),
     E.select(p,i,P.input(xs,ys),S.within(Bool.and(inside,fits),C.encode(X.lookup(ys,i))),
       E.kind(ys,i),E.array(ys,i),D.result(p,xs,ys,i),search)) ==
   X.value(xs,Bool.pick(X.Reply,skip,X.Flagged{False{},ys},
     Bool.pick(X.Reply,Bool.and(inside,fits),
       X.select(ys,X.lookup(ys,i),X.miss(xs,ys,i,p,S.row_at(ys,i))),X.Failed{}))) : S.Value}:
  match skip inside fits:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}:
      +k = S.word(key(ys,i))
      +v = S.bit(open(S.row_at(ys,i)))
      +h = X.lookup(ys,i)
      +r = P.input(xs,ys)
      +size = D.result(p,xs,ys,i)
      +target = X.value(xs,X.select(ys,h,X.miss(xs,ys,i,p,S.row_at(ys,i))))
      %Equal.sym(S.Value,E.kind(ys,i),k,kind(ys,i,a,b)) :
        {E.select(p,i,r,C.encode(h),_,E.array(ys,i),size,search) == target : S.Value}
      %Equal.sym(S.Value,E.array(ys,i),v,array(ys,i,b)) :
        {E.select(p,i,r,C.encode(h),k,_,size,search) == target : S.Value}
      hit(p,xs,ys,i,h,search,c,ok(a,b))

def dispatch(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             search: E.Search(),ok: Search(p,xs,ys,i,search)) ->
  {E.run(p,xs,ys,i,D.result(p,xs,ys,i),search) == X.result(p,xs,ys,i) : S.Value}:
  +skip = X.outside(i,ys)
  +inside = Nat.is_lt(i,S.rows(ys))
  +fits = D.valid_key(p,i)
  +r = P.input(xs,ys)
  +size = D.result(p,xs,ys,i)
  +v = S.within(Bool.and(inside,fits),C.encode(X.lookup(ys,i)))
  +goal = X.result(p,xs,ys,i)
  %Equal.sym(S.Value,E.guard(i,ys),S.bit(skip),K.guard(i,ys)) :
    {S.choose(_,K.pair(xs,ys,Some{False{}}),
       E.select(p,i,r,E.read(p,ys,i),E.kind(ys,i),E.array(ys,i),size,search)) == goal : S.Value}
  %Equal.sym(S.Value,E.read(p,ys,i),v,K.read(p,ys,i)) :
    {S.choose(S.bit(skip),K.pair(xs,ys,Some{False{}}),
       E.select(p,i,r,_,E.kind(ys,i),E.array(ys,i),size,search)) == goal : S.Value}
  split(p,xs,ys,i,skip,inside,fits,search,{==},{==},{==},ok)
