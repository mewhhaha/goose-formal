import Base
import ./ImageTypeRule.bend as X
import ./PrefixRule.bend as R
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./SizeClass.bend as D

# The model and the source evaluate one member in the same order, so
# both use these shapes. A call receives the pair that preceded it,
# because the source keeps that pair in scope.
def Query() -> Type:
  @+v: S.Value -> @+r: S.Value -> @+key: S.Value -> S.Value

def Then() -> Type:
  @+v: S.Value -> @+r: S.Value -> S.Value

def column(r: S.Value,table: Nat,v: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,table),S.apply(~S.pair,v,S.word(k)))

def borrow(r: S.Value,table: Nat,i: S.Value) -> S.Value:
  S.bind(i,+at => S.second(S.apply(~S.pair,S.apply(~S.index,S.member(r,table),at),at)))

def eq(v: S.Value,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(k))

def answer(b: Bool,r: S.Value) -> S.Value:
  S.apply(~S.pair,S.bit(b),r)

def level(v: S.Value,+n: Nat) -> S.Value:
  S.chain(v,+a => S.bind(S.second(a),+r => S.apply(~S.pair,eq(S.first(a),n),r)))

def gate(v: S.Value,yes: Then(),no: Then()) -> S.Value:
  S.chain(v,+a => S.bind(S.second(a),+r => S.choose(S.first(a),yes(a,r),no(a,r))))

def negated(v: S.Value) -> S.Value:
  S.chain(v,+a => S.bind(S.second(a),+r => S.apply(~S.pair,S.invert(S.first(a)),r)))

def key(r: S.Value,i: S.Value) -> S.Value:
  S.widen32(column(r,4n,i,10n))

def direct(sized: S.Value,image: Query(),+i: S.Value) -> S.Value:
  gate(level(sized,1n),+a => +r => negated(image(a,r,key(r,i))),+a => +r => answer(False{},r))

def joined(sized: S.Value,image: Query(),child: Query(),+i: S.Value) -> S.Value:
  gate(direct(sized,image,i),+a => +r => answer(True{},r),+a => +r => child(a,r,key(r,i)))

def member(+r: S.Value,+i: S.Value,sized: S.Value,image: Query(),child: Query()) -> S.Value:
  S.choose(eq(S.binary(S.BitAnd{64n},S.Exact{},column(r,4n,i,1n),S.power(19n)),0n),
    joined(sized,image,child,i),answer(False{},r))

def opened(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
           inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  {column(Y.input(xs,ys),4n,S.word(j),k) == S.word(S.cell(S.row_at(xs,j),k)) : S.Value}:
  +v = S.word(S.cell(S.row_at(xs,j),k))
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},inside) : {S.within(_,v) == v : S.Value}
  {==}

def child_key(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
              inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  {key(Y.input(xs,ys),S.word(j)) == S.word(D.wide(S.row_at(xs,j),10n)) : S.Value}:
  %Equal.sym(S.Value,column(Y.input(xs,ys),4n,S.word(j),10n),S.word(S.cell(S.row_at(xs,j),10n)),opened(xs,ys,j,10n,inside)) :
    {S.widen32(_) == S.word(D.wide(S.row_at(xs,j),10n)) : S.Value}
  {==}

def flipped(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) ->
  {negated(X.value(xs,r)) == X.value(xs,R.negate(r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{_,_}: {==}

# The image query runs only on a member of size class one.
def Framed(image: Query(),+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,+r: D.Reply) -> Type:
  @+zs: List<&2,List<&2,Nat>> -> @+v: S.Value -> @done: {r == D.Sized{D.Class1{},zs} : D.Reply} ->
  {image(v,Y.input(xs,zs),S.word(k)) == X.value(xs,X.run(p,xs,zs,k)) : S.Value}

def framed(-image: Query(),+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+j: Nat,+r: D.Reply,
           +inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},ok: Framed(image,p,xs,D.wide(S.row_at(xs,j),10n),r)) ->
  {direct(D.value(xs,r),image,S.word(j)) == X.value(xs,R.framed(p,xs,D.wide(S.row_at(xs,j),10n),r)) : S.Value}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},_}: {==}
    case D.Sized{D.Class2{},_}: {==}
    case D.Sized{D.Class1{},+zs}:
      +k = D.wide(S.row_at(xs,j),10n)
      +a = X.value(xs,X.Flagged{True{},zs})
      +goal = X.value(xs,R.negate(X.run(p,xs,zs,k)))
      %Equal.sym(S.Value,key(Y.input(xs,zs),S.word(j)),S.word(k),child_key(xs,zs,j,inside)) :
        {negated(image(a,Y.input(xs,zs),_)) == goal : S.Value}
      %Equal.sym(S.Value,image(a,Y.input(xs,zs),S.word(k)),X.value(xs,X.run(p,xs,zs,k)),ok(zs,a,{==})) :
        {negated(_) == goal : S.Value}
      flipped(xs,X.run(p,xs,zs,k))

def Reached(child: Query(),+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,+r: X.Reply) -> Type:
  @+zs: List<&2,List<&2,Nat>> -> @+v: S.Value -> @done: {r == X.Flagged{False{},zs} : X.Reply} ->
  {child(v,Y.input(xs,zs),S.word(k)) == X.value(xs,R.run(s,p,xs,zs,D.At{k})) : S.Value}

def either(-child: Query(),+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+j: Nat,+r: X.Reply,
           +inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},ok: Reached(child,s,p,xs,D.wide(S.row_at(xs,j),10n),r)) ->
  {gate(X.value(xs,r),+a => +r => answer(True{},r),+a => +r => child(a,r,key(r,S.word(j)))) ==
   X.value(xs,R.either(r,+zs => R.run(s,p,xs,zs,D.At{D.wide(S.row_at(xs,j),10n)}))) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},_}: {==}
    case X.Flagged{False{},+zs}:
      +k = D.wide(S.row_at(xs,j),10n)
      +a = X.value(xs,X.Flagged{False{},zs})
      %Equal.sym(S.Value,key(Y.input(xs,zs),S.word(j)),S.word(k),child_key(xs,zs,j,inside)) :
        {child(a,Y.input(xs,zs),_) == X.value(xs,R.run(s,p,xs,zs,D.At{k})) : S.Value}
      ok(zs,a,{==})

def update(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+j: Nat,r: D.Reply) -> X.Reply:
  +k = D.wide(S.row_at(xs,j),10n)
  R.either(R.framed(p,xs,k,r),+zs => R.run(s,p,xs,zs,D.At{k}))

def combined(-image: Query(),-child: Query(),+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+j: Nat,+sized: S.Value,+r: D.Reply,
             size: {sized == D.value(xs,r) : S.Value},+inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
             one: Framed(image,p,xs,D.wide(S.row_at(xs,j),10n),r),
             two: Reached(child,s,p,xs,D.wide(S.row_at(xs,j),10n),R.framed(p,xs,D.wide(S.row_at(xs,j),10n),r))) ->
  {joined(sized,image,child,S.word(j)) == X.value(xs,update(s,p,xs,j,r)) : S.Value}:
  +k = D.wide(S.row_at(xs,j),10n)
  +f = R.framed(p,xs,k,r)
  +goal = X.value(xs,update(s,p,xs,j,r))
  %Equal.sym(S.Value,sized,D.value(xs,r),size) : {joined(_,image,child,S.word(j)) == goal : S.Value}
  %Equal.sym(S.Value,direct(D.value(xs,r),image,S.word(j)),X.value(xs,f),framed(image,p,xs,j,r,inside,one)) :
    {gate(_,+a => +r => answer(True{},r),+a => +r => child(a,r,key(r,S.word(j)))) == goal : S.Value}
  either(child,s,p,xs,j,f,inside,two)

def updated(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,take: Bool) -> X.Reply:
  Bool.pick(X.Reply,take,update(s,p,xs,j,X.classify(xs,ys,D.wide(S.row_at(xs,j),10n),p)),X.Flagged{False{},ys})

def choose(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+take: Bool,-value: S.Value,+r: X.Reply,
           ok: @yes: {take == True{} : Bool} -> {value == X.value(xs,r) : S.Value}) ->
  {S.choose(S.bit(take),value,X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,Bool.pick(X.Reply,take,r,X.Flagged{False{},ys})) : S.Value}:
  match take:
    case False{}: {==}
    case True{}: ok({==})

# Padding members are skipped before either query runs.
def visited(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
            +sized: S.Value,-image: Query(),-child: Query(),+inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
            ok: @yes: {D.active(S.row_at(xs,j)) == True{} : Bool} ->
              {joined(sized,image,child,S.word(j)) == X.value(xs,update(s,p,xs,j,X.classify(xs,ys,D.wide(S.row_at(xs,j),10n),p))) : S.Value}) ->
  {member(Y.input(xs,ys),S.word(j),sized,image,child) == X.value(xs,updated(s,p,xs,ys,j,D.active(S.row_at(xs,j)))) : S.Value}:
  +row = S.row_at(xs,j)
  +r = update(s,p,xs,j,X.classify(xs,ys,D.wide(row,10n),p))
  +goal = X.value(xs,updated(s,p,xs,ys,j,D.active(row)))
  %Equal.sym(S.Value,column(Y.input(xs,ys),4n,S.word(j),1n),S.word(S.cell(row,1n)),opened(xs,ys,j,1n,inside)) :
    {S.choose(eq(S.binary(S.BitAnd{64n},S.Exact{},_,S.power(19n)),0n),joined(sized,image,child,S.word(j)),answer(False{},Y.input(xs,ys))) == goal : S.Value}
  choose(xs,ys,D.active(row),joined(sized,image,child,S.word(j)),r,ok)
