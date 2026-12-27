import Base
import ./DistanceResult.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DistanceCells.bend as C
import ./Model.bend as M
import ./Entry.bend as E
import ./DistanceCutoff.bend as K
import ./DistanceMeasured.bend as R
import ./DistanceSpec.bend as Q
import ./DistanceGuard.bend as G

def reject(x: Bool,y: Bool) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(False{}),S.bit(Bool.not(x))),S.bit(Bool.not(y)))

def both(x: Bool,y: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(x),S.bit(y))

def test(x: Cmp,y: Cmp) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(False{}),S.bit(Cmp.is_gt(x))),S.bit(Cmp.is_gt(y)))

def complementary(x: Cmp) -> {Cmp.is_gt(x) == Bool.not(Cmp.is_le(x)) : Bool}:
  match x:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def below(+x: Cmp,+y: Cmp) -> {test(x,y) == reject(Cmp.is_le(x),Cmp.is_le(y)) : S.Value}:
  +goal = reject(Cmp.is_le(x),Cmp.is_le(y))
  %Equal.sym(Bool,Cmp.is_gt(x),Bool.not(Cmp.is_le(x)),complementary(x)) :
    {S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(False{}),S.bit(_)),S.bit(Cmp.is_gt(y))) == goal : S.Value}
  %Equal.sym(Bool,Cmp.is_gt(y),Bool.not(Cmp.is_le(y)),complementary(y)) :
    {S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(False{}),S.bit(Bool.not(Cmp.is_le(x)))),S.bit(_)) == goal : S.Value}
  {==}

def nonnegative(+high:Bool,+size:Nat,ok:{Cmp.is_ge(Z.order(high,False{},size,0n)) == True{} : Bool}) ->
  {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: C.fail({True{} == False{} : Bool},ok)

def signed(+i: Nat,ok: {E.ge(i) == True{} : Bool}) ->
  {Z.compare(i,64n) == Nat.cmp(i,64n) : Cmp}:
  %Equal.sym(Bool,Z.high(63n,i),False{},nonnegative(Z.high(63n,i),i,ok)) :
    {Z.order(_,False{},i,64n) == Nat.cmp(i,64n) : Cmp}
  {==}

def through(xs: List<&2,Nat>,ys: List<&2,Nat>,+limit: Nat,tested: S.Value) -> S.Value:
  S.choose(tested,K.increment(limit),R.body(xs,ys,limit))

def absent(+a:S.Value,+b:S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.Eq{},S.Exact{},a,S.word(0n)),S.binary(S.Eq{},S.Exact{},b,S.word(0n))),
    S.binary(S.SignedGt{},S.Exact{},a,S.word(64n))),S.binary(S.SignedGt{},S.Exact{},b,S.word(64n)))

def raw(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat) ->
  {M.run(xs,ys,limit) == through(xs,ys,limit,absent(S.word(S.count(xs)),S.word(S.count(ys)))) : S.Value}:
  {==}

def assessed(+a:Nat,+b:Nat) ->
  {absent(S.word(1n+a),S.word(1n+b)) == test(Z.compare(1n+a,64n),Z.compare(1n+b,64n)) : S.Value}:
  {==}

def focus(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+test:S.Value,
          yes:{absent(S.word(S.count(xs)),S.word(S.count(ys))) == test : S.Value}) ->
  {M.run(xs,ys,limit) == through(xs,ys,limit,test) : S.Value}:
  %yes : {M.run(xs,ys,limit) == through(xs,ys,limit,_) : S.Value}
  raw(xs,ys,limit)

def opened(+x: Nat,+xs: List<&2,Nat>,+y: Nat,+ys: List<&2,Nat>,+limit: Nat) ->
  {M.run(x <> xs,y <> ys,limit) ==
   through(x <> xs,y <> ys,limit,test(Z.compare(1n+S.count(xs),64n),Z.compare(1n+S.count(ys),64n))) : S.Value}:
  focus(x <> xs,y <> ys,limit,test(Z.compare(1n+S.count(xs),64n),Z.compare(1n+S.count(ys),64n)),
        assessed(S.count(xs),S.count(ys)))

def marked(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+a:Nat,+b:Nat,+v:S.Value,
           h:{E.ge(a) == True{} : Bool},w:{E.ge(b) == True{} : Bool},
           answer:{v == through(xs,ys,limit,test(Z.compare(a,64n),Z.compare(b,64n))) : S.Value}) ->
  {v == through(xs,ys,limit,reject(Nat.is_le(a,64n),Nat.is_le(b,64n))) : S.Value}:
  %below(Nat.cmp(a,64n),Nat.cmp(b,64n)) : {v == through(xs,ys,limit,_) : S.Value}
  %signed(a,h) : {v == through(xs,ys,limit,test(_,Nat.cmp(b,64n))) : S.Value}
  %signed(b,w) : {v == through(xs,ys,limit,test(Z.compare(a,64n),_)) : S.Value}
  answer

def from_guard(+x: Nat,+xs: List<&2,Nat>,+y: Nat,+ys: List<&2,Nat>,+limit: Nat,
               h: {E.ge(1n+S.count(xs)) == True{} : Bool},w: {E.ge(1n+S.count(ys)) == True{} : Bool}) ->
  {M.run(x <> xs,y <> ys,limit) ==
   through(x <> xs,y <> ys,limit,reject(Nat.is_le(1n+S.count(xs),64n),Nat.is_le(1n+S.count(ys),64n))) : S.Value}:
  marked(x <> xs,y <> ys,limit,1n+S.count(xs),1n+S.count(ys),M.run(x <> xs,y <> ys,limit),
         h,w,opened(x,xs,y,ys,limit))

def refused(+a: Nat,+b: Nat,+limit: Nat,+x: Bool,+y: Bool,
            h: {Nat.is_le(1n+a,64n) == x : Bool},w: {Nat.is_le(1n+b,64n) == y : Bool},
            absent: {both(x,y) == S.bit(False{}) : S.Value},
            ok: {E.permitted(1n+a,1n+b,E.safe(limit)) == S.bit(True{}) : S.Value}) ->
  {K.increment(limit) == S.word(G.over(limit)) : S.Value}:
  G.increment(limit,E.first(1n+a,1n+b,E.safe(limit),
    %Equal.sym(Bool,Nat.is_le(1n+a,64n),x,h) : {both(_,Nat.is_le(1n+b,64n)) == S.bit(False{}) : S.Value}
    %Equal.sym(Bool,Nat.is_le(1n+b,64n),y,w) : {both(x,_) == S.bit(False{}) : S.Value}
    absent,ok))

def decide(+a:Bool,+b:Bool,+v:S.Value,+k:S.Value,+distance:Nat,+over:Nat,
           accepted:@ha:{a == True{} : Bool} -> @hb:{b == True{} : Bool} -> {v == S.word(distance) : S.Value},
           rejected:@absent:{both(a,b) == S.bit(False{}) : S.Value} -> {k == S.word(over) : S.Value}) ->
  {S.choose(reject(a,b),k,v) == S.word(Bool.pick(Nat,Bool.and(a,b),distance,over)) : S.Value}:
  match a b:
    case True{} True{}: accepted({==},{==})
    case True{} False{}: rejected({==})
    case False{} True{}: rejected({==})
    case False{} False{}: rejected({==})

def valid(+n:Nat,+b:Bool,ok:{Nat.is_le(n,64n) == b : Bool},yes:{b == True{} : Bool}) ->
  {Nat.is_lt(n,65n) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_lt(n,65n),Nat.is_le(n,64n),Z.closed(n,64n)) : {_ == True{} : Bool}
  Equal.trans(Bool,Nat.is_le(n,64n),b,True{},ok,yes)

def grant(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+a:Bool,+b:Bool,
          h:{Nat.is_le(S.count(xs),64n) == a : Bool},w:{Nat.is_le(S.count(ys),64n) == b : Bool},
          absent:@no:{both(a,b) == S.bit(False{}) : S.Value} -> {K.increment(limit) == S.word(G.over(limit)) : S.Value}) ->
  {through(xs,ys,limit,reject(a,b)) ==
   S.word(Bool.pick(Nat,Bool.and(a,b),Q.distance(xs,ys,limit),G.over(limit))) : S.Value}:
  decide(a,b,R.body(xs,ys,limit),K.increment(limit),Q.distance(xs,ys,limit),G.over(limit),
    (yes => also => R.execute(xs,ys,limit,valid(S.count(xs),a,h,yes),valid(S.count(ys),b,w,also))),absent)

def select(+x: Nat,+xs: List<&2,Nat>,+y: Nat,+ys: List<&2,Nat>,+limit: Nat,+a: Bool,+b: Bool,
           +h: {Nat.is_le(1n+S.count(xs),64n) == a : Bool},+w: {Nat.is_le(1n+S.count(ys),64n) == b : Bool},
           ok: {E.permitted(1n+S.count(xs),1n+S.count(ys),E.safe(limit)) == S.bit(True{}) : S.Value}) ->
  {through(x <> xs,y <> ys,limit,reject(a,b)) ==
   S.word(Bool.pick(Nat,Bool.and(a,b),Q.distance(x <> xs,y <> ys,limit),G.over(limit))) : S.Value}:
  grant(x <> xs,y <> ys,limit,a,b,h,w,
    (outside => refused(S.count(xs),S.count(ys),limit,a,b,h,w,outside,ok)))

def nonempty(+x: Nat,+xs: List<&2,Nat>,+y: Nat,+ys: List<&2,Nat>,+limit: Nat,
             accept: E.Allowed(1n+S.count(xs),1n+S.count(ys),E.safe(limit))) ->
  {M.run(x <> xs,y <> ys,limit) == S.word(Q.answer(x <> xs,y <> ys,limit)) : S.Value}:
  (h,(w,ok)) = accept
  +a = Nat.is_le(1n+S.count(xs),64n)
  +b = Nat.is_le(1n+S.count(ys),64n)
  +left : List<&2,Nat> = x <> xs
  +right : List<&2,Nat> = y <> ys
  +later = through(left,right,limit,reject(a,b))
  +target = Q.answer(left,right,limit)
  +out = Bool.pick(Nat,Bool.and(a,b),Q.distance(left,right,limit),G.over(limit))
  Equal.trans(S.Value,M.run(left,right,limit),later,S.word(target),from_guard(x,xs,y,ys,limit,h,w),
              O.convert(later,target,out,{==},select(x,xs,y,ys,limit,a,b,{==},{==},ok)))

def empty(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,
          exact:{E.result(limit) == S.word(Q.answer(xs,ys,limit)) : S.Value},
          ok:{M.run(xs,ys,limit) == E.result(limit) : S.Value}) ->
  {M.run(xs,ys,limit) == S.word(Q.answer(xs,ys,limit)) : S.Value}:
  Equal.trans(S.Value,M.run(xs,ys,limit),E.result(limit),S.word(Q.answer(xs,ys,limit)),ok,exact)

def total(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,ok: {E.entry(xs,ys,limit) == S.bit(True{}) : S.Value}) ->
  {M.run(xs,ys,limit) == S.word(Q.answer(xs,ys,limit)) : S.Value}:
  match xs ys:
    case Nil{} Nil{}: empty(Nil{},Nil{},limit,{==},E.left(Nil{},limit,ok))
    case Nil{} +y <> +ty: empty(Nil{},y <> ty,limit,{==},E.left(y <> ty,limit,ok))
    case +x <> +tail Nil{}: empty(x <> tail,Nil{},limit,{==},E.right(x,tail,limit,ok))
    case +x <> +tx +y <> +ty: nonempty(x,tx,y,ty,limit,E.selected(x <> tx,y <> ty,limit,ok))
