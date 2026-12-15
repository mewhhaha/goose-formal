import Base
import ./Bounds.bend as A
import ./ByteScan.bend as E
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V

# Keep signed ID checks distinct from the unsigned table load.
type Ref is Data:
  At{neg: Bool, past: Bool, inside: Bool, row: List<&2,Nat>}

def load(+rows: List<&2,List<&2,Nat>>, +id: Nat) -> Ref:
  At{Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id)}

def neg(t: Ref) -> Bool:
  match t:
    case At{n,p,i,r}:
      n

def past(t: Ref) -> Bool:
  match t:
    case At{n,p,i,r}:
      p

def inside(t: Ref) -> Bool:
  match t:
    case At{n,p,i,r}:
      i

def row(t: Ref) -> List<&2,Nat>:
  match t:
    case At{n,p,i,r}:
      r

def missing(+t: Ref) -> Bool:
  Bool.or(neg(t),past(t))

def valid(size: Nat, +t: Ref) -> Bool:
  Bool.or(missing(t),Bool.and(inside(t),T.fits(row(t),size)))

def part(data: List<&2,Nat>, +t: Ref) -> V.Range:
  Bool.pick(V.Range,missing(t),X.absent(),X.part(data,row(t)))

def key(t: Ref) -> Nat:
  S.cell(row(t),3n)

def kind(t: Ref) -> Nat:
  S.cell(row(t),7n)

def both(a: Bool, b: Bool, c: Bool, d: Bool) -> Bool:
  Bool.and(Bool.and(Bool.and(a,b),c),d)

def coded(+a: Ref, +b: Ref) -> Bool:
  both(Nat.is_eq(kind(a),1n),Nat.is_eq(kind(b),1n),Cmp.is_gt(Z.compare32(key(a),0n)),Cmp.is_gt(Z.compare32(key(b),0n)))

def shortcut(+a: Ref, +b: Ref) -> Bool:
  Bool.pick(Bool,Bool.or(missing(a),missing(b)),False{},coded(a,b))

def bytes(+data: List<&2,Nat>, a: Ref, b: Ref) -> Bool:
  V.same(part(data,a),part(data,b))

def answer(eq: Bool, +data: List<&2,Nat>, +a: Ref, +b: Ref) -> Bool:
  Bool.pick(Bool,eq,True{},Bool.pick(Bool,shortcut(a,b),Nat.is_eq(key(a),key(b)),bytes(data,a,b)))

def safe(eq: Bool, +size: Nat, +a: Ref, +b: Ref) -> Bool:
  Bool.or(eq,Bool.or(shortcut(a,b),Bool.and(valid(size,a),valid(size,b))))

def result(+eq: Bool, +data: List<&2,Nat>, +a: Ref, +b: Ref) -> S.Value:
  S.within(safe(eq,S.count(data),a,b),S.bit(answer(eq,data,a,b)))

def same(data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) -> S.Value:
  result(Nat.is_eq(i,j),data,load(rows,i),load(rows,j))

def token(+t: Ref) -> S.Value:
  X.row(inside(t),row(t))

def text(+data: List<&2,Nat>, +t: Ref) -> S.Value:
  S.choose(T.logic(neg(t),past(t)),S.view(Nil{}),T.read(data,row(t),inside(t)))

def take(data: List<&2,Nat>, t: Ref) -> S.Value:
  X.take(data,token(t))

def logical(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def flag(x: S.Value, y: S.Value, w: S.Value, z: S.Value) -> S.Value:
  logical(logical(logical(S.binary(S.Eq{},S.Exact{},x,S.word(1n)),S.binary(S.Eq{},S.Exact{},y,S.word(1n))),
    S.binary(S.SignedGt32{},S.Exact{},w,S.word(0n))),S.binary(S.SignedGt32{},S.Exact{},z,S.word(0n)))

def guard(+x: S.Value, +y: S.Value) -> S.Value:
  flag(S.member(x,7n),S.member(y,7n),S.member(x,3n),S.member(y,3n))

def fixed(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.member(x,3n),S.member(y,3n))

def test(+a: Ref, +b: Ref) -> S.Value:
  S.binary(S.Or{},S.Exact{},
    S.binary(S.Or{},S.Exact{},T.logic(neg(a),past(a)),S.bit(neg(b))),S.bit(past(b)))

def choose(eq: Bool, +a: Ref, +b: Ref, absent: S.Value, present: S.Value) -> S.Value:
  +x = token(a)
  +y = token(b)
  S.choose(S.bit(eq),S.bit(True{}),S.choose(test(a,b),absent,
    S.seq(x,S.seq(y,S.choose(guard(x,y),fixed(x,y),present)))))

def plain(eq: Bool, +data: List<&2,Nat>, +a: Ref, +b: Ref) -> S.Value:
  choose(eq,a,b,E.plain(text(data,a),text(data,b)),E.plain(take(data,a),take(data,b)))

def input(+data: List<&2,Nat>, +t: Ref) -> E.Input(text(data,t)):
  match t:
    case At{True{},p,i,r}:
      Unit{}
    case At{False{},True{},i,r}:
      Unit{}
    case At{False{},False{},i,r}:
      match i:
        case True{}:
          X.argument(data,True{},r)
        case False{}:
          Unit{}

def replace(+eq: Bool, +data: List<&2,Nat>, +a: Ref, +b: Ref, +absent: S.Value, +present: S.Value,
            lhs: {absent == E.plain(text(data,a),text(data,b)) : S.Value},
            rhs: {present == E.plain(take(data,a),take(data,b)) : S.Value}) ->
  {choose(eq,a,b,absent,present) == plain(eq,data,a,b) : S.Value}:
  %Equal.sym(S.Value,absent,E.plain(text(data,a),text(data,b)),lhs) :
    {choose(eq,a,b,_,present) == plain(eq,data,a,b) : S.Value}
  %Equal.sym(S.Value,present,E.plain(take(data,a),take(data,b)),rhs) :
    {choose(eq,a,b,E.plain(text(data,a),text(data,b)),_) == plain(eq,data,a,b) : S.Value}
  {==}

# A nonnegative signed index below the signed length also passes
# the unsigned bounds check used to read the token.
def Ready(+t: Ref) -> Type:
  A.Truth(Bool.not(missing(t))) -> {inside(t) == True{} : Bool}

def hopeless(neg: Bool, ok: A.Truth(Bool.not(Bool.or(neg,True{})))) -> Empty:
  match neg:
    case True{}:
      match ok:
    case False{}:
      match ok:

def less(neg: Bool, order: Cmp, ok: A.Truth(Bool.not(Bool.or(neg,Cmp.is_ge(order))))) ->
  {Cmp.is_lt(order) == True{} : Bool}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool},hopeless(neg,ok))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool},hopeless(neg,ok))

def live(+sx: Bool, sy: Bool, +i: Nat, +n: Nat,
         ok: A.Truth(Bool.not(Bool.or(Cmp.is_lt(Z.order(sx,False{},i,0n)),Cmp.is_ge(Z.order(sx,sy,i,n)))))) ->
  {Nat.is_lt(i,n) == True{} : Bool}:
  match sx sy:
    case True{} _:
      match ok:
    case False{} True{}:
      Empty.absurd({Nat.is_lt(i,n) == True{} : Bool},hopeless(Cmp.is_lt(Nat.cmp(i,0n)),ok))
    case False{} False{}:
      less(Cmp.is_lt(Nat.cmp(i,0n)),Nat.cmp(i,n),ok)

def ready(+rows: List<&2,List<&2,Nat>>, +id: Nat) -> Ready(load(rows,id)):
  p => live(Z.high(63n,id),Z.high(63n,S.rows(rows)),id,S.rows(rows),p)

def folded(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
  {logical(logical(logical(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)) == S.bit(both(a,b,c,d)) : S.Value}:
  match a b c:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def view(+data: List<&2,Nat>, +t: Ref) ->
  {text(data,t) == S.within(valid(S.count(data),t),V.view(part(data,t))) : S.Value}:
  match t:
    case At{True{},p,i,r}:
      {==}
    case At{False{},True{},i,r}:
      {==}
    case At{False{},False{},i,r}:
      T.selected(data,r,i)

def fit(+data: List<&2,Nat>, +t: Ref, ok: A.Truth(valid(S.count(data),t))) -> V.Valid(part(data,t)):
  match t:
    case At{True{},p,i,r}:
      Unit{}
    case At{False{},True{},i,r}:
      Unit{}
    case At{False{},False{},False{},r}:
      match ok:
    case At{False{},False{},True{},r}:
      X.valid(data,r,ok)

def pair(+x: Bool, +y: Bool, +a: V.Range, +b: V.Range,
         lhs: A.Truth(x) -> V.Valid(a), rhs: A.Truth(y) -> V.Valid(b)) ->
  {E.plain(S.within(x,V.view(a)),S.within(y,V.view(b))) ==
   S.within(Bool.and(x,y),S.bit(V.same(a,b))) : S.Value}:
  match x y:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      V.compare(a,b,lhs(Unit{}),rhs(Unit{}))

def compare(+data: List<&2,Nat>, +a: Ref, +b: Ref) ->
  {E.plain(text(data,a),text(data,b)) ==
   S.within(Bool.and(valid(S.count(data),a),valid(S.count(data),b)),S.bit(bytes(data,a,b))) : S.Value}:
  +x = valid(S.count(data),a)
  +y = valid(S.count(data),b)
  +u = part(data,a)
  +v = part(data,b)
  %Equal.sym(S.Value,text(data,a),S.within(x,V.view(u)),view(data,a)) :
    {E.plain(_,text(data,b)) == S.within(Bool.and(x,y),S.bit(bytes(data,a,b))) : S.Value}
  %Equal.sym(S.Value,text(data,b),S.within(y,V.view(v)),view(data,b)) :
    {E.plain(S.within(x,V.view(u)),_) == S.within(Bool.and(x,y),S.bit(bytes(data,a,b))) : S.Value}
  pair(x,y,u,v,p => fit(data,a,p),p => fit(data,b,p))

def meaning(+data: List<&2,Nat>, +a: Ref, +b: Ref) -> S.Value:
  S.choose(S.bit(shortcut(a,b)),S.bit(Nat.is_eq(key(a),key(b))),E.plain(text(data,a),text(data,b)))

def existing(+data: List<&2,Nat>, +i: Bool, +j: Bool, +r: List<&2,Nat>, +s: List<&2,Nat>,
             lhs: {i == True{} : Bool}, rhs: {j == True{} : Bool}) ->
  {plain(False{},data,At{False{},False{},i,r},At{False{},False{},j,s}) ==
   meaning(data,At{False{},False{},i,r},At{False{},False{},j,s}) : S.Value}:
  +a : Ref = At{False{},False{},True{},r}
  +b : Ref = At{False{},False{},True{},s}
  %Equal.sym(Bool,i,True{},lhs) :
    {plain(False{},data,At{False{},False{},_,r},At{False{},False{},j,s}) ==
     meaning(data,At{False{},False{},_,r},At{False{},False{},j,s}) : S.Value}
  %Equal.sym(Bool,j,True{},rhs) :
    {plain(False{},data,a,At{False{},False{},_,s}) == meaning(data,a,At{False{},False{},_,s}) : S.Value}
  %folded(Nat.is_eq(kind(a),1n),Nat.is_eq(kind(b),1n),Cmp.is_gt(Z.compare32(key(a),0n)),Cmp.is_gt(Z.compare32(key(b),0n))) :
    {plain(False{},data,a,b) == S.choose(_,S.bit(Nat.is_eq(key(a),key(b))),E.plain(text(data,a),text(data,b))) : S.Value}
  {==}

def branch(+data: List<&2,Nat>, +a: Ref, +b: Ref, lhs: Ready(a), rhs: Ready(b)) ->
  {plain(False{},data,a,b) == meaning(data,a,b) : S.Value}:
  match a b:
    case At{True{},p,i,r} _:
      {==}
    case At{False{},True{},i,r} _:
      {==}
    case At{False{},False{},i,r} At{True{},q,j,s}:
      {==}
    case At{False{},False{},i,r} At{False{},True{},j,s}:
      {==}
    case At{False{},False{},i,r} At{False{},False{},j,s}:
      existing(data,i,j,r,s,lhs(Unit{}),rhs(Unit{}))

def decide(+use_key: Bool, +code: Bool, +ok: Bool, +word: Bool, +cmp: S.Value,
           proof: {cmp == S.within(ok,S.bit(word)) : S.Value}) ->
  {S.choose(S.bit(use_key),S.bit(code),cmp) ==
   S.within(Bool.or(use_key,ok),S.bit(Bool.pick(Bool,use_key,code,word))) : S.Value}:
  match use_key:
    case True{}:
      {==}
    case False{}:
      proof

def reduced(+eq: Bool, +data: List<&2,Nat>, +a: Ref, +b: Ref, lhs: Ready(a), rhs: Ready(b)) ->
  {plain(eq,data,a,b) == result(eq,data,a,b) : S.Value}:
  match eq:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(S.Value,plain(False{},data,a,b),meaning(data,a,b),branch(data,a,b,lhs,rhs)) :
        {_ == result(False{},data,a,b) : S.Value}
      decide(shortcut(a,b),Nat.is_eq(key(a),key(b)),Bool.and(valid(S.count(data),a),valid(S.count(data),b)),
        bytes(data,a,b),E.plain(text(data,a),text(data,b)),compare(data,a,b))

# Evaluation of the source contract. A shortcut skips both span
# checks. Otherwise each present token must have an ordered span.
def checks(size: Nat, +t: Ref) -> S.Value:
  T.contract(neg(t),past(t),inside(t),row(t),size)

def observed(+t: Ref, which: Nat) -> S.Value:
  S.within(inside(t),S.word(S.cell(row(t),which)))

def eligible(+a: Ref, +b: Ref) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},T.logic(neg(a),past(a)),T.logic(neg(b),past(b))),S.bit(False{}),
    flag(observed(a,7n),observed(b,7n),observed(a,3n),observed(b,3n)))

def contract(eq: Bool, +size: Nat, +a: Ref, +b: Ref) -> S.Value:
  S.choose(S.bit(eq),S.bit(True{}),S.choose(eligible(a,b),S.bit(True{}),logical(checks(size,a),checks(size,b))))

def conjunction(+x: Bool, +y: Bool) ->
  {logical(S.bit(x),S.bit(y)) == S.bit(Bool.and(x,y)) : S.Value}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def one(+size: Nat, +t: Ref, ready: Ready(t)) ->
  {checks(size,t) == S.bit(valid(size,t)) : S.Value}:
  match t:
    case At{True{},p,i,r}:
      {==}
    case At{False{},True{},i,r}:
      {==}
    case At{False{},False{},+i,+r}:
      %Equal.sym(Bool,i,True{},ready(Unit{})) :
        {checks(size,At{False{},False{},_,r}) == S.bit(valid(size,At{False{},False{},_,r})) : S.Value}
      conjunction(Nat.is_le(T.start(r),T.stop(r)),Nat.is_le(T.stop(r),size))

def shortcut_test(+a: Ref, +b: Ref, lhs: Ready(a), rhs: Ready(b)) ->
  {eligible(a,b) == S.bit(shortcut(a,b)) : S.Value}:
  match a b:
    case At{True{},p,i,r} _:
      {==}
    case At{False{},True{},i,r} _:
      {==}
    case At{False{},False{},i,r} At{True{},q,j,s}:
      {==}
    case At{False{},False{},i,r} At{False{},True{},j,s}:
      {==}
    case At{False{},False{},+i,+r} At{False{},False{},+j,+s}:
      %Equal.sym(Bool,i,True{},lhs(Unit{})) :
        {eligible(At{False{},False{},_,r},At{False{},False{},j,s}) ==
         S.bit(shortcut(At{False{},False{},_,r},At{False{},False{},j,s})) : S.Value}
      %Equal.sym(Bool,j,True{},rhs(Unit{})) :
        {eligible(At{False{},False{},True{},r},At{False{},False{},_,s}) ==
         S.bit(shortcut(At{False{},False{},True{},r},At{False{},False{},_,s})) : S.Value}
      folded(Nat.is_eq(S.cell(r,7n),1n),Nat.is_eq(S.cell(s,7n),1n),
        Cmp.is_gt(Z.compare32(S.cell(r,3n),0n)),Cmp.is_gt(Z.compare32(S.cell(s,3n),0n)))

def combine(+eq: Bool, +fast: Bool, +x: Bool, +y: Bool) ->
  {S.choose(S.bit(eq),S.bit(True{}),S.choose(S.bit(fast),S.bit(True{}),logical(S.bit(x),S.bit(y)))) ==
   S.bit(Bool.or(eq,Bool.or(fast,Bool.and(x,y)))) : S.Value}:
  match eq fast:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      conjunction(x,y)

def condition(+eq: Bool, +size: Nat, +a: Ref, +b: Ref, lhs: Ready(a), rhs: Ready(b),
              check: {eligible(a,b) == S.bit(shortcut(a,b)) : S.Value}) ->
  {contract(eq,size,a,b) == S.bit(safe(eq,size,a,b)) : S.Value}:
  +x = valid(size,a)
  +y = valid(size,b)
  +fast = shortcut(a,b)
  %Equal.sym(S.Value,eligible(a,b),S.bit(fast),check) :
    {S.choose(S.bit(eq),S.bit(True{}),S.choose(_,S.bit(True{}),logical(checks(size,a),checks(size,b)))) ==
     S.bit(safe(eq,size,a,b)) : S.Value}
  %Equal.sym(S.Value,checks(size,a),S.bit(x),one(size,a,lhs)) :
    {S.choose(S.bit(eq),S.bit(True{}),S.choose(S.bit(fast),S.bit(True{}),logical(_,checks(size,b)))) ==
     S.bit(safe(eq,size,a,b)) : S.Value}
  %Equal.sym(S.Value,checks(size,b),S.bit(y),one(size,b,rhs)) :
    {S.choose(S.bit(eq),S.bit(True{}),S.choose(S.bit(fast),S.bit(True{}),logical(S.bit(x),_))) ==
     S.bit(safe(eq,size,a,b)) : S.Value}
  combine(eq,fast,x,y)

def total(+ok: Bool, +answer: Bool, allowed: {S.bit(ok) == S.bit(True{}) : S.Value}) ->
  {S.predicate(S.within(ok,S.bit(answer))) == Some{answer} : Maybe<&2,Bool>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({None{} == Some{answer} : Maybe<&2,Bool>},T.yes(S.bit(False{}),allowed))

def required(+ok: Bool, +answer: Bool, done: R.HasAnswer(S.predicate(S.within(ok,S.bit(answer))))) ->
  {S.bit(ok) == S.bit(True{}) : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      match done:

# An explicit property of the producer of this table. It constrains
# only the pairs for which both positive keys will be consulted.
def Interned(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>) -> Type:
  @+i:Nat -> @+j:Nat -> A.Truth(shortcut(load(rows,i),load(rows,j))) ->
    {Nat.is_eq(key(load(rows,i)),key(load(rows,j))) == bytes(data,load(rows,i),load(rows,j)) : Bool}

def reflexive(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
              ok: A.Truth(Nat.is_eq(i,j))) ->
  {bytes(data,load(rows,i),load(rows,j)) == True{} : Bool}:
  %Q.identical(i,j,ok) : {bytes(data,load(rows,i),load(rows,_)) == True{} : Bool}
  Q.same(V.content(part(data,load(rows,i))))

def agree(+eq: Bool, +fast: Bool, +x: Bool, +y: Bool, +ids: Bool, +word: Bool,
          left: A.Truth(x), right: A.Truth(y),
          self: A.Truth(eq) -> {word == True{} : Bool},
          keys: A.Truth(fast) -> {ids == word : Bool}) ->
  {S.predicate(S.within(Bool.or(eq,Bool.or(fast,Bool.and(x,y))),
    S.bit(Bool.pick(Bool,eq,True{},Bool.pick(Bool,fast,ids,word))))) == Some{word} : Maybe<&2,Bool>}:
  match eq fast x y:
    case True{} _ _ _:
      %self(Unit{}) : {Some{_} == Some{word} : Maybe<&2,Bool>}
      {==}
    case False{} True{} _ _:
      %keys(Unit{}) : {Some{ids} == Some{_} : Maybe<&2,Bool>}
      {==}
    case False{} False{} False{} _:
      match left:
    case False{} False{} True{} False{}:
      match right:
    case False{} False{} True{} True{}:
      {==}

# Appending to the backing text can make previously invalid offsets
# readable. Only transport observations that were already defined.
def old_byte(+xs: List<&2,Nat>, extra: List<&2,Nat>, +j: Nat,
             inside: {Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {V.nth(S.concat(xs,extra),j) == V.nth(xs,j) : Nat}:
  match xs j:
    case Nil{} 0n:
      Empty.absurd({V.nth(extra,0n) == 0n : Nat},%Equal.sym(Bool,False{},True{},inside) : A.Truth(_) Unit{})
    case Nil{} 1n+i:
      Empty.absurd({V.nth(extra,1n+i) == 0n : Nat},%Equal.sym(Bool,False{},True{},inside) : A.Truth(_) Unit{})
    case h <> t 0n:
      {==}
    case h <> t 1n+i:
      old_byte(t,extra,i,inside)

def extend_range(a: V.Range, extra: List<&2,Nat>) -> V.Range:
  match a:
    case V.Part{lo,n,xs}:
      V.Part{lo,n,S.concat(xs,extra)}

def earlier(+a: V.Range, +extra: List<&2,Nat>, +j: Nat, valid: {Nat.is_lt(V.address(a,j),S.count(V.data(a))) == True{} : Bool}) ->
  {V.byte(extend_range(a,extra),j) == V.byte(a,j) : Nat}:
  match a:
    case V.Part{lo,n,xs}:
      old_byte(xs,extra,Nat.add(lo,j),valid)

def step(+k: Nat, +i: Nat, +a: V.Range, +extra: List<&2,Nat>, facts: V.Read(k,i,a),
         tail: V.Live(k,1n+i,a) -> {V.bytes(k,1n+i,extend_range(a,extra)) == V.bytes(k,1n+i,a) : List<&2,Nat>}) ->
  {V.bytes(1n+k,i,extend_range(a,extra)) == V.bytes(1n+k,i,a) : List<&2,Nat>}:
  (test,bound,value,rest) = facts
  +b = extend_range(a,extra)
  %earlier(a,extra,i,bound) :
    {V.byte(b,i) <> V.bytes(k,1n+i,b) == _ <> V.bytes(k,1n+i,a) : List<&2,Nat>}
  %tail(rest) : {V.byte(b,i) <> V.bytes(k,1n+i,b) == V.byte(b,i) <> _ : List<&2,Nat>}
  {==}

def unchanged(+n: Nat, +i: Nat, +a: V.Range, +extra: List<&2,Nat>, valid: V.Live(n,i,a)) ->
  {V.bytes(n,i,extend_range(a,extra)) == V.bytes(n,i,a) : List<&2,Nat>}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      step(k,i,a,extra,V.read(k,i,a,valid),unchanged(k,1n+i,a,extra))

def spelling_stable(+data: List<&2,Nat>, +extra: List<&2,Nat>, +t: Ref, ok: A.Truth(valid(S.count(data),t))) ->
  {V.content(part(S.concat(data,extra),t)) == V.content(part(data,t)) : List<&2,Nat>}:
  match t:
    case At{True{},p,i,r}:
      {==}
    case At{False{},True{},i,r}:
      {==}
    case At{False{},False{},False{},r}:
      match ok:
    case At{False{},False{},True{},r}:
      +a = X.part(data,r)
      unchanged(V.size(a),0n,a,extra,({==},X.valid(data,r,ok)))

def upper(n: Nat, xs: List<&2,Nat>, extra: List<&2,Nat>, ok: A.Truth(Nat.is_le(n,S.count(xs)))) ->
  A.Truth(Nat.is_le(n,S.count(S.concat(xs,extra)))):
  match n xs:
    case 0n Nil{}:
      match extra:
        case Nil{}:
          Unit{}
        case h <> t:
          Unit{}
    case 0n h <> tail:
      Unit{}
    case 1n+i Nil{}:
      match ok:
    case 1n+i h <> tail:
      upper(i,tail,extra,ok)

def permitted(lo: Bool, +hi: Nat, +xs: List<&2,Nat>, +extra: List<&2,Nat>,
              ok: A.Truth(Bool.and(lo,Nat.is_le(hi,S.count(xs))))) ->
  A.Truth(Bool.and(lo,Nat.is_le(hi,S.count(S.concat(xs,extra))))):
  match lo:
    case False{}:
      match ok:
    case True{}:
      upper(hi,xs,extra,ok)

def still_valid(+data: List<&2,Nat>, +extra: List<&2,Nat>, +t: Ref, ok: A.Truth(valid(S.count(data),t))) ->
  A.Truth(valid(S.count(S.concat(data,extra)),t)):
  match t:
    case At{True{},p,i,r}:
      Unit{}
    case At{False{},True{},i,r}:
      Unit{}
    case At{False{},False{},False{},r}:
      match ok:
    case At{False{},False{},True{},r}:
      permitted(Nat.is_le(T.start(r),T.stop(r)),T.stop(r),data,extra,ok)

def same_bytes(+data: List<&2,Nat>, +extra: List<&2,Nat>, +a: Ref, +b: Ref,
               left: A.Truth(valid(S.count(data),a)), right: A.Truth(valid(S.count(data),b))) ->
  {bytes(S.concat(data,extra),a,b) == bytes(data,a,b) : Bool}:
  +new = S.concat(data,extra)
  %spelling_stable(data,extra,a,left) :
    {bytes(new,a,b) == Q.equal(_,V.content(part(data,b))) : Bool}
  %spelling_stable(data,extra,b,right) :
    {bytes(new,a,b) == Q.equal(V.content(part(new,a)),_) : Bool}
  {==}

def readable(x: Bool, y: Bool, +old: Bool, +new: Bool, left: A.Truth(x), right: A.Truth(y),
             agree: {new == old : Bool}) ->
  {S.within(Bool.and(x,y),S.bit(new)) == S.bit(old) : S.Value}:
  match x y:
    case False{} _:
      match left:
    case True{} False{}:
      match right:
    case True{} True{}:
      %agree : {S.bit(new) == S.bit(_) : S.Value}
      {==}

def compared(+eq: Bool, +fast: Bool, +ids: Bool, +x: Bool, +y: Bool, +u: Bool, +v: Bool, +old: Bool, +new: Bool,
             left: A.Truth(x) -> A.Truth(u), right: A.Truth(y) -> A.Truth(v),
             words: A.Truth(x) -> A.Truth(y) -> {new == old : Bool},
             done: R.HasAnswer(S.predicate(S.within(Bool.or(eq,Bool.or(fast,Bool.and(x,y))),
               S.bit(Bool.pick(Bool,eq,True{},Bool.pick(Bool,fast,ids,old))))))) ->
  {S.within(Bool.or(eq,Bool.or(fast,Bool.and(u,v))),S.bit(Bool.pick(Bool,eq,True{},Bool.pick(Bool,fast,ids,new)))) ==
   S.within(Bool.or(eq,Bool.or(fast,Bool.and(x,y))),S.bit(Bool.pick(Bool,eq,True{},Bool.pick(Bool,fast,ids,old)))) : S.Value}:
  match eq fast x y:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} False{} _:
      match done:
    case False{} False{} True{} False{}:
      match done:
    case False{} False{} True{} True{}:
      readable(u,v,old,new,left(Unit{}),right(Unit{}),words(Unit{})(Unit{}))

law extended:
  for +data: List<&2,Nat>
  for +extra: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for done: R.HasAnswer(S.predicate(same(data,rows,i,j)))
  {same(S.concat(data,extra),rows,i,j) == same(data,rows,i,j) : S.Value}

def extended(data,extra,rows,i,j,done):
  +data = data
  +extra = extra
  +rows = rows
  +i = i
  +j = j
  +a = load(rows,i)
  +b = load(rows,j)
  +new = S.concat(data,extra)
  compared(Nat.is_eq(i,j),shortcut(a,b),Nat.is_eq(key(a),key(b)),
    valid(S.count(data),a),valid(S.count(data),b),valid(S.count(new),a),valid(S.count(new),b),
    bytes(data,a,b),bytes(new,a,b),still_valid(data,extra,a),still_valid(data,extra,b),same_bytes(data,extra,a,b),done)
