import Base
import ./Bits.bend as B
import ./Complement.bend as C
import ./Groups.bend as F
import ./Leb.bend as D
import ./LebMachine.bend as H
import ./LebWrite.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as U
import ./SignedWrite.bend as J
import ./Sleb.bend as T
import ./Wasm.bend as W

# On the back edge the compiler reuses the condition's temporary
# for a pointer. All the previous writes still occur in the local map.
def registers(+k: H.Layout, ls: W.Locals, ptr: Nat, xs: List<&2,Nat>, +v: Nat,
              +i: Nat, done: Bool) -> W.Locals:
  +b = H.temporary(k)
  +c = H.counter(k)
  init : W.Locals = W.SetAt{1n+c,W.Wide{B.masked(64n,v,127n)},ls}
  div : W.Locals = W.SetAt{c,W.Wide{S.signed_shift(v,7n)},init}
  cond : W.Locals = W.SetAt{b,W.Flag{done},div}
  dest : W.Locals = W.SetAt{b,H.output(ptr,xs),cond}
  byte : W.Locals = W.SetAt{1n+b,W.Small{H.leading(v)},dest}
  used : W.Locals = W.SetAt{2n+b,W.Used{1n+i,10n},byte}
  amount : W.Locals = W.SetAt{1n+c,W.Long{1n},used}
  pool : W.Locals = W.SetAt{3n+b,W.Pool{},amount}
  base : W.Locals = W.SetAt{4n+b,W.Frontier{i,10n},pool}
  W.SetAt{5n+b,W.Frontier{Nat.add(i,1n),10n},base}

def end(xs: List<&2,Nat>, +ys: List<&2,Nat>, byte: Nat, +i: Nat) -> S.Value:
  +limit = Nat.add(i,1n)
  H.valid(i,limit,ys,H.returned(xs,S.append(ys,byte),1n+i,limit))

def next(n: Nat, k: H.Layout, ops: W.Code, ls: W.Locals, ptr: Nat, xs: List<&2,Nat>,
         +ys: List<&2,Nat>, byte: Nat, q: Nat, +i: Nat, m: Nat) -> S.Value:
  +limit = Nat.add(i,1n)
  H.valid(i,limit,ys,H.attempt(n,k,ops,ls,ptr,xs,S.append(ys,byte),q,1n+i,limit,m))

# The compiler uses if-result blocks to short circuit the two tests.
# The false arm of the last one sets the temporary to zero explicitly.
def gate(zero: Bool, clear: Bool, minus: Bool, +set: Bool,
         +yes: S.Value, no: S.Value, partial: S.Value) -> S.Value:
  +other = S.choose(S.bit(minus),S.choose(S.bit(Bool.not(set)),partial,yes),no)
  S.choose(S.bit(zero),S.choose(S.bit(clear),yes,other),other)

def test(+q: Nat, +lo: Nat, yes: S.Value, no: S.Value, partial: S.Value) -> S.Value:
  +sign = B.masked(64n,lo,64n)
  gate(Nat.is_eq(q,0n),Nat.is_eq(sign,0n),S.negative_equal(0n,q),Nat.is_ne(sign,0n),yes,no,partial)

def transition(+n: Nat, +k: H.Layout, +ops: W.Code, ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>,
               +ys: List<&2,Nat>, +v: Nat, +i: Nat, +m: Nat) -> S.Value:
  +base = H.seed(k,ls,ptr,xs,v)
  +lo = B.masked(64n,v,127n)
  +set = Nat.is_ne(B.masked(64n,lo,64n),0n)
  +q = S.signed_shift(v,7n)
  left = registers(k,base,ptr,xs,v,i,False{})
  right = registers(k,base,ptr,xs,v,i,set)
  test(q,lo,end(xs,ys,H.digit(v),i),
    next(n,k,ops,left,ptr,xs,ys,H.leading(v),q,i,m),
    next(n,k,ops,right,ptr,xs,ys,H.leading(v),q,i,m))

# Each range check branches twice, once for each excluded side.
def range(lower: Bool, upper: Bool, yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(lower)),no,S.choose(S.bit(upper),no,yes))

def paths(+v: Nat, a: S.Value, b: S.Value, c: S.Value) -> S.Value:
  rest = range(S.lower_bound(13n,v),Bool.not(Z.fits(13n,v)),b,c)
  range(S.lower_bound(6n,v),Cmp.is_ge(Z.compare(v,64n)),a,rest)

def one(xs: List<&2,Nat>, v: Nat) -> S.Value:
  S.Good{S.Buffer{xs,[H.digit(v)]}}

def two(xs: List<&2,Nat>, +v: Nat) -> S.Value:
  S.Good{S.Buffer{xs,[H.leading(v),H.digit(S.signed_shift(v,7n))]}}

def entry(k: H.Layout, ops: W.Code, ptr: Nat, +xs: List<&2,Nat>, +v: Nat, m: Nat, +fuel: Nat) -> S.Value:
  paths(v,one(xs,v),two(xs,v),H.section(k,ops,ptr,xs,v,m,fuel,fuel))

# Keep only the locals of the continuing branch. The induction
# hypothesis can be used once, whichever path actually ran.
def pick(+z: Bool, +clear: Bool, +minus: Bool, +set: Bool,
         +yes: S.Value, +no: S.Value, +partial: S.Value) ->
  {gate(z,clear,minus,set,yes,no,partial) ==
   S.choose(S.bit(Bool.or(Bool.and(z,clear),Bool.and(minus,set))),yes,
     S.choose(S.bit(minus),partial,no)) : S.Value}:
  match z clear minus set:
    case True{} True{} _ _:
      {==}
    case True{} False{} False{} _:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case False{} _ False{} _:
      {==}
    case False{} _ True{} True{}:
      {==}
    case False{} _ True{} False{}:
      {==}

def choose(+q: Nat, +lo: Nat, +yes: S.Value, +no: S.Value, +partial: S.Value) ->
  {test(q,lo,yes,no,partial) == S.choose(J.test(q,lo,0n),yes,
     S.choose(S.bit(S.negative_equal(0n,q)),partial,no)) : S.Value}:
  +m = B.masked(64n,lo,64n)
  +z = Nat.is_eq(q,0n)
  +a = S.negative_equal(0n,q)
  +b = Nat.is_ne(m,0n)
  %F.same(m) : {gate(z,_,a,b,yes,no,partial) ==
    S.choose(J.test(q,lo,0n),yes,S.choose(S.bit(a),partial,no)) : S.Value}
  pick(z,Bool.not(b),a,b,yes,no,partial)

def resume(+n: Nat, +k: H.Layout, +ops: W.Code, +left: W.Locals, +right: W.Locals,
           +ptr: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +byte: Nat, +q: Nat,
           +i: Nat, +m: Nat, +b: Bool) ->
  {S.choose(S.bit(b),next(n,k,ops,right,ptr,xs,ys,byte,q,i,m),next(n,k,ops,left,ptr,xs,ys,byte,q,i,m)) ==
    next(n,k,ops,Bool.pick(W.Locals,b,right,left),ptr,xs,ys,byte,q,i,m) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def saved(+k: H.Layout, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>, +v: Nat, +i: Nat) -> W.Locals:
  +base = H.seed(k,ls,ptr,xs,v)
  +lo = B.masked(64n,v,127n)
  +set = Nat.is_ne(B.masked(64n,lo,64n),0n)
  +a = S.negative_equal(0n,S.signed_shift(v,7n))
  Bool.pick(W.Locals,a,registers(k,base,ptr,xs,v,i,set),registers(k,base,ptr,xs,v,i,False{}))

def branch(n: Nat, k: H.Layout, ops: W.Code, ls: W.Locals, ptr: Nat, +xs: List<&2,Nat>,
           +ys: List<&2,Nat>, a: Nat, b: Nat, q: Nat, +i: Nat, m: Nat, done: S.Value) -> S.Value:
  S.choose(done,end(xs,ys,a,i),next(n,k,ops,ls,ptr,xs,ys,b,q,i,m))

def select(+n: Nat, +k: H.Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>,
           +ys: List<&2,Nat>, +v: Nat, +i: Nat, +m: Nat) ->
  {transition(n,k,ops,ls,ptr,xs,ys,v,i,m) ==
   branch(n,k,ops,saved(k,ls,ptr,xs,v,i),ptr,xs,ys,H.digit(v),H.leading(v),S.signed_shift(v,7n),i,m,
     J.test(S.signed_shift(v,7n),B.masked(64n,v,127n),0n)) : S.Value}:
  +base = H.seed(k,ls,ptr,xs,v)
  +lo = B.masked(64n,v,127n)
  +set = Nat.is_ne(B.masked(64n,lo,64n),0n)
  +q = S.signed_shift(v,7n)
  +a = S.negative_equal(0n,q)
  +b = H.leading(v)
  +left = registers(k,base,ptr,xs,v,i,False{})
  +right = registers(k,base,ptr,xs,v,i,set)
  +yes = end(xs,ys,H.digit(v),i)
  +no = next(n,k,ops,left,ptr,xs,ys,b,q,i,m)
  +partial = next(n,k,ops,right,ptr,xs,ys,b,q,i,m)
  %resume(n,k,ops,left,right,ptr,xs,ys,b,q,i,m,a) :
    {transition(n,k,ops,ls,ptr,xs,ys,v,i,m) == S.choose(J.test(q,lo,0n),yes,_) : S.Value}
  choose(q,lo,yes,no,partial)

# Reduction of the observed Wasm byte, arithmetic quotient and
# termination flag to one mathematical step of signed LEB128.
def plain(+s: Bool, +x: Nat) ->
  {H.digit(C.word(64n,s,x)) == C.word(7n,s,x) : Nat}:
  +v = C.word(64n,s,x)
  %C.lower(7n,57n,s,x) : {H.digit(v) == _ : Nat}
  H.plain(v)

def marked(+s: Bool, +x: Nat) ->
  {H.leading(C.word(64n,s,x)) == 128n+C.word(7n,s,x) : Nat}:
  +v = C.word(64n,s,x)
  %C.lower(7n,57n,s,x) : {H.leading(v) == 128n+_ : Nat}
  H.start_byte(v)

def terminal(+s: Bool, +x: Nat, valid: Z.Below(x,Z.weight(63n))) ->
  {J.test(C.word(64n,s,B.high(7n,x)),B.masked(64n,C.word(64n,s,x),127n),0n) ==
   S.bit(Nat.is_eq(B.high(6n,x),0n)) : S.Value}:
  +q = C.word(64n,s,B.high(7n,x))
  +lo = B.masked(64n,C.word(64n,s,x),127n)
  %J.comparison(q,lo,0n) : {_ == S.bit(Nat.is_eq(B.high(6n,x),0n)) : S.Value}
  J.decision(s,x,valid)

def normalize(+n: Nat, +k: H.Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>,
              +ys: List<&2,Nat>, +s: Bool, +x: Nat, +i: Nat, +m: Nat,
              valid: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n))) ->
  {transition(n,k,ops,ls,ptr,xs,ys,C.word(64n,s,x),i,m) ==
   branch(n,k,ops,saved(k,ls,ptr,xs,C.word(64n,s,x),i),ptr,xs,ys,
          C.word(7n,s,x),128n+C.word(7n,s,x),C.word(64n,s,B.high(7n,x)),i,m,S.bit(Nat.is_eq(B.high(6n,x),0n))) : S.Value}:
  (p,r) = valid
  +v = C.word(64n,s,x)
  +lo = B.masked(64n,v,127n)
  +q = C.word(64n,s,B.high(7n,x))
  +goal = transition(n,k,ops,ls,ptr,xs,ys,v,i,m)
  +after = saved(k,ls,ptr,xs,v,i)
  %terminal(s,x,p) :
    {goal == branch(n,k,ops,after,ptr,xs,ys,C.word(7n,s,x),128n+C.word(7n,s,x),q,i,m,_) : S.Value}
  %plain(s,x) :
    {goal == branch(n,k,ops,after,ptr,xs,ys,_,128n+C.word(7n,s,x),q,i,m,J.test(q,lo,0n)) : S.Value}
  %marked(s,x) :
    {goal == branch(n,k,ops,after,ptr,xs,ys,H.digit(v),_,q,i,m,J.test(q,lo,0n)) : S.Value}
  %J.arithmetic(s,x,r) :
    {goal == branch(n,k,ops,after,ptr,xs,ys,H.digit(v),H.leading(v),_,i,m,J.test(_,lo,0n)) : S.Value}
  select(n,k,ops,ls,ptr,xs,ys,v,i,m)

def stop(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +b: Nat,
         pass: {Nat.is_lt(S.count(ys),10n) == True{} : Bool}) ->
  {end(xs,ys,b,S.count(ys)) == S.Good{S.Buffer{xs,S.append(ys,b)}} : S.Value}:
  +i = S.count(ys)
  %H.current(xs,ys,b) : {end(xs,ys,b,i) == _ : S.Value}
  H.allowed(ys,H.returned(xs,S.append(ys,b),1n+i,Nat.add(i,1n)),pass)

def continue_loop(+n: Nat, +k: H.Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat,
                  +xs: List<&2,Nat>, +ys: List<&2,Nat>, +b: Nat, +q: Nat, +m: Nat,
                  pass: {Nat.is_lt(S.count(ys),10n) == True{} : Bool}) ->
  {next(n,k,ops,ls,ptr,xs,ys,b,q,S.count(ys),m) == H.run(n,k,ops,ls,ptr,xs,S.append(ys,b),q,m) : S.Value}:
  +i = S.count(ys)
  %H.restart(n,k,ops,ls,ptr,xs,ys,b,q,m) :
    {next(n,k,ops,ls,ptr,xs,ys,b,q,i,m) == _ : S.Value}
  H.allowed(ys,H.attempt(n,k,ops,ls,ptr,xs,S.append(ys,b),q,1n+i,Nat.add(i,1n),m),pass)

def advance_body(+n: Nat, +k: H.Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>,
                 +ys: List<&2,Nat>, +s: Bool, +x: Nat, +m: Nat, +d: Nat, eq: {B.high(6n,x) == d : Nat},
                 fit: T.Fits(1n+n,x), pass: {Nat.is_lt(S.count(ys),10n) == True{} : Bool},
                 room: H.Room(n,1n+S.count(ys)),
                 ih: T.Fits(n,B.high(7n,x)) -> H.Room(n,S.count(S.append(ys,128n+C.word(7n,s,x)))) ->
                   {H.run(n,k,ops,ls,ptr,xs,S.append(ys,128n+C.word(7n,s,x)),C.word(64n,s,B.high(7n,x)),m) ==
                    S.Good{S.Buffer{xs,S.concat(S.append(ys,128n+C.word(7n,s,x)),T.encode(n,s,B.high(7n,x)))}} : S.Value}) ->
  {branch(n,k,ops,ls,ptr,xs,ys,C.word(7n,s,x),128n+C.word(7n,s,x),C.word(64n,s,B.high(7n,x)),
          S.count(ys),m,S.bit(Nat.is_eq(d,0n))) ==
   S.Good{S.Buffer{xs,S.concat(ys,D.emit(C.word(7n,s,x),d,T.encode(n,s,B.high(7n,x))))}} : S.Value}:
  match d:
    case 0n:
      +lo = C.word(7n,s,x)
      %P.last(ys,lo) :
        {end(xs,ys,lo,S.count(ys)) == S.Good{S.Buffer{xs,_}} : S.Value}
      stop(xs,ys,lo,pass)
    case 1n+y:
      +y = y
      +lo = C.word(7n,s,x)
      +q = C.word(64n,s,B.high(7n,x))
      +bs = S.append(ys,128n+lo)
      +before = next(n,k,ops,ls,ptr,xs,ys,128n+lo,q,S.count(ys),m)
      +after = H.run(n,k,ops,ls,ptr,xs,bs,q,m)
      %P.more(ys,128n+lo,T.encode(n,s,B.high(7n,x))) :
        {before == S.Good{S.Buffer{xs,_}} : S.Value}
      %Equal.sym(S.Value,before,after,continue_loop(n,k,ops,ls,ptr,xs,ys,128n+lo,q,m,pass)) :
        {_ == S.Good{S.Buffer{xs,S.concat(bs,T.encode(n,s,B.high(7n,x)))}} : S.Value}
      ih(T.remaining(n,x,y,eq,fit),
        %Equal.sym(Nat,S.count(bs),1n+S.count(ys),H.length(ys,128n+lo)) : H.Room(n,_)
        room)

def advance(+n: Nat, +k: H.Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat,
            +xs: List<&2,Nat>, +ys: List<&2,Nat>, +s: Bool, +x: Nat, +m: Nat,
            valid: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n)), fit: T.Fits(1n+n,x),
            room: H.Room(1n+n,S.count(ys)),
            ih: @+next:W.Locals -> @+bs:List<&2,Nat> -> Z.Below(B.high(7n,x),Z.weight(63n)) ->
              T.Fits(n,B.high(7n,x)) -> H.Room(n,S.count(bs)) ->
              {H.run(n,k,ops,next,ptr,xs,bs,C.word(64n,s,B.high(7n,x)),m) ==
               S.Good{S.Buffer{xs,S.concat(bs,T.encode(n,s,B.high(7n,x)))}} : S.Value}) ->
  {transition(n,k,ops,ls,ptr,xs,ys,C.word(64n,s,x),S.count(ys),m) ==
   S.Good{S.Buffer{xs,S.concat(ys,T.encode(1n+n,s,x))}} : S.Value}:
  (p,r) = valid
  (pass,rest) = room
  +i = S.count(ys)
  +lo = C.word(7n,s,x)
  +v = C.word(64n,s,x)
  +q = C.word(64n,s,B.high(7n,x))
  +after = saved(k,ls,ptr,xs,v,i)
  +before = transition(n,k,ops,ls,ptr,xs,ys,v,i,m)
  +decision = branch(n,k,ops,after,ptr,xs,ys,lo,128n+lo,q,i,m,S.bit(Nat.is_eq(B.high(6n,x),0n)))
  +goal : S.Value = S.Good{S.Buffer{xs,S.concat(ys,T.encode(1n+n,s,x))}}
  Equal.trans(S.Value,before,decision,goal,
    normalize(n,k,ops,ls,ptr,xs,ys,s,x,i,m,C.twice(x,Z.weight(63n),p)),
    advance_body(n,k,ops,after,ptr,xs,ys,s,x,m,B.high(6n,x),{==},fit,pass,rest,
      f => h => ih(after,S.append(ys,128n+lo),U.decrease(56n,x,r),f,h)))

# Fold the two branches of each fast path back into the Goose test.
def between(+lower: Bool, +upper: Bool, +yes: S.Value, +no: S.Value) ->
  {range(lower,upper,yes,no) ==
   S.choose(S.binary(S.And{},S.Exact{},S.bit(lower),S.bit(Bool.not(upper))),yes,no) : S.Value}:
  match lower upper:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def small(+v: Nat, +yes: S.Value, +no: S.Value) ->
  {range(S.lower_bound(6n,v),Cmp.is_ge(Z.compare(v,64n)),yes,no) ==
   S.choose(J.predicate(6n,v,J.small(v)),yes,no) : S.Value}:
  +c = Z.compare(v,64n)
  +a = S.lower_bound(6n,v)
  %Z.reverse(c) :
    {range(a,Cmp.is_ge(c),yes,no) == S.choose(S.binary(S.And{},S.Exact{},S.bit(a),S.bit(_)),yes,no) : S.Value}
  between(a,Cmp.is_ge(c),yes,no)

def medium(+lower: Bool, +upper: Bool, +yes: S.Value, +no: S.Value) ->
  {range(lower,Bool.not(upper),yes,no) ==
   S.choose(S.binary(S.And{},S.Exact{},S.bit(lower),S.bit(upper)),yes,no) : S.Value}:
  match upper:
    case True{}:
      between(lower,False{},yes,no)
    case False{}:
      between(lower,True{},yes,no)

def ordered(+v: Nat, +a: S.Value, +b: S.Value, +c: S.Value) ->
  {paths(v,a,b,c) == J.paths(6n,13n,v,a,b,c) : S.Value}:
  %medium(S.lower_bound(13n,v),Z.fits(13n,v),b,c) :
    {paths(v,a,b,c) == S.choose(J.predicate(6n,v,J.small(v)),a,_) : S.Value}
  small(v,a,range(S.lower_bound(13n,v),Bool.not(Z.fits(13n,v)),b,c))

def first(+xs: List<&2,Nat>, +s: Bool, +x: Nat) ->
  {one(xs,C.word(64n,s,x)) == S.Good{S.Buffer{xs,[C.word(7n,s,x)]}} : S.Value}:
  %plain(s,x) : {one(xs,C.word(64n,s,x)) == S.Good{S.Buffer{xs,[_]}} : S.Value}
  {==}

def second(+xs: List<&2,Nat>, +s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {two(xs,C.word(64n,s,x)) == S.Good{S.Buffer{xs,[128n+C.word(7n,s,x),C.word(7n,s,B.high(7n,x))]}} : S.Value}:
  +v = C.word(64n,s,x)
  %marked(s,x) : {two(xs,v) == S.Good{S.Buffer{xs,[_,C.word(7n,s,B.high(7n,x))]}} : S.Value}
  %plain(s,B.high(7n,x)) : {two(xs,v) == S.Good{S.Buffer{xs,[H.leading(v),_]}} : S.Value}
  %J.arithmetic(s,x,fit) : {two(xs,v) == S.Good{S.Buffer{xs,[H.leading(v),H.digit(_)]}} : S.Value}
  {==}

def fast(+xs: List<&2,Nat>, +s: Bool, +x: Nat, +slow: S.Value,
         valid: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n)),
         ok: {slow == S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}) ->
  {paths(C.word(64n,s,x),one(xs,C.word(64n,s,x)),two(xs,C.word(64n,s,x)),slow) ==
   S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}:
  (p,q) = valid
  +v = C.word(64n,s,x)
  +a = one(xs,v)
  +b = two(xs,v)
  +mid = J.paths(6n,13n,v,a,b,slow)
  +end = P.branches(B.high(6n,x),B.high(13n,x),a,b,slow)
  %Equal.sym(S.Value,paths(v,a,b,slow),mid,ordered(v,a,b,slow)) :
    {_ == S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}
  %Equal.sym(S.Value,mid,end,J.split(s,x,a,b,slow,C.twice(x,Z.weight(63n),p))) :
    {_ == S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}
  J.choose(xs,s,x,a,b,slow,first(xs,s,x),second(xs,s,x,q),ok)
