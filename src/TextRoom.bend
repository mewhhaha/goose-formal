import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./Semantics.bend as S
import ./Wasm.bend as W

# A writer that appends several texts compares sums of their lengths with
# the free space, over and over. Here such a test is data, so one lemma
# settles all of them at once.
type Piece is Data:
  FixedText{data: List<&2,Nat>}
  GivenText{index: Nat}
  JoinedText{first: Piece, second: Piece}

type Size is Data:
  RoomExactly{count: Nat}
  # The length of one input text.
  RoomOf{index: Nat}
  RoomSum{left: Size, right: Size}
  RoomLeft{free: Size, used: Size}
  # The length of joined texts.
  RoomWhole{whole: Piece}

type Test is Data:
  RoomFits{need: Size, free: Size}
  RoomEqual{left: Size, right: Size}
  RoomBoth{first: Test, second: Test}

def text(texts: List<&2,List<&2,Nat>>, i: Nat) -> List<&2,Nat>:
  match texts i:
    case Nil{} _: Nil{}
    case xs <> _ 0n: xs
    case _ <> rest 1n+k: text(rest,k)

def piece(+texts: List<&2,List<&2,Nat>>, p: Piece) -> List<&2,Nat>:
  match p:
    case FixedText{xs}: xs
    case GivenText{i}: text(texts,i)
    case JoinedText{a,b}: S.concat(piece(texts,a),piece(texts,b))

def size(+texts: List<&2,List<&2,Nat>>, e: Size) -> Nat:
  match e:
    case RoomExactly{n}: n
    case RoomOf{i}: S.count(text(texts,i))
    case RoomSum{a,b}: Nat.add(size(texts,a),size(texts,b))
    case RoomLeft{a,b}: Nat.sub(size(texts,a),size(texts,b))
    case RoomWhole{p}: S.count(piece(texts,p))

def passes(+texts: List<&2,List<&2,Nat>>, t: Test) -> Bool:
  match t:
    case RoomFits{a,b}: Nat.is_le(size(texts,a),size(texts,b))
    case RoomEqual{a,b}: Nat.is_eq(size(texts,a),size(texts,b))
    case RoomBoth{s,t}: Bool.and(passes(texts,s),passes(texts,t))

# The same sum as how often one and each length occur in it.
def plus(xs: List<&2,Nat>, ys: List<&2,Nat>) -> List<&2,Nat>:
  match xs ys:
    case Nil{} ys: ys
    case x <> xs Nil{}: x <> xs
    case x <> xs y <> ys: Nat.add(x,y) <> plus(xs,ys)

def once(i: Nat) -> List<&2,Nat>:
  match i:
    case 0n: [1n]
    case 1n+k: 0n <> once(k)

def piece_terms(p: Piece) -> List<&2,Nat>:
  match p:
    case FixedText{xs}: [S.count(xs)]
    case GivenText{i}: once(1n+i)
    case JoinedText{a,b}: plus(piece_terms(a),piece_terms(b))

# What is left of the free space. This is only right if nothing is
# larger than what it is taken from, see settled.
def gap(ys: List<&2,Nat>, xs: List<&2,Nat>) -> List<&2,Nat>:
  match ys xs:
    case y <> ys x <> xs: Nat.sub(y,x) <> gap(ys,xs)
    case ys _: ys

def terms(e: Size) -> List<&2,Nat>:
  match e:
    case RoomExactly{n}: [n]
    case RoomOf{i}: once(1n+i)
    case RoomSum{a,b}: plus(terms(a),terms(b))
    case RoomLeft{a,b}: gap(terms(a),terms(b))
    case RoomWhole{p}: piece_terms(p)

def same(xs: List<&2,Nat>, ys: List<&2,Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> xs y <> ys: Bool.and(Nat.is_eq(x,y),same(xs,ys))
    case _ _: False{}

def within(+xs: List<&2,Nat>, +ys: List<&2,Nat>) -> Bool:
  same(plus(xs,gap(ys,xs)),ys)

def settled(e: Size) -> Bool:
  match e:
    case RoomSum{a,b}: Bool.and(settled(a),settled(b))
    case RoomLeft{+a,+b}: Bool.and(within(terms(b),terms(a)),Bool.and(settled(a),settled(b)))
    case _: True{}

# Decide a test for every length of the texts.
def holds(t: Test) -> Bool:
  match t:
    case RoomFits{+a,+b}: Bool.and(within(terms(a),terms(b)),Bool.and(settled(a),settled(b)))
    case RoomEqual{+a,+b}: Bool.and(same(terms(a),terms(b)),Bool.and(settled(a),settled(b)))
    case RoomBoth{s,t}: Bool.and(holds(s),holds(t))

def times(k: Nat, +w: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+i: Nat.add(w,times(i,w))

def weigh(xs: List<&2,Nat>, ws: List<&2,Nat>) -> Nat:
  match xs ws:
    case x <> xs w <> ws: Nat.add(times(x,w),weigh(xs,ws))
    case _ _: 0n

def lengths(texts: List<&2,List<&2,Nat>>) -> List<&2,Nat>:
  match texts:
    case Nil{}: Nil{}
    case xs <> rest: S.count(xs) <> lengths(rest)

def total(xs: List<&2,Nat>, texts: List<&2,List<&2,Nat>>) -> Nat:
  weigh(xs,1n <> lengths(texts))

# a + b + (c + d) == a + c + (b + d)
def crossed(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,c),Nat.add(b,d)),Nat.add(a,Nat.add(c,Nat.add(b,d))),B.associate(a,c,Nat.add(b,d))) :
    {Nat.add(Nat.add(a,b),Nat.add(c,d)) == _ : Nat}
  %B.associate(c,b,d) : {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(a,_) : Nat}
  %A.swap(b,c) : {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(a,Nat.add(_,d)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(b,c),d),Nat.add(b,Nat.add(c,d)),B.associate(b,c,d)) :
    {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(a,_) : Nat}
  B.associate(a,b,Nat.add(c,d))

def times_sum(+x: Nat, +y: Nat, +w: Nat) -> {times(Nat.add(x,y),w) == Nat.add(times(x,w),times(y,w)) : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Nat,times(Nat.add(i,y),w),Nat.add(times(i,w),times(y,w)),times_sum(i,y,w)) :
        {Nat.add(w,_) == Nat.add(Nat.add(w,times(i,w)),times(y,w)) : Nat}
      Equal.sym(Nat,Nat.add(Nat.add(w,times(i,w)),times(y,w)),Nat.add(w,Nat.add(times(i,w),times(y,w))),
        B.associate(w,times(i,w),times(y,w)))

def weigh_none(+ws: List<&2,Nat>) -> {weigh(Nil{},ws) == 0n : Nat}:
  match ws:
    case Nil{}: {==}
    case w <> rest: {==}

def weigh_plus(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +ws: List<&2,Nat>) ->
  {weigh(plus(xs,ys),ws) == Nat.add(weigh(xs,ws),weigh(ys,ws)) : Nat}:
  match xs ys ws:
    case Nil{} +ys +ws:
      %Equal.sym(Nat,weigh(Nil{},ws),0n,weigh_none(ws)) : {weigh(ys,ws) == Nat.add(_,weigh(ys,ws)) : Nat}
      {==}
    case +x <> +xs Nil{} +ws:
      +left = weigh(x <> xs,ws)
      %Equal.sym(Nat,weigh(Nil{},ws),0n,weigh_none(ws)) : {left == Nat.add(left,_) : Nat}
      Equal.sym(Nat,Nat.add(left,0n),left,A.right_zero(left))
    case x <> xs y <> ys Nil{}: {==}
    case +x <> +xs +y <> +ys +w <> +ws:
      +right = Nat.add(Nat.add(times(x,w),weigh(xs,ws)),Nat.add(times(y,w),weigh(ys,ws)))
      %Equal.sym(Nat,times(Nat.add(x,y),w),Nat.add(times(x,w),times(y,w)),times_sum(x,y,w)) :
        {Nat.add(_,weigh(plus(xs,ys),ws)) == right : Nat}
      %Equal.sym(Nat,weigh(plus(xs,ys),ws),Nat.add(weigh(xs,ws),weigh(ys,ws)),weigh_plus(xs,ys,ws)) :
        {Nat.add(Nat.add(times(x,w),times(y,w)),_) == right : Nat}
      crossed(times(x,w),times(y,w),weigh(xs,ws),weigh(ys,ws))

def times_one(k: Nat) -> {times(k,1n) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Nat,times(i,1n),i,times_one(i)) : {1n+_ == 1n+i : Nat}
      {==}

def once_weight(i: Nat, +texts: List<&2,List<&2,Nat>>) ->
  {weigh(once(i),lengths(texts)) == S.count(text(texts,i)) : Nat}:
  match i texts:
    case 0n Nil{}: {==}
    case 1n+k Nil{}: {==}
    case 0n +xs <> +rest:
      +n = S.count(xs)
      %Equal.sym(Nat,weigh(Nil{},lengths(rest)),0n,weigh_none(lengths(rest))) : {Nat.add(Nat.add(n,0n),_) == n : Nat}
      %Equal.sym(Nat,Nat.add(n,0n),n,A.right_zero(n)) : {Nat.add(_,0n) == n : Nat}
      A.right_zero(n)
    case 1n+k xs <> rest: once_weight(k,rest)

def exact(+n: Nat, +texts: List<&2,List<&2,Nat>>) -> {total([n],texts) == n : Nat}:
  %Equal.sym(Nat,weigh(Nil{},lengths(texts)),0n,weigh_none(lengths(texts))) : {Nat.add(times(n,1n),_) == n : Nat}
  %Equal.sym(Nat,times(n,1n),n,times_one(n)) : {Nat.add(_,0n) == n : Nat}
  A.right_zero(n)

def counted(xs: List<&2,Nat>, +ys: List<&2,Nat>) -> {S.count(S.concat(xs,ys)) == Nat.add(S.count(xs),S.count(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> +rest:
      %Equal.sym(Nat,S.count(S.concat(rest,ys)),Nat.add(S.count(rest),S.count(ys)),counted(rest,ys)) :
        {1n+_ == 1n+Nat.add(S.count(rest),S.count(ys)) : Nat}
      {==}

def piece_size(+p: Piece, +texts: List<&2,List<&2,Nat>>) -> {total(piece_terms(p),texts) == S.count(piece(texts,p)) : Nat}:
  match p:
    case FixedText{+xs}: exact(S.count(xs),texts)
    case GivenText{i}: once_weight(i,texts)
    case JoinedText{+a,+b}:
      +xs = piece(texts,a)
      +ys = piece(texts,b)
      %Equal.sym(Nat,S.count(S.concat(xs,ys)),Nat.add(S.count(xs),S.count(ys)),counted(xs,ys)) :
        {total(plus(piece_terms(a),piece_terms(b)),texts) == _ : Nat}
      %piece_size(a,texts) : {total(plus(piece_terms(a),piece_terms(b)),texts) == Nat.add(_,S.count(ys)) : Nat}
      %piece_size(b,texts) :
        {total(plus(piece_terms(a),piece_terms(b)),texts) == Nat.add(total(piece_terms(a),texts),_) : Nat}
      weigh_plus(piece_terms(a),piece_terms(b),1n <> lengths(texts))

def number(a: Nat, b: Nat, ok: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({0n == 1n+j : Nat},E.conflict(ok))
    case 1n+i 0n: Empty.absurd({1n+i == 0n : Nat},E.conflict(ok))
    case 1n+ +i 1n+ +j:
      %Equal.sym(Nat,i,j,number(i,j,ok)) : {1n+_ == 1n+j : Nat}
      {==}

def left(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def right(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({b == True{} : Bool},E.conflict(ok))

def matching(xs: List<&2,Nat>, ys: List<&2,Nat>, +ok: {same(xs,ys) == True{} : Bool}) -> {xs == ys : List<&2,Nat>}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} y <> ys: Empty.absurd({Nil{} == y <> ys : List<&2,Nat>},E.conflict(ok))
    case x <> xs Nil{}: Empty.absurd({x <> xs == Nil{} : List<&2,Nat>},E.conflict(ok))
    case +x <> +xs +y <> +ys:
      %number(x,y,left(Nat.is_eq(x,y),same(xs,ys),ok)) : {x <> xs == _ <> ys : List<&2,Nat>}
      %matching(xs,ys,right(Nat.is_eq(x,y),same(xs,ys),ok)) : {x <> xs == x <> _ : List<&2,Nat>}
      {==}

# The larger sum is the smaller one and what is left.
def parted(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +texts: List<&2,List<&2,Nat>>, ok: {within(xs,ys) == True{} : Bool}) ->
  {Nat.add(total(xs,texts),total(gap(ys,xs),texts)) == total(ys,texts) : Nat}:
  +more = gap(ys,xs)
  %matching(plus(xs,more),ys,ok) : {Nat.add(total(xs,texts),total(more,texts)) == total(_,texts) : Nat}
  %weigh_plus(xs,more,1n <> lengths(texts)) : {_ == total(plus(xs,more),texts) : Nat}
  {==}

def cancel(a: Nat, +k: Nat) -> {k == Nat.sub(Nat.add(a,k),a) : Nat}:
  match a k:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+i +k: cancel(i,k)

def measured(+e: Size, +texts: List<&2,List<&2,Nat>>, +ok: {settled(e) == True{} : Bool}) ->
  {total(terms(e),texts) == size(texts,e) : Nat}:
  match e:
    case RoomExactly{n}: exact(n,texts)
    case RoomOf{i}: once_weight(i,texts)
    case RoomWhole{p}: piece_size(p,texts)
    case RoomSum{+a,+b}:
      %measured(a,texts,left(settled(a),settled(b),ok)) :
        {total(plus(terms(a),terms(b)),texts) == Nat.add(_,size(texts,b)) : Nat}
      %measured(b,texts,right(settled(a),settled(b),ok)) :
        {total(plus(terms(a),terms(b)),texts) == Nat.add(total(terms(a),texts),_) : Nat}
      weigh_plus(terms(a),terms(b),1n <> lengths(texts))
    case RoomLeft{+a,+b}:
      +xs = terms(b)
      +ys = terms(a)
      +rest = total(gap(ys,xs),texts)
      +both = right(within(xs,ys),Bool.and(settled(a),settled(b)),ok)
      %measured(a,texts,left(settled(a),settled(b),both)) : {rest == Nat.sub(_,size(texts,b)) : Nat}
      %measured(b,texts,right(settled(a),settled(b),both)) : {rest == Nat.sub(total(ys,texts),_) : Nat}
      %parted(xs,ys,texts,left(within(xs,ys),Bool.and(settled(a),settled(b)),ok)) :
        {rest == Nat.sub(_,total(xs,texts)) : Nat}
      cancel(total(xs,texts),rest)

def enough(n: Nat, +k: Nat) -> {Nat.is_le(n,Nat.add(n,k)) == True{} : Bool}:
  match n k:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+i +k: enough(i,k)

def alike(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: alike(i)

def passing(t: Test, +texts: List<&2,List<&2,Nat>>, +ok: {holds(t) == True{} : Bool}) -> {passes(texts,t) == True{} : Bool}:
  match t:
    case RoomFits{+a,+b}:
      +xs = terms(a)
      +ys = terms(b)
      +sizes = Bool.and(settled(a),settled(b))
      +both = right(within(xs,ys),sizes,ok)
      %measured(a,texts,left(settled(a),settled(b),both)) : {Nat.is_le(_,size(texts,b)) == True{} : Bool}
      %measured(b,texts,right(settled(a),settled(b),both)) : {Nat.is_le(total(xs,texts),_) == True{} : Bool}
      %parted(xs,ys,texts,left(within(xs,ys),sizes,ok)) : {Nat.is_le(total(xs,texts),_) == True{} : Bool}
      enough(total(xs,texts),total(gap(ys,xs),texts))
    case RoomEqual{+a,+b}:
      +sizes = Bool.and(settled(a),settled(b))
      +both = right(same(terms(a),terms(b)),sizes,ok)
      %measured(a,texts,left(settled(a),settled(b),both)) : {Nat.is_eq(_,size(texts,b)) == True{} : Bool}
      %measured(b,texts,right(settled(a),settled(b),both)) : {Nat.is_eq(total(terms(a),texts),_) == True{} : Bool}
      %matching(terms(a),terms(b),left(same(terms(a),terms(b)),sizes,ok)) :
        {Nat.is_eq(total(terms(a),texts),total(_,texts)) == True{} : Bool}
      alike(total(terms(a),texts))
    case RoomBoth{+s,+t}:
      %Equal.sym(Bool,passes(texts,s),True{},passing(s,texts,left(holds(s),holds(t),ok))) :
        {Bool.and(_,passes(texts,t)) == True{} : Bool}
      passing(t,texts,right(holds(s),holds(t),ok))

def every(tests: List<&2,Test>) -> Bool:
  match tests:
    case Nil{}: True{}
    case t <> rest: Bool.and(holds(t),every(rest))

# The tests of a run in order. Every one that fails ends in a fault.
def checked(tests: List<&2,Test>, +texts: List<&2,List<&2,Nat>>, +end: S.Value) -> S.Value:
  match tests:
    case Nil{}: end
    case t <> rest: S.choose(S.bit(passes(texts,t)),checked(rest,texts,end),S.Fault{})

def guarded(tests: List<&2,Test>, +texts: List<&2,List<&2,Nat>>, +end: W.Ended) -> W.Ended:
  match tests:
    case Nil{}: end
    case t <> rest: Bool.pick(W.Ended,passes(texts,t),guarded(rest,texts,end),W.Ended{W.Unknown{},S.Fault{}})

def through(tests: List<&2,Test>, +texts: List<&2,List<&2,Nat>>, +end: S.Value, +ok: {every(tests) == True{} : Bool}) ->
  {checked(tests,texts,end) == end : S.Value}:
  match tests:
    case Nil{}: {==}
    case +t <> +rest:
      %Equal.sym(Bool,passes(texts,t),True{},passing(t,texts,left(holds(t),every(rest),ok))) :
        {S.choose(S.bit(_),checked(rest,texts,end),S.Fault{}) == end : S.Value}
      through(rest,texts,end,right(holds(t),every(rest),ok))

def reached(tests: List<&2,Test>, +texts: List<&2,List<&2,Nat>>, +end: W.Ended, +ok: {every(tests) == True{} : Bool}) ->
  {guarded(tests,texts,end) == end : W.Ended}:
  match tests:
    case Nil{}: {==}
    case +t <> +rest:
      %Equal.sym(Bool,passes(texts,t),True{},passing(t,texts,left(holds(t),every(rest),ok))) :
        {Bool.pick(W.Ended,_,guarded(rest,texts,end),W.Ended{W.Unknown{},S.Fault{}}) == end : W.Ended}
      reached(rest,texts,end,right(holds(t),every(rest),ok))
