import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./MaskPacking.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeLaw.bend as L
import ./SpongeRun.bend as R
import ./SpongeTail.bend as E
import ./SpongeText.bend as T
import ./Wasm.bend as W

def limit(+xs: List<&2,Nat>) -> Nat:
  S.difference(64n,S.count(xs),8n)

# The bytes left after the last full block.
def rest(+ys: List<&2,Nat>, +s: T.Sponge) -> T.Sponge:
  match ys:
    case Nil{}: s
    case x <> more: T.feed(s,T.little(x <> more))

def finish(+ys: List<&2,Nat>, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +o: L.From(at,xs,ys),
           +clear: L.Clear(63n,S.count(xs)), +room: E.Room(0n,ys)) ->
  {R.finish(1n+S.count(xs),S.Exact{},xs,s,at) == S.Good{T.record(rest(ys,s))} : S.Value}:
  match ys:
    case Nil{}:
      %Equal.sym(Cmp,Z.compare(at,S.count(xs)),Nat.cmp(at,Nat.add(at,0n)),E.order(at,xs,Nil{},o,clear)) :
        {S.choose(S.bit(Cmp.is_lt(_)),R.tail(1n+S.count(xs),S.Exact{},xs,s,at,0n,0n),S.Good{T.record(s)}) == S.Good{T.record(s)} : S.Value}
      %Equal.sym(Bool,Cmp.is_lt(Nat.cmp(at,Nat.add(at,0n))),False{},L.equal(at)) :
        {S.choose(S.bit(_),R.tail(1n+S.count(xs),S.Exact{},xs,s,at,0n,0n),S.Good{T.record(s)}) == S.Good{T.record(s)} : S.Value}
      {==}
    case +x <> +more:
      +out : S.Value = S.Good{T.record(T.feed(s,T.little(x <> more)))}
      %Equal.sym(Bool,Cmp.is_lt(Z.compare(at,S.count(xs))),True{},E.more(at,xs,x,more,o,clear)) :
        {S.choose(S.bit(_),R.tail(1n+S.count(xs),S.Exact{},xs,s,at,0n,0n),S.Good{T.record(s)}) == out : S.Value}
      %Equal.sym(Nat,S.count(xs),Nat.add(at,S.count(x <> more)),L.total(at,xs,x <> more,o)) :
        {R.tail(1n+_,S.Exact{},xs,s,at,0n,0n) == out : S.Value}
      %A.swap(S.count(x <> more),at) : {R.tail(1n+_,S.Exact{},xs,s,at,0n,0n) == out : S.Value}
      E.tail(x <> more,0n,0n,{==},at,xs,s,at,0n,o,clear,room)

def Blocks(+ys: List<&2,Nat>, +extra: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +end: Nat) -> Type:
  {R.blocks(1n+Nat.add(S.count(ys),extra),1n+S.count(xs),S.Exact{},xs,end,s,at) == S.Good{T.record(T.blocks(ys,s))} : S.Value}

def trip(+n: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +end: Nat, +more: Bool, +fits: Bool, +word: Nat, +to: Nat, +stop: S.Value) -> S.Value:
  S.choose(S.bit(more),R.every(xs,at,S.choose(S.bit(fits),R.blocks(n,1n+S.count(xs),S.Exact{},xs,end,T.feed(s,word),to),S.Fault{})),stop)

# Fewer than eight bytes are left.
def final(+ys: List<&2,Nat>, +c: Nat, +extra: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +o: L.From(at,xs,ys),
          +clear: L.Clear(63n,S.count(xs)), +sum: {Nat.add(S.count(ys),1n+c) == 8n : Nat}, +few: {Nat.is_lt(c,8n) == True{} : Bool},
          +room: E.Room(0n,ys), +n: Nat, +end: Nat, +same: {limit(xs) == end : Nat}) ->
  {R.blocks(1n+n,1n+S.count(xs),S.Exact{},xs,end,s,at) == S.Good{T.record(rest(ys,s))} : S.Value}:
  +out : S.Value = S.Good{T.record(rest(ys,s))}
  +stop = R.finish(1n+S.count(xs),S.Exact{},xs,s,at)
  +to = S.sum(64n,at,8n)
  +fits = S.safe(S.Plus{},63n,at,8n)
  %Equal.sym(Bool,Cmp.is_le(Z.compare(at,end)),False{},
      %same : {Cmp.is_le(Z.compare(at,_)) == False{} : Bool}
      E.last(S.count(ys),c,at,S.count(xs),L.total(at,xs,ys,o),sum,few,clear)) :
    {trip(n,xs,s,at,end,_,fits,R.block(xs,at),to,stop) == out : S.Value}
  finish(ys,xs,s,at,o,clear,room)

def again(+k: Nat, +a: Nat) -> {B.digits(k,B.low(k,a)) == B.digits(k,a) : List<&2,Bool>}:
  +xs = B.digits(k,a)
  %B.size(k,a) : {B.digits(_,B.value(xs)) == xs : List<&2,Bool>}
  M.digits_value(xs)

def seedless(k: Nat, +x: Nat) -> {B.union(B.digits(k,0n),B.digits(k,x)) == B.digits(k,x) : List<&2,Bool>}:
  match k:
    case 0n: {==}
    case 1n+j:
      %seedless(j,B.half(x)) : {B.odd(x) <> B.union(B.digits(j,0n),B.digits(j,B.half(x))) == B.odd(x) <> _ : List<&2,Bool>}
      {==}

# The first byte of a word needs no combination with the empty word.
def seeded(+k: Nat, +a: Nat, +y: Nat) ->
  {B.word_or(k,B.value(B.union(B.digits(k,0n),B.digits(k,B.low(k,a)))),y) == B.word_or(k,a,y) : Nat}:
  +to = B.word_or(k,a,y)
  %Equal.sym(List<&2,Bool>,B.digits(k,B.low(k,a)),B.digits(k,a),again(k,a)) :
    {B.word_or(k,B.value(B.union(B.digits(k,0n),_)),y) == to : Nat}
  %Equal.sym(List<&2,Bool>,B.union(B.digits(k,0n),B.digits(k,a)),B.digits(k,a),seedless(k,a)) :
    {B.word_or(k,B.value(_),y) == to : Nat}
  %Equal.sym(Nat,B.word_or(k,B.low(k,a),y),B.value(B.union(B.digits(k,B.low(k,a)),B.digits(k,y))),B.word_or_bits(k,B.low(k,a),y)) :
    {_ == to : Nat}
  %Equal.sym(List<&2,Bool>,B.digits(k,B.low(k,a)),B.digits(k,a),again(k,a)) :
    {B.value(B.union(_,B.digits(k,y))) == to : Nat}
  %Equal.sym(Nat,to,B.value(B.union(B.digits(k,a),B.digits(k,y))),B.word_or_bits(k,a,y)) :
    {B.value(B.union(B.digits(k,a),B.digits(k,y))) == _ : Nat}
  {==}

def above(+w: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat) -> Nat:
  R.place(56n,R.place(48n,R.place(40n,R.place(32n,R.place(24n,R.place(16n,w,c),d),e),f),g),h)

def ordered(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat) ->
  {T.little([a,b,c,d,e,f,g,h]) == R.eight(a,b,c,d,e,f,g,h) : Nat}:
  +y = B.low(64n,B.shift(8n,b))
  %seeded(64n,a,y) : {T.little([a,b,c,d,e,f,g,h]) == above(_,c,d,e,f,g,h) : Nat}
  {==}

def eighth(q: Nat, +e: Nat) -> {Nat.add(q,8n+e) == 8n+Nat.add(q,e) : Nat}:
  match q:
    case 0n: {==}
    case 1n+j:
      %eighth(j,e) : {1n+Nat.add(j,8n+e) == 1n+_ : Nat}
      {==}

def seventh(q: Nat, +e: Nat) -> {Nat.add(q,7n+e) == 7n+Nat.add(q,e) : Nat}:
  match q:
    case 0n: {==}
    case 1n+j:
      %seventh(j,e) : {1n+Nat.add(j,7n+e) == 1n+_ : Nat}
      {==}

def nil(n: Nat) -> {n == Nat.add(n,0n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      %nil(k) : {1n+k == 1n+_ : Nat}
      {==}

def undo(+w: Nat, +m: Nat) -> {S.difference(w,8n+m,8n) == m : Nat}:
  match m:
    case 0n: {==}
    case 1n+k: {==}

def reach(at: Nat, +q: Nat) -> {Nat.add(Nat.add(at,8n),q) == Nat.add(at,8n+q) : Nat}:
  match at:
    case 0n: {==}
    case 1n+i:
      %reach(i,q) : {1n+Nat.add(Nat.add(i,8n),q) == 1n+_ : Nat}
      {==}

# The limit is the cursor plus the bytes after this block.
def enough(+at: Nat, +q: Nat, +xs: List<&2,Nat>, +end: Nat, +all: {S.count(xs) == Nat.add(at,8n+q) : Nat},
           +long: L.Clear(63n,Nat.add(at,8n+q)), +same: {limit(xs) == end : Nat}) ->
  {Cmp.is_le(Z.compare(at,end)) == True{} : Bool}:
  +m = Nat.add(at,q)
  +whole : L.Clear(63n,Nat.add(m,8n)) = %A.swap(8n,m) : L.Clear(63n,_) %eighth(at,q) : L.Clear(63n,_) long
  %same : {Cmp.is_le(Z.compare(at,_)) == True{} : Bool}
  %Equal.sym(Nat,S.count(xs),Nat.add(at,8n+q),all) : {Cmp.is_le(Z.compare(at,S.difference(64n,_,8n))) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(at,8n+q),8n+m,eighth(at,q)) : {Cmp.is_le(Z.compare(at,S.difference(64n,_,8n))) == True{} : Bool}
  %Equal.sym(Nat,S.difference(64n,8n+m,8n),m,undo(64n,m)) : {Cmp.is_le(Z.compare(at,_)) == True{} : Bool}
  +sum : L.Clear(63n,m) = L.part(63n,m,8n,whole)
  %Equal.sym(Cmp,Z.compare(at,m),Nat.cmp(at,m),L.plain(at,m,L.part(63n,at,q,sum),sum)) : {Cmp.is_le(_) == True{} : Bool}
  L.below(at,q)

def first(-X: Data, -Y: Data, -Z: Data, p: X & Y & Z) -> X:
  match p:
    case (x,y,z): x

def second(-X: Data, -Y: Data, -Z: Data, p: X & Y & Z) -> Y:
  match p:
    case (x,y,z): y

def third(-X: Data, -Y: Data, -Z: Data, p: X & Y & Z) -> Z:
  match p:
    case (x,y,z): z

def every(+at: Nat, +xs: List<&2,Nat>, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat, +ys: List<&2,Nat>, +yes: S.Value, +o: L.From(at,xs,a <> b <> c <> d <> e <> f <> g <> h <> ys)) ->
  {R.every(xs,at,yes) == yes : S.Value}:
  first({R.every(xs,at,yes) == yes : S.Value},{R.block(xs,at) == R.eight(a,b,c,d,e,f,g,h) : Nat},L.From(Nat.add(at,8n),xs,ys),
    L.window(at,xs,a,b,c,d,e,f,g,h,ys,yes,o))

def loaded(+at: Nat, +xs: List<&2,Nat>, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat, +ys: List<&2,Nat>, +o: L.From(at,xs,a <> b <> c <> d <> e <> f <> g <> h <> ys)) ->
  {R.block(xs,at) == R.eight(a,b,c,d,e,f,g,h) : Nat}:
  second({R.every(xs,at,S.Fault{}) == S.Fault{} : S.Value},{R.block(xs,at) == R.eight(a,b,c,d,e,f,g,h) : Nat},L.From(Nat.add(at,8n),xs,ys),
    L.window(at,xs,a,b,c,d,e,f,g,h,ys,S.Fault{},o))

def after(+at: Nat, +xs: List<&2,Nat>, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat, +ys: List<&2,Nat>, +o: L.From(at,xs,a <> b <> c <> d <> e <> f <> g <> h <> ys)) ->
  L.From(Nat.add(at,8n),xs,ys):
  third({R.every(xs,at,S.Fault{}) == S.Fault{} : S.Value},{R.block(xs,at) == R.eight(a,b,c,d,e,f,g,h) : Nat},L.From(Nat.add(at,8n),xs,ys),
    L.window(at,xs,a,b,c,d,e,f,g,h,ys,S.Fault{},o))

# One full block, then the rest of the bytes.
def step(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat, +ys: List<&2,Nat>, +extra: Nat, +xs: List<&2,Nat>,
         +s: T.Sponge, +at: Nat, +end: Nat, +o: L.From(at,xs,a <> b <> c <> d <> e <> f <> g <> h <> ys),
         +clear: L.Clear(63n,S.count(xs)), +same: {limit(xs) == end : Nat},
         next: Blocks(ys,7n+extra,xs,T.feed(s,T.little([a,b,c,d,e,f,g,h])),Nat.add(at,8n),end)) ->
  Blocks(a <> b <> c <> d <> e <> f <> g <> h <> ys,extra,xs,s,at,end):
  +q = S.count(ys)
  +word = T.little([a,b,c,d,e,f,g,h])
  +n : Nat = 8n+Nat.add(q,extra)
  +stop = R.finish(1n+S.count(xs),S.Exact{},xs,s,at)
  +fits = S.safe(S.Plus{},63n,at,8n)
  +to = S.sum(64n,at,8n)
  +out : S.Value = S.Good{T.record(T.blocks(ys,T.feed(s,word)))}
  +all : {S.count(xs) == Nat.add(at,8n+q) : Nat} = L.total(at,xs,a <> b <> c <> d <> e <> f <> g <> h <> ys,o)
  +long : L.Clear(63n,Nat.add(at,8n+q)) = %all : L.Clear(63n,_) clear
  +near : L.Clear(63n,Nat.add(at,8n)) = L.part(63n,Nat.add(at,8n),q,
    %Equal.sym(Nat,Nat.add(Nat.add(at,8n),q),Nat.add(at,8n+q),reach(at,q)) : L.Clear(63n,_) long)
  +inner = S.choose(S.bit(fits),R.blocks(n,1n+S.count(xs),S.Exact{},xs,end,T.feed(s,R.block(xs,at)),to),S.Fault{})
  %Equal.sym(Bool,Cmp.is_le(Z.compare(at,end)),True{},enough(at,q,xs,end,all,long,same)) :
    {trip(n,xs,s,at,end,_,fits,R.block(xs,at),to,stop) == out : S.Value}
  %Equal.sym(S.Value,R.every(xs,at,inner),inner,every(at,xs,a,b,c,d,e,f,g,h,ys,inner,o)) : {_ == out : S.Value}
  %Equal.sym(Bool,fits,True{},E.safe(at,8n,near)) :
    {S.choose(S.bit(_),R.blocks(n,1n+S.count(xs),S.Exact{},xs,end,T.feed(s,R.block(xs,at)),to),S.Fault{}) == out : S.Value}
  %Equal.sym(Nat,R.block(xs,at),R.eight(a,b,c,d,e,f,g,h),loaded(at,xs,a,b,c,d,e,f,g,h,ys,o)) :
    {R.blocks(n,1n+S.count(xs),S.Exact{},xs,end,T.feed(s,_),to) == out : S.Value}
  %ordered(a,b,c,d,e,f,g,h) : {R.blocks(n,1n+S.count(xs),S.Exact{},xs,end,T.feed(s,_),to) == out : S.Value}
  %Equal.sym(Nat,to,Nat.add(at,8n),E.sum(at,8n,near)) : {R.blocks(n,1n+S.count(xs),S.Exact{},xs,end,T.feed(s,word),_) == out : S.Value}
  %seventh(q,extra) : {R.blocks(1n+_,1n+S.count(xs),S.Exact{},xs,end,T.feed(s,word),Nat.add(at,8n)) == out : S.Value}
  next

def walk(+ys: List<&2,Nat>, +extra: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +end: Nat, +o: L.From(at,xs,ys),
         +clear: L.Clear(63n,S.count(xs)), +same: {limit(xs) == end : Nat}) -> Blocks(ys,extra,xs,s,at,end):
  match ys:
    case +a <> +b <> +c <> +d <> +e <> +f <> +g <> +h <> +rest:
      step(a,b,c,d,e,f,g,h,rest,extra,xs,s,at,end,o,clear,same,
        walk(rest,7n+extra,xs,T.feed(s,T.little([a,b,c,d,e,f,g,h])),Nat.add(at,8n),end,after(at,xs,a,b,c,d,e,f,g,h,rest,o),clear,same))
    case Nil{}: final([],7n,extra,xs,s,at,o,clear,{==},{==},{==},0n+extra,end,same)
    case +a <> Nil{}: final([a],6n,extra,xs,s,at,o,clear,{==},{==},{==},1n+extra,end,same)
    case +a <> +b <> Nil{}: final([a,b],5n,extra,xs,s,at,o,clear,{==},{==},{==},2n+extra,end,same)
    case +a <> +b <> +c <> Nil{}: final([a,b,c],4n,extra,xs,s,at,o,clear,{==},{==},{==},3n+extra,end,same)
    case +a <> +b <> +c <> +d <> Nil{}: final([a,b,c,d],3n,extra,xs,s,at,o,clear,{==},{==},{==},4n+extra,end,same)
    case +a <> +b <> +c <> +d <> +e <> Nil{}: final([a,b,c,d,e],2n,extra,xs,s,at,o,clear,{==},{==},{==},5n+extra,end,same)
    case +a <> +b <> +c <> +d <> +e <> +f <> Nil{}: final([a,b,c,d,e,f],1n,extra,xs,s,at,o,clear,{==},{==},{==},6n+extra,end,same)
    case +a <> +b <> +c <> +d <> +e <> +f <> +g <> Nil{}: final([a,b,c,d,e,f,g],0n,extra,xs,s,at,o,clear,{==},{==},{==},7n+extra,end,same)

# The loops from the start of the text.
def whole(+xs: List<&2,Nat>, +s: T.Sponge, +clear: L.Clear(63n,S.count(xs)), +room: {R.room(S.Exact{},S.count(xs)) == True{} : Bool}) ->
  {R.whole(1n+S.count(xs),S.Exact{},xs,s) == S.Good{T.record(T.bytes(xs,s))} : S.Value}:
  +n = S.count(xs)
  +t = T.feed(s,n)
  +end = S.difference(64n,n,8n)
  +out : S.Value = S.Good{T.record(T.bytes(xs,s))}
  %Equal.sym(Bool,R.room(S.Exact{},n),True{},room) :
    {S.choose(S.bit(_),R.blocks(1n+n,1n+S.count(xs),S.Exact{},xs,end,t,0n),S.Fault{}) == out : S.Value}
  %Equal.sym(Nat,n,Nat.add(n,0n),nil(n)) : {R.blocks(1n+_,1n+S.count(xs),S.Exact{},xs,end,t,0n) == out : S.Value}
  walk(xs,0n,xs,t,0n,end,{==},clear,{==})

# A text whose length has no sign bit leaves room to subtract a block.
def space(+k: Nat, +n: Nat, +clear: L.Clear(k,n), +block: L.Clear(k,8n)) -> {S.safe(S.Minus{},k,n,8n) == True{} : Bool}:
  match n:
    case 0n: 
      +test = S.test(S.Minus{},k,S.rank(k,0n),S.rank(k,8n))
      %Equal.sym(Bool,Z.high(k,0n),False{},clear) :
        {Bool.or(Bool.not(Bool.or(_,Z.high(k,8n))),test) == True{} : Bool}
      %Equal.sym(Bool,Z.high(k,8n),False{},block) : {Bool.or(Bool.not(_),test) == True{} : Bool}
      {==}
    case 1n+i:
      +test = S.test(S.Minus{},k,S.rank(k,1n+i),S.rank(k,8n))
      %Equal.sym(Bool,Z.high(k,1n+i),False{},clear) :
        {Bool.or(Bool.not(Bool.or(_,Z.high(k,8n))),test) == True{} : Bool}
      %Equal.sym(Bool,Z.high(k,8n),False{},block) : {Bool.or(Bool.not(_),test) == True{} : Bool}
      {==}
