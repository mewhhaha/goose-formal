import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Residue.bend as Residue
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeLaw.bend as L
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./Wasm.bend as W

# Every checked trip of the two loops follows the text.
def exact() -> S.Policy:
  S.Exact{}

def inside(+at: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +o: L.From(at,xs,ys), +clear: L.Clear(63n,S.count(xs))) ->
  L.Clear(63n,Nat.add(at,S.count(ys))):
  %L.total(at,xs,ys,o) : L.Clear(63n,_)
  clear

# The unsigned form of the test for more bytes.
def order(+at: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +o: L.From(at,xs,ys), +clear: L.Clear(63n,S.count(xs))) ->
  {Z.compare(at,S.count(xs)) == Nat.cmp(at,Nat.add(at,S.count(ys))) : Cmp}:
  %L.total(at,xs,ys,o) : {Z.compare(at,S.count(xs)) == Nat.cmp(at,_) : Cmp}
  L.plain(at,S.count(xs),L.part(63n,at,S.count(ys),inside(at,xs,ys,o,clear)),clear)

def Room(+j: Nat, +ys: List<&2,Nat>) -> Data:
  {Nat.is_le(Nat.add(j,S.count(ys)),8n) == True{} : Bool}

def shorter(+j: Nat, +x: Nat, +rest: List<&2,Nat>, +room: Room(j,x <> rest)) -> Room(1n+j,rest):
  %A.right_succ(j,S.count(rest)) : {Nat.is_le(_,8n) == True{} : Bool}
  room

def few(+j: Nat, +r: Nat, room: {Nat.is_lt(Nat.add(j,r),8n) == True{} : Bool}) -> {Nat.is_lt(j,8n) == True{} : Bool}:
  Residue.smaller(j,8n,L.left(j,r,8n,Residue.below(Nat.add(j,r),8n,%Equal.sym(Bool,Nat.is_lt(Nat.add(j,r),8n),True{},room) : A.Truth(_) Unit{})))

def strict(+n: Nat, room: {Nat.is_le(1n+n,8n) == True{} : Bool}) -> {Nat.is_lt(n,8n) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_lt(n,8n),Nat.is_le(n,7n),Z.closed(n,7n)) : {_ == True{} : Bool}
  room

def Tail(+ys: List<&2,Nat>, +shift: Nat, +extra: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +word: Nat) -> Type:
  {R.tail(1n+Nat.add(S.count(ys),extra),S.Exact{},xs,s,at,word,shift) ==
    S.Good{T.record(T.feed(s,T.gather(ys,shift,word)))} : S.Value}

def trip(+n: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +word: Nat, +shift: Nat, +more: Bool, +held: Bool, +fits: Bool,
         +byte: Nat, +low: Nat, +next: Nat, +after: Nat) -> S.Value:
  S.choose(S.bit(more),S.choose(S.bit(held),S.choose(S.bit(fits),
    R.tail(n,S.Exact{},xs,s,after,R.place(low,word,byte),next),S.Fault{}),S.Fault{}),S.Good{T.record(T.feed(s,word))})

def former(-P: Type, -Q: Type, both: P & Q) -> P:
  (a,b) = both
  a

def latter(-P: Type, -Q: Type, both: P & Q) -> Q:
  (a,b) = both
  b

def Read(+at: Nat, +xs: List<&2,Nat>, +x: Nat, +rest: List<&2,Nat>) -> Type:
  {W.byte(xs,at) == x : Nat} & L.From(Nat.add(at,1n),xs,rest)

def held(+at: Nat, +xs: List<&2,Nat>, +x: Nat, +rest: List<&2,Nat>, +o: L.From(at,xs,x <> rest)) -> {R.held(xs,at) == True{} : Bool}:
  former({R.held(xs,at) == True{} : Bool},Read(at,xs,x,rest),L.one(at,xs,x,rest,o))

def read(+at: Nat, +xs: List<&2,Nat>, +x: Nat, +rest: List<&2,Nat>, +o: L.From(at,xs,x <> rest)) -> Read(at,xs,x,rest):
  latter({R.held(xs,at) == True{} : Bool},Read(at,xs,x,rest),L.one(at,xs,x,rest,o))

def byte(+at: Nat, +xs: List<&2,Nat>, +x: Nat, +rest: List<&2,Nat>, +o: L.From(at,xs,x <> rest)) -> {W.byte(xs,at) == x : Nat}:
  former({W.byte(xs,at) == x : Nat},L.From(Nat.add(at,1n),xs,rest),read(at,xs,x,rest,o))

def moved(+at: Nat, +xs: List<&2,Nat>, +x: Nat, +rest: List<&2,Nat>, +o: L.From(at,xs,x <> rest)) -> L.From(Nat.add(at,1n),xs,rest):
  latter({W.byte(xs,at) == x : Nat},L.From(Nat.add(at,1n),xs,rest),read(at,xs,x,rest,o))

# The position after the next bytes is still below the sign bit.
def ahead(+at: Nat, +by: Nat, +xs: List<&2,Nat>, +rest: List<&2,Nat>, +o: L.From(Nat.add(at,by),xs,rest),
          +clear: L.Clear(63n,S.count(xs))) -> L.Clear(63n,Nat.add(at,by)):
  L.part(63n,Nat.add(at,by),S.count(rest),inside(Nat.add(at,by),xs,rest,o,clear))

def safe(+at: Nat, +by: Nat, +clear: L.Clear(63n,Nat.add(at,by))) -> {S.safe(S.Plus{},63n,at,by) == True{} : Bool}:
  former({S.safe(S.Plus{},63n,at,by) == True{} : Bool},{S.sum(64n,at,by) == Nat.add(at,by) : Nat},L.advance(at,by,clear))

def sum(+at: Nat, +by: Nat, +clear: L.Clear(63n,Nat.add(at,by))) -> {S.sum(64n,at,by) == Nat.add(at,by) : Nat}:
  latter({S.safe(S.Plus{},63n,at,by) == True{} : Bool},{S.sum(64n,at,by) == Nat.add(at,by) : Nat},L.advance(at,by,clear))

# Keep the shift open. Only its two properties are used.
def At(+j: Nat, +shift: Nat) -> Data:
  {L.bits(j) == shift : Nat}

def low(+j: Nat, +shift: Nat, +link: At(j,shift), +few: {Nat.is_lt(j,8n) == True{} : Bool}) -> {B.low(6n,shift) == shift : Nat}:
  %link : {B.low(6n,_) == _ : Nat}
  former({B.low(6n,L.bits(j)) == L.bits(j) : Nat},{S.sum(64n,L.bits(j),8n) == 8n+L.bits(j) : Nat},L.slot(j,few))

def raised(+j: Nat, +shift: Nat, +link: At(j,shift), +few: {Nat.is_lt(j,8n) == True{} : Bool}) -> {S.sum(64n,shift,8n) == 8n+shift : Nat}:
  %link : {S.sum(64n,_,8n) == 8n+_ : Nat}
  latter({B.low(6n,L.bits(j)) == L.bits(j) : Nat},{S.sum(64n,L.bits(j),8n) == 8n+L.bits(j) : Nat},L.slot(j,few))

def linked(+j: Nat, +shift: Nat, +link: At(j,shift), +few: {Nat.is_lt(j,8n) == True{} : Bool}) -> At(1n+j,S.sum(64n,shift,8n)):
  %Equal.sym(Nat,S.sum(64n,shift,8n),8n+shift,raised(j,shift,link,few)) : {8n+L.bits(j) == _ : Nat}
  %link : {8n+L.bits(j) == 8n+_ : Nat}
  {==}

def more(+at: Nat, +xs: List<&2,Nat>, +x: Nat, +rest: List<&2,Nat>, +o: L.From(at,xs,x <> rest), +clear: L.Clear(63n,S.count(xs))) ->
  {Cmp.is_lt(Z.compare(at,S.count(xs))) == True{} : Bool}:
  %Equal.sym(Cmp,Z.compare(at,S.count(xs)),Nat.cmp(at,Nat.add(at,1n+S.count(rest))),order(at,xs,x <> rest,o,clear)) :
    {Cmp.is_lt(_) == True{} : Bool}
  L.under(at,S.count(rest))

def tail(ys: List<&2,Nat>, +j: Nat, +shift: Nat, +link: At(j,shift), +extra: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +word: Nat,
         +o: L.From(at,xs,ys), +clear: L.Clear(63n,S.count(xs)), +room: Room(j,ys)) -> Tail(ys,shift,extra,xs,s,at,word):
  match ys:
    case Nil{}:
      +more = Cmp.is_lt(Z.compare(at,S.count(xs)))
      +out : S.Value = S.Good{T.record(T.feed(s,word))}
      %Equal.sym(Cmp,Z.compare(at,S.count(xs)),Nat.cmp(at,Nat.add(at,0n)),order(at,xs,Nil{},o,clear)) :
        {trip(extra,xs,s,at,word,shift,Cmp.is_lt(_),R.held(xs,at),S.safe(S.Plus{},63n,at,1n),W.byte(xs,at),
          B.low(6n,shift),S.sum(64n,shift,8n),S.sum(64n,at,1n)) == out : S.Value}
      %Equal.sym(Bool,Cmp.is_lt(Nat.cmp(at,Nat.add(at,0n))),False{},L.equal(at)) :
        {trip(extra,xs,s,at,word,shift,_,R.held(xs,at),S.safe(S.Plus{},63n,at,1n),W.byte(xs,at),
          B.low(6n,shift),S.sum(64n,shift,8n),S.sum(64n,at,1n)) == out : S.Value}
      {==}
    case +x <> +rest:
      +n : Nat = 1n+Nat.add(S.count(rest),extra)
      +small = few(j,S.count(rest),strict(Nat.add(j,S.count(rest)),
        %A.right_succ(j,S.count(rest)) : {Nat.is_le(_,8n) == True{} : Bool}
        room))
      +next = moved(at,xs,x,rest,o)
      +fine = ahead(at,1n,xs,rest,next,clear)
      +a = Cmp.is_lt(Z.compare(at,S.count(xs)))
      +b = R.held(xs,at)
      +c = S.safe(S.Plus{},63n,at,1n)
      +d = W.byte(xs,at)
      +e = B.low(6n,shift)
      +f = S.sum(64n,shift,8n)
      +g = S.sum(64n,at,1n)
      +w2 = R.place(shift,word,x)
      +out : S.Value = S.Good{T.record(T.feed(s,T.gather(rest,8n+shift,w2)))}
      %Equal.sym(Bool,a,True{},more(at,xs,x,rest,o,clear)) : {trip(n,xs,s,at,word,shift,_,b,c,d,e,f,g) == out : S.Value}
      %Equal.sym(Bool,b,True{},held(at,xs,x,rest,o)) : {trip(n,xs,s,at,word,shift,True{},_,c,d,e,f,g) == out : S.Value}
      %Equal.sym(Bool,c,True{},safe(at,1n,fine)) : {trip(n,xs,s,at,word,shift,True{},True{},_,d,e,f,g) == out : S.Value}
      %Equal.sym(Nat,d,x,byte(at,xs,x,rest,o)) : {trip(n,xs,s,at,word,shift,True{},True{},True{},_,e,f,g) == out : S.Value}
      %Equal.sym(Nat,e,shift,low(j,shift,link,small)) : {trip(n,xs,s,at,word,shift,True{},True{},True{},x,_,f,g) == out : S.Value}
      %Equal.sym(Nat,g,Nat.add(at,1n),sum(at,1n,fine)) : {trip(n,xs,s,at,word,shift,True{},True{},True{},x,shift,f,_) == out : S.Value}
      %raised(j,shift,link,small) :
        {trip(n,xs,s,at,word,shift,True{},True{},True{},x,shift,f,Nat.add(at,1n)) == S.Good{T.record(T.feed(s,T.gather(rest,_,w2)))} : S.Value}
      tail(rest,1n+j,f,linked(j,shift,link,small),extra,xs,s,Nat.add(at,1n),w2,next,clear,shorter(j,x,rest,room))

def cancel(m: Nat, +a: Nat, +b: Nat) -> {S.difference(64n,Nat.add(m,a),Nat.add(m,b)) == S.difference(64n,a,b) : Nat}:
  match m:
    case 0n: {==}
    case 1n+i: cancel(i,a,b)

def reflexive(n: Nat) -> {Nat.is_le(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: reflexive(i)

# With at most seven bytes left the last start of a block is behind.
def last(+m: Nat, +c: Nat, +at: Nat, +n: Nat, +total: {n == Nat.add(at,m) : Nat}, +sum: {Nat.add(m,1n+c) == 8n : Nat},
         +few: {Nat.is_lt(c,8n) == True{} : Bool}, +clear: L.Clear(63n,n)) ->
  {Cmp.is_le(Z.compare(at,S.difference(64n,n,8n))) == False{} : Bool}:
  +own = L.part(63n,at,m,%total : L.Clear(63n,_) clear)
  %Equal.sym(Nat,n,Nat.add(at,m),total) : {Cmp.is_le(Z.compare(at,S.difference(64n,_,8n))) == False{} : Bool}
  %A.swap(m,at) : {Cmp.is_le(Z.compare(at,S.difference(64n,_,8n))) == False{} : Bool}
  %sum : {Cmp.is_le(Z.compare(at,S.difference(64n,Nat.add(m,at),_))) == False{} : Bool}
  %Equal.sym(Nat,S.difference(64n,Nat.add(m,at),Nat.add(m,1n+c)),S.difference(64n,at,1n+c),cancel(m,at,1n+c)) :
    {Cmp.is_le(Z.compare(at,_)) == False{} : Bool}
  L.short(at,c,60n,at,own,own,reflexive(at),few)
