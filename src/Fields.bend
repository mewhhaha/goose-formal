import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./LebWrite.bend as L
import ./Store.bend as T
import ./Signed.bend as Z
import ./Leb.bend as D
import ./LebMachine.bend as H
import ./Parts.bend as P
import ./Semantics.bend as S
import ./Wasm.bend as W

# The checks below follow the order of the actual header and arena
# operations. In particular these two counters need not have the same
# expression after Wasm byte increments.
type Field is Data:
  Byte{x: Nat}
  Raw{data: List<&2,Nat>}
  Unsigned{x: Nat}

def guard(b: Bool, value: S.Value) -> S.Value:
  S.choose(S.bit(b),value,S.Fault{})

def pushed(+length: Bool, +room: Bool, fresh: Bool, value: S.Value) -> S.Value:
  guard(length,guard(room,guard(room,guard(fresh,value))))

def copied(+width: Bool, length: Bool, +room: Bool, size: Bool, fresh: Bool, value: S.Value) -> S.Value:
  last = guard(size,guard(fresh,value))
  guard(width,guard(length,guard(width,guard(room,guard(room,last)))))

type Writer is Data:
  Procedure{code: W.Code, budget: Nat, base: W.Locals}

def call(writer: Writer, ptr: Nat, xs: List<&2,Nat>, x: Nat, m: Nat, fuel: Nat) -> S.Value:
  match writer:
    case Procedure{code,budget,base}:
      W.run_buffered(code,H.arguments_in(base,ptr,xs,B.low(64n,x)),m,fuel,budget)

def run(fields: List<&2,Field>, +writer: Writer, +ptr: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>,
        +i: Nat, +j: Nat, +cap: Nat, +m: Nat, +fuel: Nat) -> S.Value:
  match fields:
    case Nil{}:
      H.returned(xs,ys,i,j)
    case Byte{x} <> rest:
      +end = Nat.add(j,1n)
      fresh = Bool.and(Nat.is_eq(j,S.count(ys)),Nat.is_lt(j,cap))
      next = run(rest,writer,ptr,xs,S.append(ys,B.low(8n,x)),1n+i,end,cap,m,fuel)
      pushed(Nat.is_lt(i,cap),Nat.is_le(end,cap),fresh,next)
    case Raw{+data} <> rest:
      +n = S.count(data)
      +len = Nat.add(i,n)
      +end = Nat.add(j,n)
      fresh = Bool.and(Nat.is_eq(j,S.count(ys)),Nat.is_le(end,cap))
      next = run(rest,writer,ptr,xs,S.concat(ys,data),len,end,cap,m,fuel)
      copied(Nat.is_le(n,cap),Nat.is_le(len,cap),Nat.is_le(end,cap),Nat.is_eq(n,n),fresh,next)
    case Unsigned{x} <> rest:
      +result = call(writer,ptr,Nil{},x,m,fuel)
      ok = Bool.and(W.reserved(i,j,S.count(ys),cap),W.intact(result))
      +tail = S.concat(ys,W.emitted(result))
      +n = S.count(tail)
      guard(ok,run(rest,writer,ptr,xs,tail,n,n,cap,m,fuel))

def name(+data: List<&2,Nat>, rest: List<&2,Field>) -> List<&2,Field>:
  Unsigned{S.count(data)} <> Raw{data} <> rest

def item(f: Field) -> List<&2,Nat>:
  match f:
    case Byte{x}:
      [B.low(8n,x)]
    case Raw{xs}:
      xs
    case Unsigned{x}:
      P.unsigned(x)

def width(f: Field) -> Nat:
  match f:
    case Byte{x}:
      1n
    case Raw{xs}:
      S.count(xs)
    case Unsigned{x}:
      10n

def space(fs: List<&2,Field>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case f <> rest:
      Nat.add(width(f),space(rest))

# The ABI quotes a constant plus the lengths of the input slices in
# order. Reconcile this with the sum of field widths used by the proof.
def fixed(fs: List<&2,Field>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Raw{xs} <> rest:
      fixed(rest)
    case f <> rest:
      Nat.add(width(f),fixed(rest))

def storage(fs: List<&2,Field>, start: Nat) -> Nat:
  match fs:
    case Nil{}:
      start
    case Raw{xs} <> rest:
      storage(rest,Nat.add(start,S.count(xs)))
    case f <> rest:
      storage(rest,start)

def capacity(+fs: List<&2,Field>) -> Nat:
  storage(fs,fixed(fs))

def swap(+i: Nat, +a: Nat, +b: Nat) ->
  {Nat.add(Nat.add(i,a),b) == Nat.add(Nat.add(i,b),a) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(i,a),b),Nat.add(i,Nat.add(a,b)),B.associate(i,a,b)) :
    {_ == Nat.add(Nat.add(i,b),a) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(i,b),a),Nat.add(i,Nat.add(b,a)),B.associate(i,b,a)) :
    {Nat.add(i,Nat.add(a,b)) == _ : Nat}
  %A.swap(a,b) : {Nat.add(i,Nat.add(a,b)) == Nat.add(i,_) : Nat}
  {==}

def quote(fs: List<&2,Field>, +i: Nat) ->
  {storage(fs,Nat.add(i,fixed(fs))) == Nat.add(i,space(fs)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Byte{x} <> +rest:
      %B.associate(i,1n,fixed(rest)) : {storage(rest,_) == Nat.add(i,1n+space(rest)) : Nat}
      %B.associate(i,1n,space(rest)) : {storage(rest,Nat.add(Nat.add(i,1n),fixed(rest))) == _ : Nat}
      quote(rest,Nat.add(i,1n))
    case Raw{+xs} <> +rest:
      +n = S.count(xs)
      %swap(i,n,fixed(rest)) : {storage(rest,_) == Nat.add(i,Nat.add(n,space(rest))) : Nat}
      %B.associate(i,n,space(rest)) : {storage(rest,Nat.add(Nat.add(i,n),fixed(rest))) == _ : Nat}
      quote(rest,Nat.add(i,n))
    case Unsigned{x} <> +rest:
      %B.associate(i,10n,fixed(rest)) : {storage(rest,_) == Nat.add(i,10n+space(rest)) : Nat}
      %B.associate(i,10n,space(rest)) : {storage(rest,Nat.add(Nat.add(i,10n),fixed(rest))) == _ : Nat}
      quote(rest,Nat.add(i,10n))

def reflex(n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n:
      Unit{}
    case 1n+i:
      reflex(i)

def limit(n: Nat, cap: Nat, fits: Z.Below(n,1n+cap)) -> {True{} == Nat.is_le(n,cap) : Bool}:
  match n cap:
    case 0n 0n:
      {==}
    case 0n 1n+i:
      {==}
    case 1n+i 0n:
      Empty.absurd({True{} == False{} : Bool},B.impossible(i,fits))
    case 1n+i 1n+j:
      limit(i,j,fits)

def small(f: Field) -> Z.Below(S.count(item(f)),1n+width(f)):
  match f:
    case Byte{x}:
      Unit{}
    case Raw{xs}:
      reflex(S.count(xs))
    case Unsigned{x}:
      D.size(10n,B.low(64n,x))

def reduce(n: Nat, k: Nat, rest: Nat, cap: Nat,
           short: Z.Below(n,1n+k), room: Z.Below(Nat.add(k,rest),cap)) ->
  Z.Below(Nat.add(n,rest),cap):
  match n k cap:
    case 0n k c:
      A.second_addend(k,rest,c,room)
    case 1n+i 0n c:
      Empty.absurd(Z.Below(Nat.add(1n+i,rest),c),B.impossible(i,short))
    case 1n+i 1n+j 0n:
      match room:
    case 1n+i 1n+j 1n+c:
      reduce(i,j,rest,c,short,room)

def less(i: Nat, n: Nat, k: Nat, rest: Nat, cap: Nat,
         short: Z.Below(n,1n+k), room: Z.Below(Nat.add(i,Nat.add(k,rest)),cap)) ->
  Z.Below(Nat.add(i,Nat.add(n,rest)),cap):
  match i cap:
    case 0n c:
      reduce(n,k,rest,c,short,room)
    case 1n+j 0n:
      match room:
    case 1n+j 1n+c:
      less(j,n,k,rest,c,short,room)

def Room(fs: List<&2,Field>, ys: List<&2,Nat>, cap: Nat) -> Type:
  Z.Below(Nat.add(S.count(ys),space(fs)),1n+cap)

def enough(+fs: List<&2,Field>) -> Room(fs,Nil{},capacity(fs)):
  %quote(fs,0n) : Z.Below(_,1n+capacity(fs))
  reflex(capacity(fs))

def split(+f: Field, +fs: List<&2,Field>, +ys: List<&2,Nat>, +cap: Nat,
            pair: Room(f <> fs,ys,cap) & Room(f <> fs,ys,cap)) ->
  Z.Below(Nat.add(S.count(ys),width(f)),1n+cap) & Room(fs,S.concat(ys,item(f)),cap):
  (first,second) = pair
  +i = S.count(ys)
  +n = S.count(item(f))
  +k = width(f)
  +rest = space(fs)
  now = A.first_addend(Nat.add(i,k),rest,1n+cap,
    %Equal.sym(Nat,Nat.add(Nat.add(i,k),rest),Nat.add(i,Nat.add(k,rest)),B.associate(i,k,rest)) :
      Z.Below(_,1n+cap)
    first)
  later : Room(fs,S.concat(ys,item(f)),cap) =
    %Equal.sym(Nat,S.count(S.concat(ys,item(f))),Nat.add(i,n),T.count(ys,item(f))) :
      Z.Below(Nat.add(_,rest),1n+cap)
    %Equal.sym(Nat,Nat.add(Nat.add(i,n),rest),Nat.add(i,Nat.add(n,rest)),B.associate(i,n,rest)) :
      Z.Below(_,1n+cap)
    less(i,n,k,rest,1n+cap,small(f),second)
  (now,later)

# A proof obligation for each real integer call. Single-byte stores
# and memory.copy are expanded into checks by run itself.
def Obligation(f: Field, writer: Writer, ptr: Nat, m: Nat) -> Type:
  match f:
    case Byte{x}:
      Unit
    case Raw{xs}:
      Unit
    case Unsigned{x}:
      {call(writer,ptr,Nil{},x,m,10n) == P.buffer(Nil{},P.unsigned(x)) : S.Value}

def Calls(fs: List<&2,Field>, +writer: Writer, +ptr: Nat, +m: Nat) -> Type:
  match fs:
    case Nil{}:
      Unit
    case f <> rest:
      Obligation(f,writer,ptr,m) & Calls(rest,writer,ptr,m)

def balanced(fs: List<&2,Field>, writer: Writer, ptr: Nat, xs: List<&2,Nat>, +ys: List<&2,Nat>,
             cap: Nat, m: Nat) -> S.Value:
  +i = S.count(ys)
  run(fs,writer,ptr,xs,ys,i,i,cap,m,10n)

def available(+i: Nat, +cap: Nat, +value: S.Value, fits: Z.Below(1n+i,1n+cap)) ->
  {pushed(Nat.is_lt(i,cap),Nat.is_le(1n+i,cap),
     Bool.and(Nat.is_eq(i,i),Nat.is_lt(i,cap)),value) == value : S.Value}:
  +room = Nat.is_le(1n+i,cap)
  +size = Nat.is_eq(i,i)
  %H.fit(i,cap) : {pushed(_,room,Bool.and(size,_),value) == value : S.Value}
  %limit(1n+i,cap,fits) : {pushed(_,_,Bool.and(size,_),value) == value : S.Value}
  %P.valid(i) : {pushed(True{},True{},Bool.and(_,True{}),value) == value : S.Value}
  {==}

def enough_copy(+i: Nat, +n: Nat, +cap: Nat, +value: S.Value,
                fits: Z.Below(Nat.add(i,n),1n+cap) & Z.Below(Nat.add(i,n),1n+cap)) ->
  {copied(Nat.is_le(n,cap),Nat.is_le(Nat.add(i,n),cap),Nat.is_le(Nat.add(i,n),cap),
    Nat.is_eq(n,n),Bool.and(Nat.is_eq(i,i),Nat.is_le(Nat.add(i,n),cap)),value) == value : S.Value}:
  (p,q) = fits
  +room = Nat.is_le(Nat.add(i,n),cap)
  +size = Nat.is_eq(i,i)
  %limit(n,cap,A.second_addend(i,n,1n+cap,p)) :
    {copied(_,room,room,Nat.is_eq(n,n),Bool.and(size,room),value) == value : S.Value}
  %limit(Nat.add(i,n),cap,q) :
    {copied(True{},_,_,Nat.is_eq(n,n),Bool.and(size,_),value) == value : S.Value}
  %P.valid(n) :
    {copied(True{},True{},True{},_,Bool.and(size,True{}),value) == value : S.Value}
  %P.valid(i) :
    {copied(True{},True{},True{},True{},Bool.and(_,True{}),value) == value : S.Value}
  {==}

def leased(+i: Nat, +n: Nat, +cap: Nat, +value: S.Value,
           room: Z.Below(Nat.add(i,10n),1n+cap), fits: Z.Below(n,11n)) ->
  {guard(Bool.and(W.reserved(i,i,i,cap),Nat.is_le(n,10n)),value) == value : S.Value}:
  +space = Nat.is_le(Nat.add(i,10n),cap)
  %P.valid(i) :
    {guard(Bool.and(Bool.and(_,Bool.and(_,space)),Nat.is_le(n,10n)),value) == value : S.Value}
  %limit(Nat.add(i,10n),cap,room) :
    {guard(Bool.and(_,Nat.is_le(n,10n)),value) == value : S.Value}
  %limit(n,10n,fits) : {guard(_,value) == value : S.Value}
  {==}

def resume(+result: S.Value, rest: List<&2,Field>, writer: Writer, ptr: Nat, xs: List<&2,Nat>,
           +ys: List<&2,Nat>, +cap: Nat, m: Nat) -> S.Value:
  +i = S.count(ys)
  ok = Bool.and(W.reserved(i,i,i,cap),W.intact(result))
  guard(ok,balanced(rest,writer,ptr,xs,S.concat(ys,W.emitted(result)),cap,m))

def integer(+x: Nat, +rest: List<&2,Field>, +writer: Writer, +ptr: Nat, +xs: List<&2,Nat>,
            +ys: List<&2,Nat>, +cap: Nat, +m: Nat,
            room: Z.Below(Nat.add(S.count(ys),10n),1n+cap),
            ok: Obligation(Unsigned{x},writer,ptr,m)) ->
  {balanced(Unsigned{x} <> rest,writer,ptr,xs,ys,cap,m) ==
   balanced(rest,writer,ptr,xs,S.concat(ys,P.unsigned(x)),cap,m) : S.Value}:
  +next = balanced(rest,writer,ptr,xs,S.concat(ys,P.unsigned(x)),cap,m)
  %Equal.sym(S.Value,call(writer,ptr,Nil{},x,m,10n),P.buffer(Nil{},P.unsigned(x)),ok) :
    {resume(_,rest,writer,ptr,xs,ys,cap,m) == next : S.Value}
  leased(S.count(ys),S.count(P.unsigned(x)),cap,next,room,small(Unsigned{x}))

def copy(+data: List<&2,Nat>, +rest: List<&2,Field>, +writer: Writer, +ptr: Nat, +xs: List<&2,Nat>,
         +ys: List<&2,Nat>, +cap: Nat, +m: Nat,
         room: Z.Below(Nat.add(S.count(ys),S.count(data)),1n+cap)) ->
  {balanced(Raw{data} <> rest,writer,ptr,xs,ys,cap,m) ==
   balanced(rest,writer,ptr,xs,S.concat(ys,data),cap,m) : S.Value}:
  +i = S.count(ys)
  +n = S.count(data)
  +len = Nat.add(i,n)
  +tail = S.concat(ys,data)
  +now = balanced(Raw{data} <> rest,writer,ptr,xs,ys,cap,m)
  +next = run(rest,writer,ptr,xs,tail,len,len,cap,m,10n)
  %Equal.sym(Nat,S.count(tail),len,T.count(ys,data)) :
    {now == run(rest,writer,ptr,xs,tail,_,_,cap,m,10n) : S.Value}
  enough_copy(i,n,cap,next,C.twice(len,1n+cap,room))

def byte(+x: Nat, +rest: List<&2,Field>, +writer: Writer, +ptr: Nat, +xs: List<&2,Nat>,
         +ys: List<&2,Nat>, +cap: Nat, +m: Nat,
         room: Z.Below(Nat.add(S.count(ys),1n),1n+cap)) ->
  {balanced(Byte{x} <> rest,writer,ptr,xs,ys,cap,m) ==
   balanced(rest,writer,ptr,xs,S.concat(ys,[B.low(8n,x)]),cap,m) : S.Value}:
  +b = B.low(8n,x)
  +i = S.count(ys)
  +tail = S.append(ys,b)
  +now = balanced(Byte{x} <> rest,writer,ptr,xs,ys,cap,m)
  +next = run(rest,writer,ptr,xs,tail,1n+i,1n+i,cap,m,10n)
  +open = Nat.is_lt(i,cap)
  +fresh = Bool.and(Nat.is_eq(i,i),open)
  %L.last(ys,b) : {now == balanced(rest,writer,ptr,xs,_,cap,m) : S.Value}
  %Equal.sym(Nat,S.count(tail),1n+i,H.length(ys,b)) :
    {now == run(rest,writer,ptr,xs,tail,_,_,cap,m,10n) : S.Value}
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,H.increment(i)) :
    {pushed(open,Nat.is_le(_,cap),fresh,run(rest,writer,ptr,xs,tail,1n+i,_,cap,m,10n)) == next : S.Value}
  available(i,cap,next,%H.increment(i) : Z.Below(_,1n+cap)
    room)

def one(f: Field, +rest: List<&2,Field>, +writer: Writer, +ptr: Nat, +xs: List<&2,Nat>,
        +ys: List<&2,Nat>, +cap: Nat, +m: Nat,
        room: Z.Below(Nat.add(S.count(ys),width(f)),1n+cap), ok: Obligation(f,writer,ptr,m)) ->
  {balanced(f <> rest,writer,ptr,xs,ys,cap,m) ==
   balanced(rest,writer,ptr,xs,S.concat(ys,item(f)),cap,m) : S.Value}:
  match f:
    case Byte{x}:
      match ok:
        case Unit{}:
          byte(x,rest,writer,ptr,xs,ys,cap,m,room)
    case Raw{xs2}:
      match ok:
        case Unit{}:
          copy(xs2,rest,writer,ptr,xs,ys,cap,m,room)
    case Unsigned{x}:
      integer(x,rest,writer,ptr,xs,ys,cap,m,room,ok)

def followed(fs: List<&2,Field>, xs: List<&2,Nat>, ys: List<&2,Nat>) -> List<&2,Nat>:
  match fs:
    case Nil{}:
      xs
    case f <> rest:
      S.concat(xs,ys)

def suffix(fs: List<&2,Field>) -> List<&2,Nat>:
  match fs:
    case Nil{}:
      Nil{}
    case f <> +rest:
      followed(rest,item(f),suffix(rest))

def empty(xs: List<&2,Nat>) -> {S.concat(xs,Nil{}) == xs : List<&2,Nat>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      %empty(rest) : {x <> S.concat(rest,Nil{}) == x <> _ : List<&2,Nat>}
      {==}

def append(+f: Field, fs: List<&2,Field>) ->
  {S.concat(item(f),suffix(fs)) == suffix(f <> fs) : List<&2,Nat>}:
  match fs:
    case Nil{}:
      empty(item(f))
    case g <> rest:
      {==}

def progress(+f: Field, +fs: List<&2,Field>, +writer: Writer, +ptr: Nat, +xs: List<&2,Nat>,
             +ys: List<&2,Nat>, +cap: Nat, +m: Nat,
             room: Z.Below(Nat.add(S.count(ys),width(f)),1n+cap) & Room(fs,S.concat(ys,item(f)),cap),
             calls: Obligation(f,writer,ptr,m) & Calls(fs,writer,ptr,m),
             ih: Room(fs,S.concat(ys,item(f)),cap) -> Calls(fs,writer,ptr,m) ->
                 {balanced(fs,writer,ptr,xs,S.concat(ys,item(f)),cap,m) ==
                  P.buffer(xs,S.concat(S.concat(ys,item(f)),suffix(fs))) : S.Value}) ->
  {balanced(f <> fs,writer,ptr,xs,ys,cap,m) == P.buffer(xs,S.concat(ys,suffix(f <> fs))) : S.Value}:
  (now,later) = room
  (ok,others) = calls
  +start = balanced(f <> fs,writer,ptr,xs,ys,cap,m)
  +mid = balanced(fs,writer,ptr,xs,S.concat(ys,item(f)),cap,m)
  +goal = P.buffer(xs,S.concat(S.concat(ys,item(f)),suffix(fs)))
  %append(f,fs) : {start == P.buffer(xs,S.concat(ys,_)) : S.Value}
  %P.assoc(ys,item(f),suffix(fs)) : {start == P.buffer(xs,_) : S.Value}
  Equal.trans(S.Value,start,mid,goal,one(f,fs,writer,ptr,xs,ys,cap,m,now,ok),ih(later,others))

law correct:
  for fs: List<&2,Field>
  for +writer: Writer
  for +ptr: Nat
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +cap: Nat
  for +m: Nat
  for room: Room(fs,ys,cap)
  for calls: Calls(fs,writer,ptr,m)
  {balanced(fs,writer,ptr,xs,ys,cap,m) == P.buffer(xs,S.concat(ys,suffix(fs))) : S.Value}

def correct(fs,writer,ptr,xs,ys,cap,m,room,calls):
  match fs:
    case Nil{}:
      match calls:
        case Unit{}:
          %Equal.sym(List<&2,Nat>,S.concat(ys,Nil{}),ys,empty(ys)) :
            {balanced(Nil{},writer,ptr,xs,ys,cap,m) == P.buffer(xs,_) : S.Value}
          H.closed(xs,ys)
    case +f <> +rest:
      +new = S.concat(ys,item(f))
      pair = C.twice(Nat.add(S.count(ys),space(f <> rest)),1n+cap,room)
      progress(f,rest,writer,ptr,xs,ys,cap,m,split(f,rest,ys,cap,pair),calls,
        r => c => correct(rest,writer,ptr,xs,new,cap,m,r,c))

# Specialize the invariant only after the emitted program, ABI inputs
# and chosen linked body have been checked for an arbitrary loop budget.
def certified(+fs: List<&2,Field>, +code: W.Code, +ls: W.Locals, +writer: Writer,
              +ptr: Nat, +xs: List<&2,Nat>, +m: Nat, +want: List<&2,Nat>, +source: S.Value,
              program: {W.run_with(code,ls,m,10n) ==
                        run(fs,writer,ptr,xs,Nil{},0n,0n,capacity(fs),m,10n) : S.Value},
              calls: Calls(fs,writer,ptr,m),
              layout: {suffix(fs) == want : List<&2,Nat>},
              returns: {source == P.buffer(xs,want) : S.Value}) ->
  {W.run(code,ls,m) == source : S.Value}:
  +start = W.run(code,ls,m)
  +middle = balanced(fs,writer,ptr,xs,Nil{},capacity(fs),m)
  +goal = P.buffer(xs,want)
  Equal.trans(S.Value,start,middle,source,program,
    Equal.trans(S.Value,middle,goal,source,
      %layout : {middle == P.buffer(xs,_) : S.Value}
      correct(fs,writer,ptr,xs,Nil{},capacity(fs),m,enough(fs),calls),
      Equal.sym(S.Value,source,goal,returns)))
