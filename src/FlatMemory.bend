import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Endian.bend as E
import ./Guards.bend as G
import ./Semantics.bend as S
import ./Write.bend as T

# Linear memory as in the Wasm standard, one list element per byte. A
# load or store covers n bytes from an effective address. It traps when
# that range ends after the last byte, and a trapping store writes
# nothing. A value is stored modulo its width, low byte first. The
# address is the sum of the operand and the static offset.
def digits(w: T.Width, +x: Nat) -> List<&2,Nat>:
  match w:
    case T.One{}: [B.low(8n,x)]
    case T.Two{}: T.digits(T.Two{},x)
    case T.Four{}: T.digits(T.Four{},x)
    case T.Eight{}: T.digits(T.Eight{},x)

def low(w: T.Width, +x: Nat) -> Nat:
  B.low(T.bits(w),x)

def over(data: List<&2,Nat>, bytes: List<&2,Nat>) -> List<&2,Nat>:
  match data bytes:
    case Nil{} xs: xs
    case _ <> _ Nil{}: []
    case d <> ds _ <> xs: d <> over(ds,xs)

def put(at: Nat, data: List<&2,Nat>, bytes: List<&2,Nat>) -> List<&2,Nat>:
  match at bytes:
    case 0n xs: over(data,xs)
    case 1n+_ Nil{}: []
    case 1n+k x <> xs: x <> put(k,data,xs)

def bytes(at: Nat, n: Nat, memory: List<&2,Nat>) -> List<&2,Nat>:
  E.prefix(n,E.skip(at,memory))

type Access is Data:
  Loaded{value: Nat}
  Stored{memory: List<&2,Nat>}
  Trapped{}

def fits(+at: Nat, +n: Nat, memory: List<&2,Nat>) -> Bool:
  Nat.is_le(Nat.add(at,n),S.count(memory))

def load(w: T.Width, +at: Nat, +memory: List<&2,Nat>) -> Access:
  +n = T.bytes(w)
  Bool.pick(Access,fits(at,n,memory),Loaded{E.decode(bytes(at,n,memory))},Trapped{})

def store(+w: T.Width, +at: Nat, +x: Nat, +memory: List<&2,Nat>) -> Access:
  Bool.pick(Access,fits(at,T.bytes(w),memory),Stored{put(at,digits(w,x),memory)},Trapped{})

def no(p: {False{} == True{} : Bool}) -> Empty:
  %p : A.Truth(Bool.not(_))
  Unit{}

# The size of memory never changes in a store.
def over_size(data: List<&2,Nat>, xs: List<&2,Nat>) -> {S.count(over(data,xs)) == S.count(xs) : Nat}:
  match data xs:
    case Nil{} _: {==}
    case _ <> _ Nil{}: {==}
    case _ <> ds _ <> t:
      %over_size(ds,t) : {1n+S.count(over(ds,t)) == 1n+_ : Nat}
      {==}

def size(at: Nat, +data: List<&2,Nat>, xs: List<&2,Nat>) -> {S.count(put(at,data,xs)) == S.count(xs) : Nat}:
  match at xs:
    case 0n _: over_size(data,xs)
    case 1n+_ Nil{}: {==}
    case 1n+k _ <> t:
      %size(k,data,t) : {1n+S.count(put(k,data,t)) == 1n+_ : Nat}
      {==}

# Reading back exactly the bytes that were stored.
def over_same(data: List<&2,Nat>, xs: List<&2,Nat>, ok: {Nat.is_le(S.count(data),S.count(xs)) == True{} : Bool}) ->
  {E.prefix(S.count(data),over(data,xs)) == data : List<&2,Nat>}:
  match data xs:
    case Nil{} _: {==}
    case d <> +ds Nil{}: Empty.absurd({[] == d <> ds : List<&2,Nat>},no(ok))
    case d <> +ds _ <> t:
      %Equal.sym(List<&2,Nat>,E.prefix(S.count(ds),over(ds,t)),ds,over_same(ds,t,ok)) :
        {d <> _ == d <> ds : List<&2,Nat>}
      {==}

def same(at: Nat, +data: List<&2,Nat>, xs: List<&2,Nat>, ok: {fits(at,S.count(data),xs) == True{} : Bool}) ->
  {bytes(at,S.count(data),put(at,data,xs)) == data : List<&2,Nat>}:
  match at xs:
    case 0n _: over_same(data,xs,ok)
    case 1n+ +k Nil{}: Empty.absurd({bytes(1n+k,S.count(data),[]) == data : List<&2,Nat>},no(ok))
    case 1n+k _ <> t: same(k,data,t,ok)

# A store leaves every byte outside its own range alone.
def front(n: Nat, a: Nat, +data: List<&2,Nat>, xs: List<&2,Nat>, ok: {Nat.is_le(n,a) == True{} : Bool}) ->
  {E.prefix(n,put(a,data,xs)) == E.prefix(n,xs) : List<&2,Nat>}:
  match n a xs:
    case 0n _ _: {==}
    case 1n+ +k 0n +xs: Empty.absurd({E.prefix(1n+k,put(0n,data,xs)) == E.prefix(1n+k,xs) : List<&2,Nat>},no(ok))
    case 1n+_ 1n+_ Nil{}: {==}
    case 1n+ +k 1n+j +x <> +t:
      %front(k,j,data,t,ok) : {x <> E.prefix(k,put(j,data,t)) == x <> _ : List<&2,Nat>}
      {==}

def behind(data: List<&2,Nat>, b: Nat, xs: List<&2,Nat>, ok: {Nat.is_le(S.count(data),b) == True{} : Bool}) ->
  {E.skip(b,over(data,xs)) == E.skip(b,xs) : List<&2,Nat>}:
  match data b xs:
    case Nil{} _ _: {==}
    case +d <> +ds 0n +xs: Empty.absurd({E.skip(0n,over(d <> ds,xs)) == E.skip(0n,xs) : List<&2,Nat>},no(ok))
    case _ <> _ 1n+_ Nil{}: {==}
    case _ <> ds 1n+k _ <> t: behind(ds,k,t,ok)

def Kept(+b: Nat, +n: Nat, +a: Nat, +data: List<&2,Nat>, +xs: List<&2,Nat>) -> Type:
  {bytes(b,n,put(a,data,xs)) == bytes(b,n,xs) : List<&2,Nat>}

def before(b: Nat, +n: Nat, a: Nat, +data: List<&2,Nat>, xs: List<&2,Nat>,
           ok: {Nat.is_le(Nat.add(b,n),a) == True{} : Bool}) -> Kept(b,n,a,data,xs):
  match b a xs:
    case 0n a xs: front(n,a,data,xs,ok)
    case 1n+ +k 0n +xs: Empty.absurd(Kept(1n+k,n,0n,data,xs),no(ok))
    case 1n+_ 1n+_ Nil{}: {==}
    case 1n+k 1n+j _ <> t: before(k,n,j,data,t,ok)

def after(b: Nat, +n: Nat, a: Nat, +data: List<&2,Nat>, xs: List<&2,Nat>,
          ok: {Nat.is_le(Nat.add(a,S.count(data)),b) == True{} : Bool}) -> Kept(b,n,a,data,xs):
  match b a xs:
    case +b 0n +xs:
      %Equal.sym(List<&2,Nat>,E.skip(b,over(data,xs)),E.skip(b,xs),behind(data,b,xs,ok)) :
        {E.prefix(n,_) == bytes(b,n,xs) : List<&2,Nat>}
      {==}
    case 0n 1n+ +k +xs: Empty.absurd(Kept(0n,n,1n+k,data,xs),no(ok))
    case 1n+_ 1n+_ Nil{}: {==}
    case 1n+j 1n+k _ <> t: after(j,n,k,data,t,ok)

def apart(+a: Nat, +x: Nat, +b: Nat, +y: Nat) -> Bool:
  Bool.or(Nat.is_le(Nat.add(b,y),a),Nat.is_le(Nat.add(a,x),b))

def either(p: Bool, +q: Bool, +b: Nat, +n: Nat, +a: Nat, +data: List<&2,Nat>, +xs: List<&2,Nat>,
           ok: {Bool.or(p,q) == True{} : Bool},
           left: {p == True{} : Bool} -> Kept(b,n,a,data,xs), right: {q == True{} : Bool} -> Kept(b,n,a,data,xs)) ->
  Kept(b,n,a,data,xs):
  match p:
    case True{}: left({==})
    case False{}: right(ok)

def frame(+b: Nat, +n: Nat, +a: Nat, +data: List<&2,Nat>, +xs: List<&2,Nat>,
          ok: {apart(a,S.count(data),b,n) == True{} : Bool}) -> Kept(b,n,a,data,xs):
  either(Nat.is_le(Nat.add(b,n),a),Nat.is_le(Nat.add(a,S.count(data)),b),b,n,a,data,xs,ok,
    p => before(b,n,a,data,xs,p),q => after(b,n,a,data,xs,q))

def width(+w: T.Width, +x: Nat) -> {S.count(digits(w,x)) == T.bytes(w) : Nat}:
  match w:
    case T.One{}: {==}
    case T.Two{}: {==}
    case T.Four{}: {==}
    case T.Eight{}: {==}

def choose(+v: Access, b: Bool, ok: {b == True{} : Bool}) -> {Bool.pick(Access,b,v,Trapped{}) == v : Access}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({Trapped{} == v : Access},no(ok))

def decoded(+w: T.Width, +x: Nat) -> {E.decode(digits(w,x)) == low(w,x) : Nat}:
  match w:
    case T.One{}: {==}
    case T.Two{}: T.reconstruct(T.Two{},x)
    case T.Four{}: T.reconstruct(T.Four{},x)
    case T.Eight{}: T.reconstruct(T.Eight{},x)

# A load of the stored width at the stored address gives the value back,
# modulo its width.
def back(+w: T.Width, +at: Nat, +x: Nat, +xs: List<&2,Nat>, +ok: {fits(at,T.bytes(w),xs) == True{} : Bool}) ->
  {load(w,at,put(at,digits(w,x),xs)) == Loaded{low(w,x)} : Access}:
  +data = digits(w,x)
  +ys = put(at,data,xs)
  +n = T.bytes(w)
  +room : {fits(at,n,ys) == True{} : Bool} =
    %Equal.sym(Nat,S.count(ys),S.count(xs),size(at,data,xs)) : {Nat.is_le(Nat.add(at,n),_) == True{} : Bool}
    ok
  +read : {bytes(at,n,ys) == data : List<&2,Nat>} =
    %width(w,x) : {bytes(at,_,ys) == data : List<&2,Nat>}
    same(at,data,xs,%Equal.sym(Nat,S.count(data),n,width(w,x)) : {fits(at,_,xs) == True{} : Bool} ok)
  %decoded(w,x) : {load(w,at,ys) == Loaded{_} : Access}
  %read : {load(w,at,ys) == Loaded{E.decode(_)} : Access}
  choose(Loaded{E.decode(bytes(at,n,ys))},fits(at,n,ys),room)

# Any other load that doesn't overlap the store is unchanged, including
# whether it traps.
def kept(+v: T.Width, +b: Nat, +w: T.Width, +a: Nat, +x: Nat, +xs: List<&2,Nat>,
         ok: {apart(a,T.bytes(w),b,T.bytes(v)) == True{} : Bool}) ->
  {load(v,b,put(a,digits(w,x),xs)) == load(v,b,xs) : Access}:
  +data = digits(w,x)
  +ys = put(a,data,xs)
  +n = T.bytes(v)
  %Equal.sym(List<&2,Nat>,bytes(b,n,ys),bytes(b,n,xs),frame(b,n,a,data,xs,
      %Equal.sym(Nat,S.count(data),T.bytes(w),width(w,x)) : {apart(a,_,b,n) == True{} : Bool} ok)) :
    {Bool.pick(Access,fits(b,n,ys),Loaded{E.decode(_)},Trapped{}) == load(v,b,xs) : Access}
  %Equal.sym(Nat,S.count(ys),S.count(xs),size(a,data,xs)) :
    {Bool.pick(Access,Nat.is_le(Nat.add(b,n),_),Loaded{E.decode(bytes(b,n,xs))},Trapped{}) == load(v,b,xs) : Access}
  {==}

# Growth appends bytes. Everything that could be loaded before still can,
# with the same result.
def start(n: Nat, xs: List<&2,Nat>, +more: List<&2,Nat>, ok: {Nat.is_le(n,S.count(xs)) == True{} : Bool}) ->
  {E.prefix(n,S.concat(xs,more)) == E.prefix(n,xs) : List<&2,Nat>}:
  match n xs:
    case 0n _: {==}
    case 1n+ +k Nil{}: Empty.absurd({E.prefix(1n+k,more) == [] : List<&2,Nat>},no(ok))
    case 1n+ +k +x <> +t:
      %start(k,t,more,ok) : {x <> E.prefix(k,S.concat(t,more)) == x <> _ : List<&2,Nat>}
      {==}

def extended(at: Nat, +n: Nat, xs: List<&2,Nat>, +more: List<&2,Nat>, ok: {fits(at,n,xs) == True{} : Bool}) ->
  {bytes(at,n,S.concat(xs,more)) == bytes(at,n,xs) : List<&2,Nat>}:
  match at xs:
    case 0n +xs: start(n,xs,more,ok)
    case 1n+ +k Nil{}: Empty.absurd({bytes(1n+k,n,more) == bytes(1n+k,n,[]) : List<&2,Nat>},no(ok))
    case 1n+k _ <> t: extended(k,n,t,more,ok)

def longer(n: Nat, xs: List<&2,Nat>, +more: List<&2,Nat>, ok: {Nat.is_le(n,S.count(xs)) == True{} : Bool}) ->
  {Nat.is_le(n,S.count(S.concat(xs,more))) == True{} : Bool}:
  match n xs:
    case 0n +xs: Equal.sym(Bool,True{},Nat.is_le(0n,S.count(S.concat(xs,more))),G.zero(S.count(S.concat(xs,more))))
    case 1n+ +k Nil{}: Empty.absurd({Nat.is_le(1n+k,S.count(more)) == True{} : Bool},no(ok))
    case 1n+k _ <> t: longer(k,t,more,ok)

def grown(+w: T.Width, +at: Nat, +xs: List<&2,Nat>, +more: List<&2,Nat>,
          +ok: {fits(at,T.bytes(w),xs) == True{} : Bool}) ->
  {load(w,at,S.concat(xs,more)) == load(w,at,xs) : Access}:
  +n = T.bytes(w)
  +ys = S.concat(xs,more)
  +v : Access = Loaded{E.decode(bytes(at,n,xs))}
  +left : {load(w,at,ys) == v : Access} =
    %extended(at,n,xs,more,ok) : {load(w,at,ys) == Loaded{E.decode(_)} : Access}
    choose(Loaded{E.decode(bytes(at,n,ys))},fits(at,n,ys),longer(Nat.add(at,n),xs,more,ok))
  %Equal.sym(Access,load(w,at,xs),v,choose(v,fits(at,n,xs),ok)) : {load(w,at,ys) == _ : Access}
  left
