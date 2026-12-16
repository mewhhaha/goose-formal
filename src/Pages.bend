import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Resize.bend as R
import ./Bits.bend as B
import ./Mask.bend as M
import ./Bounds.bend as A

# Normalize the emitted stack prologue for a frame smaller than one
# page, starting in existing memory. The end address has a nonzero
# low part exactly when it crosses the edge into the next page, on
# the growth branch. No shared memory or intervening host call.
type Reply is Data:
  Grew{previous: Nat, bytes: List<&2,Nat>}
  Denied{bytes: List<&2,Nat>}

type Outcome is Data:
  Enter{pages: Nat, bytes: List<&2,Nat>}
  Abort{pages: Nat, bytes: List<&2,Nat>}

def zeros(n: Nat) -> List<&2,Nat>:
  match n:
    case 0n: []
    case 1n+k: 0n <> zeros(k)

def extend(n: Nat, +size: Nat, bytes: List<&2,Nat>) -> List<&2,Nat>:
  match n:
    case 0n: bytes
    case 1n+k: extend(k,size,S.concat(bytes,zeros(size)))

# The engine can deny growth even below its limit. A denial represents
# the all-ones result. It leaves the entire old memory unchanged.
def grow(grant: Bool, old: Nat, delta: Nat, size: Nat, bytes: List<&2,Nat>) -> Reply:
  match grant:
    case True{}: Grew{old,extend(delta,size,bytes)}
    case False{}: Denied{bytes}

def resume(reply: Reply, old: Nat) -> Outcome:
  match reply:
    case Grew{previous,bytes}: Enter{1n+previous,bytes}
    case Denied{bytes}: Abort{old,bytes}

def extra(low: Nat) -> Nat:
  match low:
    case 0n: 0n
    case 1n+_: 1n

# End address = old page count shifted left, plus the spill.
# Split it back into quotient and remainder at the same bit boundary.
def step(+k: Nat, +x: Nat, +old: Nat) ->
  {B.push(B.odd(x),B.join(k,B.half(x),old)) == B.join(1n+k,x,old) : Nat}:
  %B.unwind(x) :
    {B.push(B.odd(x),B.join(k,B.half(x),old)) == Nat.add(_,Z.twice(B.shift(k,old))) : Nat}
  Equal.sym(Nat,Nat.add(B.push(B.odd(x),B.half(x)),Z.twice(B.shift(k,old))),
    B.push(B.odd(x),B.join(k,B.half(x),old)),B.push_add(B.odd(x),B.half(x),B.shift(k,old)))

def quotient(+n: Nat, +x: Nat, +old: Nat, small: Z.Below(x,Z.weight(n))) ->
  {B.high(n,B.join(n,x,old)) == old : Nat}:
  match n x:
    case 0n 0n: {==}
    case 0n 1n+ +i: Empty.absurd({B.high(0n,B.join(0n,1n+i,old)) == old : Nat},B.impossible(i,small))
    case 1n+ +k +v:
      +q = B.join(k,B.half(v),old)
      %step(k,v,old) : {B.high(1n+k,_) == old : Nat}
      %Equal.sym(Nat,B.half(B.push(B.odd(v),q)),q,M.rest(B.odd(v),q)) :
        {B.high(k,_) == old : Nat}
      quotient(k,B.half(v),old,B.halves(v,Z.weight(k),small))

def remainder(+n: Nat, +x: Nat, +old: Nat, small: Z.Below(x,Z.weight(n))) ->
  {B.low(n,B.join(n,x,old)) == x : Nat}:
  match n x:
    case 0n 0n: {==}
    case 0n 1n+ +i: Empty.absurd({B.low(0n,B.join(0n,1n+i,old)) == 1n+i : Nat},B.impossible(i,small))
    case 1n+ +k +v:
      +q = B.join(k,B.half(v),old)
      %step(k,v,old) : {B.low(1n+k,_) == v : Nat}
      %B.unwind(v) : {B.low(1n+k,B.push(B.odd(v),q)) == _ : Nat}
      %remainder(k,B.half(v),old,B.halves(v,Z.weight(k),small)) :
        {B.low(1n+k,B.push(B.odd(v),q)) == B.push(B.odd(v),_) : Nat}
      M.kept_bit(k,B.odd(v),q)

def delta(+bits: Nat, old: Nat, +end: Nat) -> Nat:
  R.gap(old,Nat.add(B.high(bits,end),extra(B.masked(Nat.add(bits,bits),end,Z.mask(bits)))))

def request(+old: Nat, low: Nat) -> Nat:
  R.gap(old,Nat.add(old,extra(low)))

def lower(low: Nat, +old: Nat, grant: Bool, size: Nat, bytes: List<&2,Nat>) -> Outcome:
  match low:
    case 0n: Enter{old,bytes}
    case 1n+k: resume(grow(grant,old,request(old,1n+k),size,bytes),old)

def reserve(needs: Bool, old: Nat, grant: Bool, size: Nat, bytes: List<&2,Nat>) -> Outcome:
  match needs grant:
    case False{} _: Enter{old,bytes}
    case True{} True{}: Enter{1n+old,S.concat(bytes,zeros(size))}
    case True{} False{}: Abort{old,bytes}

def one(+old: Nat, +k: Nat) -> {request(old,1n+k) == 1n : Nat}:
  match old:
    case 0n: {==}
    case 1n+n: one(n,k)

def cross(+low: Nat, +old: Nat, +grant: Bool, +size: Nat, +bytes: List<&2,Nat>) ->
  {lower(low,old,grant,size,bytes) == reserve(Bool.not(R.zero(low)),old,grant,size,bytes) : Outcome}:
  match low grant:
    case 0n False{}: {==}
    case 0n True{}: {==}
    case 1n+k False{}: {==}
    case 1n+ +k True{}:
      %Equal.sym(Nat,request(old,1n+k),1n,one(old,k)) :
        {resume(grow(True{},old,_,size,bytes),old) == Enter{1n+old,S.concat(bytes,zeros(size))} : Outcome}
      {==}

def invert(+b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def check(+free: Nat, +width: Nat) ->
  {Bool.not(R.zero(R.gap(free,width))) == Nat.is_lt(free,width) : Bool}:
  %Equal.sym(Bool,R.zero(R.gap(free,width)),Bool.not(Nat.is_lt(free,width)),R.test(free,width)) :
    {Bool.not(_) == Nat.is_lt(free,width) : Bool}
  invert(Nat.is_lt(free,width))

def bounded(+x: Nat, +limit: Nat, p: {True{} == Nat.is_lt(x,limit) : Bool}) ->
  Z.Below(x,limit):
  match x limit:
    case 0n 0n: %p : A.Truth(_) Unit{}
    case 1n+i 0n: %p : A.Truth(_) Unit{}
    case 0n 1n+_: Unit{}
    case 1n+i 1n+j: bounded(i,j,p)

def fit(+width: Nat, +bits: Nat, small: {False{} == Z.high(bits,width) : Bool}) ->
  Z.Below(width,Z.weight(bits)):
  bounded(width,Z.weight(bits),
    %Z.within(bits,width) : {True{} == _ : Bool}
    %small : {True{} == Bool.not(_) : Bool}
    {==})

def spill(free: Nat, width: Nat, limit: Nat, p: Z.Below(width,limit)) ->
  Z.Below(R.gap(free,width),limit):
  match free width limit:
    case _ 0n _ : p
    case 0n 1n+_ _: p
    case 1n+_ 1n+_ 0n: match p:
    case 1n+ +i 1n+ +w 1n+ +l: A.weaken(R.gap(i,w),l,spill(i,w,l,p))

def emitted(+bits: Nat, low: Nat, +old: Nat, grant: Bool, bytes: List<&2,Nat>) -> Outcome:
  match low:
    case 0n: Enter{old,bytes}
    case 1n+k: resume(grow(grant,old,delta(bits,old,B.join(bits,1n+k,old)),Z.weight(bits),bytes),old)

def rounded(+bits: Nat, +old: Nat, +x: Nat, +small: {True{} == Nat.is_lt(x,Z.weight(bits)) : Bool}) ->
  {delta(bits,old,B.join(bits,x,old)) == request(old,x) : Nat}:
  +end = B.join(bits,x,old)
  %quotient(bits,x,old,bounded(x,Z.weight(bits),small)) :
    {delta(bits,old,end) == R.gap(old,Nat.add(_,extra(x))) : Nat}
  %remainder(bits,x,old,bounded(x,Z.weight(bits),small)) :
    {delta(bits,old,end) == R.gap(old,Nat.add(B.high(bits,end),extra(_))) : Nat}
  %M.low_mask(bits,bits,end) :
    {delta(bits,old,end) == R.gap(old,Nat.add(B.high(bits,end),extra(_))) : Nat}
  {==}

def valid(x: Nat, limit: Nat, p: Z.Below(x,limit)) ->
  {True{} == Nat.is_lt(x,limit) : Bool}:
  match x limit:
    case 0n 0n: match p:
    case 1n+_ 0n: match p:
    case 0n 1n+_: {==}
    case 1n+i 1n+j: valid(i,j,p)

def projected(+bits: Nat, +old: Nat, +x: Nat, +grant: Bool, +bytes: List<&2,Nat>,
              p: Z.Below(x,Z.weight(bits))) ->
  {emitted(bits,x,old,grant,bytes) == lower(x,old,grant,Z.weight(bits),bytes) : Outcome}:
  match x:
    case 0n: {==}
    case 1n+ +k:
      %rounded(bits,old,1n+k,valid(1n+k,Z.weight(bits),p)) :
        {emitted(bits,1n+k,old,grant,bytes) ==
          resume(grow(grant,old,_,Z.weight(bits),bytes),old) : Outcome}
      {==}

def Contract(+width: Nat, +bits: Nat) -> Type:
  {False{} == Z.high(bits,width) : Bool} &
  (@+free:Nat -> @+old:Nat -> @+grant:Bool -> @+bytes:List<&2,Nat> ->
   {emitted(bits,R.gap(free,width),old,grant,bytes) ==
    reserve(Nat.is_lt(free,width),old,grant,Z.weight(bits),bytes) : Outcome})

def certify(+width: Nat, +bits: Nat, +small: {False{} == Z.high(bits,width) : Bool}) ->
  Contract(width,bits):
  (small,+free => +old => +grant => +bytes =>
    %check(free,width) :
      {emitted(bits,R.gap(free,width),old,grant,bytes) ==
       reserve(_,old,grant,Z.weight(bits),bytes) : Outcome}
    %Equal.sym(Outcome,emitted(bits,R.gap(free,width),old,grant,bytes),
      lower(R.gap(free,width),old,grant,Z.weight(bits),bytes),
      projected(bits,old,R.gap(free,width),grant,bytes,spill(free,width,Z.weight(bits),fit(width,bits,small)))) :
      {_ == reserve(Bool.not(R.zero(R.gap(free,width))),old,grant,Z.weight(bits),bytes) : Outcome}
    cross(R.gap(free,width),old,grant,Z.weight(bits),bytes))
