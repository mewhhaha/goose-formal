import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Bits.bend as B
import ./Memory.bend as M
import ./Store.bend as T

# Compare the zero-extended header length with a signed request. A negative
# request can never force a push, including at the most negative i64.
def target(t: Z.Signed) -> Nat:
  match t:
    case Z.Negative{v}: 0n
    case Z.Nonnegative{v}: v

def less(n: Nat, t: Z.Signed) -> Bool:
  match t:
    case Z.Negative{v}: False{}
    case Z.Nonnegative{v}: Nat.is_lt(n,v)

def gap(n: Nat, m: Nat) -> Nat:
  match n m:
    case _ 0n: 0n
    case 0n 1n+y: 1n+y
    case 1n+x 1n+y: gap(x,y)

def zero(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+x: False{}

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+x: x

def test(+n: Nat, +m: Nat) -> {zero(gap(n,m)) == Bool.not(Nat.is_lt(n,m)) : Bool}:
  match n m:
    case 0n 0n: {==}
    case 1n+x 0n: {==}
    case 0n 1n+y: {==}
    case 1n+x 1n+y: test(x,y)

def exit(+n: Nat, +t: Z.Signed) -> {zero(gap(n,target(t))) == Bool.not(less(n,t)) : Bool}:
  match n t:
    case 0n Z.Negative{v}: {==}
    case 1n+x Z.Negative{v}: {==}
    case 0n Z.Nonnegative{v}: test(0n,v)
    case 1n+x Z.Nonnegative{v}: test(1n+x,v)

def advance(+n: Nat, +m: Nat) -> {pred(gap(n,m)) == gap(1n+n,m) : Nat}:
  match n m:
    case 0n 0n: {==}
    case 1n+x 0n: {==}
    case 0n 1n+0n: {==}
    case 0n 1n+1n+y: {==}
    case 1n+x 1n+y: advance(x,y)

type Outcome is Data:
  Published{length: Nat, cursor: Nat, bytes: List<&2,Nat>, remaining: Nat}
  Exhausted{length: Nat, cursor: Nat, bytes: List<&2,Nat>}

# Source specification. Append exactly the shortfall, with a byte cursor
# measured from any initial address and capacity measured in whole slots.
def fill(k: Nat, +p: List<&2,Nat>, n: Nat, c: Nat, xs: List<&2,Nat>, spare: Nat) -> Outcome:
  match k:
    case 0n: Published{n,c,xs,spare}
    case 1n+j:
      match spare:
        case 0n: Exhausted{n,c,xs}
        case 1n+r: fill(j,p,1n+n,Nat.add(c,S.count(p)),S.concat(xs,p),r)

# Normalized Wasm loop. Evaluate the exit branch before testing pool space.
def branch(spare: Nat, stop: Bool, +p: List<&2,Nat>, +n: Nat, +t: Z.Signed, c: Nat, xs: List<&2,Nat>) -> Outcome:
  match spare stop:
    case 0n True{}: Published{n,c,xs,0n}
    case 0n False{}: Exhausted{n,c,xs}
    case 1n+r True{}: Published{n,c,xs,1n+r}
    case 1n+r False{}:
      branch(r,Bool.not(less(1n+n,t)),p,1n+n,t,Nat.add(c,S.count(p)),S.concat(xs,p))

def run(+p: List<&2,Nat>, +n: Nat, +t: Z.Signed, c: Nat, xs: List<&2,Nat>, spare: Nat) -> Outcome:
  branch(spare,Bool.not(less(n,t)),p,n,t,c,xs)

def count_after(+k: Nat, +n: Nat, +t: Z.Signed, same: {k == gap(n,target(t)) : Nat}) ->
  {pred(k) == gap(1n+n,target(t)) : Nat}:
  %Equal.sym(Nat,k,gap(n,target(t)),same) : {pred(_) == gap(1n+n,target(t)) : Nat}
  advance(n,target(t))

def guard(+k: Nat, +n: Nat, +t: Z.Signed, same: {k == gap(n,target(t)) : Nat}) ->
  {zero(k) == Bool.not(less(n,t)) : Bool}:
  %Equal.sym(Nat,k,gap(n,target(t)),same) : {zero(_) == Bool.not(less(n,t)) : Bool}
  exit(n,t)

def steps(+k: Nat, +p: List<&2,Nat>, +n: Nat, +t: Z.Signed, +c: Nat, +xs: List<&2,Nat>, +r: Nat,
          +same: {k == gap(n,target(t)) : Nat}) ->
  {fill(k,p,n,c,xs,r) == run(p,n,t,c,xs,r) : Outcome}:
  match k r:
    case 0n 0n:
      %guard(0n,n,t,same) : {fill(0n,p,n,c,xs,0n) == branch(0n,_,p,n,t,c,xs) : Outcome}
      {==}
    case 0n 1n+s:
      %guard(0n,n,t,same) : {fill(0n,p,n,c,xs,1n+s) == branch(1n+s,_,p,n,t,c,xs) : Outcome}
      {==}
    case 1n+j 0n:
      %guard(1n+j,n,t,same) : {fill(1n+j,p,n,c,xs,0n) == branch(0n,_,p,n,t,c,xs) : Outcome}
      {==}
    case 1n+j 1n+s:
      %guard(1n+j,n,t,same) : {fill(1n+j,p,n,c,xs,1n+s) == branch(1n+s,_,p,n,t,c,xs) : Outcome}
      steps(j,p,1n+n,t,Nat.add(c,S.count(p)),S.concat(xs,p),s,count_after(1n+j,n,t,same))

def Agreement(+source: List<&2,Nat>, +machine: List<&2,Nat>) -> Type:
  @+n:Nat -> @+t:Z.Signed -> @+c:Nat -> @+xs:List<&2,Nat> -> @+r:Nat ->
  {fill(gap(n,target(t)),source,n,c,xs,r) == run(machine,n,t,c,xs,r) : Outcome}

law resize:
  for +p: List<&2,Nat>
  Agreement(p,p)

def resize(p):
  +p = p
  +n => +t => +c => +xs => +r => steps(gap(n,target(t)),p,n,t,c,xs,r,{==})

# Closed postcondition. Separate the original bytes from the newly
# allocated suffix, and measure the cursor change by that suffix alone.
def copies(k: Nat, +p: List<&2,Nat>) -> List<&2,Nat>:
  match k:
    case 0n: Nil{}
    case 1n+j: S.concat(p,copies(j,p))

def final(+k: Nat, p: List<&2,Nat>, n: Nat, c: Nat, xs: List<&2,Nat>, r: Nat) -> Outcome:
  +tail = copies(k,p)
  Published{Nat.add(k,n),Nat.add(c,S.count(tail)),S.concat(xs,tail),r}

def blank(+xs: List<&2,Nat>) -> {xs == S.concat(xs,Nil{}) : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      %blank(rest) : {x <> rest == x <> _ : List<&2,Nat>}
      {==}

def append_twice(+xs: List<&2,Nat>, +p: List<&2,Nat>, +tail: List<&2,Nat>) ->
  {S.concat(S.concat(xs,p),tail) == S.concat(xs,S.concat(p,tail)) : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      %append_twice(rest,p,tail) :
        {x <> S.concat(S.concat(rest,p),tail) == x <> _ : List<&2,Nat>}
      {==}

def total(+p: List<&2,Nat>, +tail: List<&2,Nat>) ->
  {Nat.add(S.count(p),S.count(tail)) == S.count(S.concat(p,tail)) : Nat}:
  match p:
    case Nil{}: {==}
    case x <> +rest:
      %total(rest,tail) : {1n+Nat.add(S.count(rest),S.count(tail)) == 1n+_ : Nat}
      {==}

def cursor(+c: Nat, +p: List<&2,Nat>, +tail: List<&2,Nat>) ->
  {Nat.add(Nat.add(c,S.count(p)),S.count(tail)) == Nat.add(c,S.count(S.concat(p,tail))) : Nat}:
  %total(p,tail) :
    {Nat.add(Nat.add(c,S.count(p)),S.count(tail)) == Nat.add(c,_) : Nat}
  B.associate(c,S.count(p),S.count(tail))

def reserved(+k: Nat, +p: List<&2,Nat>, +n: Nat, +c: Nat, +xs: List<&2,Nat>, +r: Nat) ->
  {fill(k,p,n,c,xs,Nat.add(k,r)) == final(k,p,n,c,xs,r) : Outcome}:
  match k:
    case 0n:
      %blank(xs) : {Published{n,c,xs,r} == Published{n,Nat.add(c,0n),_,r} : Outcome}
      %Equal.sym(Nat,Nat.add(c,0n),c,A.right_zero(c)) :
        {Published{n,c,xs,r} == Published{n,_,xs,r} : Outcome}
      {==}
    case 1n+j:
      +tail = copies(j,p)
      +next = Nat.add(c,S.count(p))
      +data = S.concat(xs,p)
      +out = fill(j,p,1n+n,next,data,Nat.add(j,r))
      %append_twice(xs,p,tail) :
        {out == Published{1n+Nat.add(j,n),Nat.add(c,S.count(S.concat(p,tail))),_,r} : Outcome}
      %cursor(c,p,tail) :
        {out == Published{1n+Nat.add(j,n),_,S.concat(data,tail),r} : Outcome}
      %A.right_succ(j,n) :
        {out == Published{_,Nat.add(next,S.count(tail)),S.concat(data,tail),r} : Outcome}
      reserved(j,p,1n+n,next,data,r)

def Reserved(+source: List<&2,Nat>, +machine: List<&2,Nat>) -> Type:
  @+n:Nat -> @+t:Z.Signed -> @+c:Nat -> @+xs:List<&2,Nat> -> @+r:Nat ->
  {final(gap(n,target(t)),source,n,c,xs,r) ==
   run(machine,n,t,c,xs,Nat.add(gap(n,target(t)),r)) : Outcome}

law postcondition:
  for +p: List<&2,Nat>
  Reserved(p,p)

def postcondition(p):
  +p = p
  +n => +t => +c => +xs => +r =>
    +k = gap(n,target(t))
    +room = Nat.add(k,r)
    %reserved(k,p,n,c,xs,r) :
      {_ == run(p,n,t,c,xs,room) : Outcome}
    steps(k,p,n,t,c,xs,room,{==})

# Read the entire payload region in linear memory. The allocation may
# start after unrelated bytes and contain arbitrary old bytes past xs.
def image(result: Outcome, before: List<&2,Nat>, rest: List<&2,Nat>) -> Maybe<&2,List<&2,Nat>>:
  match result:
    case Published{n,c,data,r}: Some{M.append(before,M.append(data,rest))}
    case Exhausted{n,c,data}: Some{M.append(before,M.append(data,rest))}

def Frame(+source: List<&2,Nat>, +machine: List<&2,Nat>) -> Type:
  @+n:Nat -> @+t:Z.Signed -> @+xs:List<&2,Nat> -> @+r:Nat ->
  @+before:List<&2,Nat> -> @+old:List<&2,Nat> -> @+rest:List<&2,Nat> ->
  {True{} == Nat.is_eq(S.count(copies(gap(n,target(t)),source)),S.count(old)) : Bool} ->
  {T.put_block(Nat.add(S.count(before),S.count(xs)),copies(gap(n,target(t)),source),
               M.append(before,M.append(xs,M.append(old,rest)))) ==
   image(run(machine,n,t,Nat.add(S.count(before),S.count(xs)),xs,Nat.add(gap(n,target(t)),r)),
         before,rest) : Maybe<&2,List<&2,Nat>>}

law memory:
  for +p: List<&2,Nat>
  Frame(p,p)

def memory(p):
  +p = p
  +n => +t => +xs => +r => +before => +old => +rest => width =>
    +k = gap(n,target(t))
    +data = copies(k,p)
    +c = Nat.add(S.count(before),S.count(xs))
    +input = M.append(xs,M.append(old,rest))
    %postcondition(p)(n,t,c,xs,r) :
      {T.put_block(c,data,M.append(before,input)) == image(_,before,rest) : Maybe<&2,List<&2,Nat>>}
    T.block_offset(before,S.count(xs),data,input,M.append(S.concat(xs,data),rest),
      T.block_at(xs,data,old,rest,width))

# On exhaustion, the earlier pushes are visible. No store from the
# rejected push has occurred at the point where the abort helper runs.
def stopped(+r: Nat, p: List<&2,Nat>, n: Nat, c: Nat, xs: List<&2,Nat>) -> Outcome:
  +tail = copies(r,p)
  Exhausted{Nat.add(r,n),Nat.add(c,S.count(tail)),S.concat(xs,tail)}

def short(+k: Nat, +r: Nat, +p: List<&2,Nat>, +n: Nat, +c: Nat, +xs: List<&2,Nat>,
          small: Z.Below(r,k)) -> {stopped(r,p,n,c,xs) == fill(k,p,n,c,xs,r) : Outcome}:
  match k r:
    case 0n 0n: match small:
    case 0n 1n+s: match small:
    case 1n+j 0n:
      %blank(xs) : {Exhausted{n,Nat.add(c,0n),_} == Exhausted{n,c,xs} : Outcome}
      %Equal.sym(Nat,Nat.add(c,0n),c,A.right_zero(c)) :
        {Exhausted{n,_,xs} == Exhausted{n,c,xs} : Outcome}
      {==}
    case 1n+ +j 1n+ +s:
      +tail = copies(s,p)
      +next = Nat.add(c,S.count(p))
      +data = S.concat(xs,p)
      +out = fill(j,p,1n+n,next,data,s)
      %append_twice(xs,p,tail) :
        {Exhausted{1n+Nat.add(s,n),Nat.add(c,S.count(S.concat(p,tail))),_} == out : Outcome}
      %cursor(c,p,tail) :
        {Exhausted{1n+Nat.add(s,n),_,S.concat(data,tail)} == out : Outcome}
      %A.right_succ(s,n) :
        {Exhausted{_,Nat.add(next,S.count(tail)),S.concat(data,tail)} == out : Outcome}
      short(j,s,p,1n+n,next,data,small)

def Limited(+p: List<&2,Nat>) -> Type:
  @+n:Nat -> @+t:Z.Signed -> @+c:Nat -> @+xs:List<&2,Nat> -> @+r:Nat ->
  Z.Below(r,gap(n,target(t))) -> {stopped(r,p,n,c,xs) == run(p,n,t,c,xs,r) : Outcome}

law insufficient:
  for +p: List<&2,Nat>
  Limited(p)

def insufficient(p):
  +p = p
  +n => +t => +c => +xs => +r => small =>
    %resize(p)(n,t,c,xs,r) : {stopped(r,p,n,c,xs) == _ : Outcome}
    short(gap(n,target(t)),r,p,n,c,xs,small)

def PartialFrame(+source: List<&2,Nat>, +machine: List<&2,Nat>) -> Type:
  @+n:Nat -> @+t:Z.Signed -> @+xs:List<&2,Nat> -> @+r:Nat ->
  @+before:List<&2,Nat> -> @+old:List<&2,Nat> -> @+rest:List<&2,Nat> ->
  Z.Below(r,gap(n,target(t))) ->
  {True{} == Nat.is_eq(S.count(copies(r,source)),S.count(old)) : Bool} ->
  {T.put_block(Nat.add(S.count(before),S.count(xs)),copies(r,source),
               M.append(before,M.append(xs,M.append(old,rest)))) ==
   image(run(machine,n,t,Nat.add(S.count(before),S.count(xs)),xs,r),before,rest) : Maybe<&2,List<&2,Nat>>}

law partial_memory:
  for +p: List<&2,Nat>
  PartialFrame(p,p)

def partial_memory(p):
  +p = p
  +n => +t => +xs => +r => +before => +old => +rest => small => width =>
    +data = copies(r,p)
    +c = Nat.add(S.count(before),S.count(xs))
    +input = M.append(xs,M.append(old,rest))
    %insufficient(p)(n,t,c,xs,r,small) :
      {T.put_block(c,data,M.append(before,input)) == image(_,before,rest) : Maybe<&2,List<&2,Nat>>}
    T.block_offset(before,S.count(xs),data,input,M.append(S.concat(xs,data),rest),
      T.block_at(xs,data,old,rest,width))

# Interpret the allocator's unsigned width > (pool - cursor) test
# in bytes. Zero or more complete elements can precede a short tail.
def available(slots: Nat, +width: Nat, tail: Nat) -> Nat:
  match slots:
    case 0n: tail
    case 1n+j: Nat.add(width,available(j,width,tail))

def measured(out: Outcome, width: Nat, tail: Nat) -> Outcome:
  match out:
    case Published{n,c,xs,r}: Published{n,c,xs,available(r,width,tail)}
    case Exhausted{n,c,xs}: Exhausted{n,c,xs}

def choose(blocked: Bool, n: Nat, c: Nat, xs: List<&2,Nat>, later: Outcome) -> Outcome:
  match blocked:
    case True{}: Exhausted{n,c,xs}
    case False{}: later

def pushes(k: Nat, +p: List<&2,Nat>, +n: Nat, +c: Nat, +xs: List<&2,Nat>, +bytes: Nat) -> Outcome:
  match k:
    case 0n: Published{n,c,xs,bytes}
    case 1n+j:
      +width = S.count(p)
      choose(Nat.is_lt(bytes,width),n,c,xs,
        pushes(j,p,1n+n,Nat.add(c,width),S.concat(xs,p),gap(width,bytes)))

def small_tail(+tail: Nat, +width: Nat, small: Z.Below(tail,width)) ->
  {True{} == Nat.is_lt(tail,width) : Bool}:
  match tail width:
    case _ 0n: match small:
    case 0n 1n+j: {==}
    case 1n+i 1n+j: small_tail(i,j,small)

def fits(+width: Nat, +rest: Nat) ->
  {False{} == Nat.is_lt(Nat.add(width,rest),width) : Bool}:
  match width:
    case 0n:
      match rest:
        case 0n: {==}
        case 1n+j: {==}
    case 1n+i: fits(i,rest)

def remaining(+width: Nat, +rest: Nat) ->
  {rest == gap(width,Nat.add(width,rest)) : Nat}:
  match width:
    case 0n:
      match rest:
        case 0n: {==}
        case 1n+j: {==}
    case 1n+i: remaining(i,rest)

def bytes_agree(+k: Nat, +r: Nat, +p: List<&2,Nat>, +n: Nat, +c: Nat, +xs: List<&2,Nat>, +tail: Nat,
                small: Z.Below(tail,S.count(p))) ->
  {measured(fill(k,p,n,c,xs,r),S.count(p),tail) ==
   pushes(k,p,n,c,xs,available(r,S.count(p),tail)) : Outcome}:
  match k r:
    case 0n 0n: {==}
    case 0n 1n+s: {==}
    case 1n+ +j 0n:
      +w = S.count(p)
      %small_tail(tail,w,small) :
        {Exhausted{n,c,xs} == choose(_,n,c,xs,
          pushes(j,p,1n+n,Nat.add(c,w),S.concat(xs,p),gap(w,tail))) : Outcome}
      {==}
    case 1n+ +j 1n+ +s:
      +w = S.count(p)
      +rest = available(s,w,tail)
      +next = Nat.add(c,w)
      +data = S.concat(xs,p)
      +out = measured(fill(j,p,1n+n,next,data,s),w,tail)
      %fits(w,rest) : {out == choose(_,n,c,xs,pushes(j,p,1n+n,next,data,gap(w,Nat.add(w,rest)))) : Outcome}
      %remaining(w,rest) : {out == pushes(j,p,1n+n,next,data,_) : Outcome}
      bytes_agree(j,s,p,1n+n,next,data,tail,small)

def Bytes(+p: List<&2,Nat>) -> Type:
  @+n:Nat -> @+t:Z.Signed -> @+c:Nat -> @+xs:List<&2,Nat> -> @+r:Nat -> @+tail:Nat ->
  Z.Below(tail,S.count(p)) ->
  {measured(run(p,n,t,c,xs,r),S.count(p),tail) ==
   pushes(gap(n,target(t)),p,n,c,xs,available(r,S.count(p),tail)) : Outcome}

law allocation:
  for +p: List<&2,Nat>
  Bytes(p)

def allocation(p):
  +p = p
  +n => +t => +c => +xs => +r => +tail => small =>
    +k = gap(n,target(t))
    +w = S.count(p)
    %resize(p)(n,t,c,xs,r) :
      {measured(_,w,tail) == pushes(k,p,n,c,xs,available(r,w,tail)) : Outcome}
    bytes_agree(k,r,p,n,c,xs,tail,small)

def Contract(+source: List<&2,Nat>, +machine: List<&2,Nat>) -> Type:
  Agreement(source,machine) & (Reserved(source,machine) & (Frame(source,machine) & (Limited(machine) & (Bytes(machine) & PartialFrame(source,machine)))))

law certify:
  for +p: List<&2,Nat>
  Contract(p,p)

def certify(p):
  +p = p
  (resize(p),(postcondition(p),(memory(p),(insufficient(p),(allocation(p),partial_memory(p))))))
