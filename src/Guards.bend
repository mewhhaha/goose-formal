import Base

# A checked index may abort before the first access. The rest of the
# state, including prior effects, is opaque. The framed part is the
# guard itself. Each intervening operation must preserve its truth on
# normal return. A stopped operation never reaches the second access.
type Exit is Data:
  Next{state: Nat}
  Stopped{state: Nat}
  Bounds{state: Nat}

def guard(ok: Bool, s: Nat) -> Exit:
  match ok:
    case True{}: Next{s}
    case False{}: Bounds{s}

def then(r: Exit, more: Nat -> Exit) -> Exit:
  match r:
    case Next{s}: more(s)
    case Bounds{s}: Bounds{s}
    case Stopped{s}: Stopped{s}

def through(~step: Nat -> Nat -> Exit, writes: Nat, s: Nat) -> Exit:
  match writes:
    case 0n: step(0n,s)
    case 1n+ +k: then(step(1n+k,s),t => through(~step,k,t))

def pair(~step: Nat -> Nat -> Exit, writes: Nat, +ok: Bool, s: Nat) -> Exit:
  then(guard(ok,s),t => then(through(~step,writes,t),u => guard(ok,u)))

def once(~step: Nat -> Nat -> Exit, writes: Nat, ok: Bool, s: Nat) -> Exit:
  then(guard(ok,s),t => through(~step,writes,t))

def retained(+r: Exit) -> {then(r,u => guard(True{},u)) == r : Exit}:
  match r:
    case Next{_}: {==}
    case Bounds{_}: {==}
    case Stopped{_}: {==}

def Reuse(~step: Nat -> Nat -> Exit, +writes: Nat, +ok: Bool, +s: Nat) -> Type:
  {pair(~step,writes,ok,s) == once(~step,writes,ok,s) : Exit}

def reuse(~step: Nat -> Nat -> Exit, +writes: Nat, +ok: Bool, +s: Nat) ->
  Reuse(~step,writes,ok,s):
  match ok:
    case True{}: retained(through(~step,writes,s))
    case False{}: {==}

# An omitted pair of bounds denotes [0, length). This also covers
# empty slices. The check is before any access to a slice element.
def slice(+lo: Nat, +hi: Nat, +length: Nat, s: Nat) -> Exit:
  guard(Bool.and(Nat.is_le(lo,hi),Nat.is_le(hi,length)),s)

def reflexive(n: Nat) -> {True{} == Nat.is_le(n,n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: reflexive(k)

def zero(n: Nat) -> {True{} == Nat.is_le(0n,n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def Whole(+n: Nat, +s: Nat) -> Type:
  {slice(0n,n,n,s) == Next{s} : Exit}

def whole(+n: Nat, +s: Nat) -> Whole(n,s):
  %zero(n) : {guard(Bool.and(_,Nat.is_le(n,n)),s) == Next{s} : Exit}
  %reflexive(n) : {guard(_,s) == Next{s} : Exit}
  {==}

# A fallthrough executes the index check. An early exit skips it.
def after(rejected: Bool, ok: Bool, s: Nat) -> Exit:
  match rejected:
    case True{}: Stopped{s}
    case False{}: guard(ok,s)

# A signed negative index takes the first exit. For nonnegative i,
# compare i to the length. The case EQ must also take the exit.
def Range(+negative: Bool, +order: Cmp, +s: Nat) -> Type:
  +reject = Bool.or(negative,Cmp.is_ge(order))
  +ok = Bool.and(Bool.not(negative),Cmp.is_lt(order))
  {after(reject,ok,s) == after(reject,True{},s) : Exit}

def range(+negative: Bool, +order: Cmp, +s: Nat) -> Range(negative,order,s):
  match negative order:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

# The last operand of i >= 0 && i < n && use(a[i]) executes only
# on the two true edges. Skipping it preserves the incoming state.
def conjunction(+negative: Bool, +order: Cmp, check: Bool, s: Nat) -> Exit:
  match negative:
    case True{}: Stopped{s}
    case False{}: after(Cmp.is_ge(order),check,s)

def Conjunction(+negative: Bool, +order: Cmp, +s: Nat) -> Type:
  +ok = Bool.and(Bool.not(negative),Cmp.is_lt(order))
  {conjunction(negative,order,ok,s) == conjunction(negative,order,True{},s) : Exit}

def conjunct(+negative: Bool, +order: Cmp, +s: Nat) -> Conjunction(negative,order,s):
  match negative order:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

# The zipped loop enters an iteration only after testing length
# equality and obtaining a current index from the first slice.
def Paired(+a: Nat, +b: Nat, +i: Nat, +s: Nat) -> Type:
  +skip = Bool.not(Bool.and(Nat.is_eq(a,b),Nat.is_lt(i,a)))
  {after(skip,Nat.is_lt(i,b),s) == after(skip,True{},s) : Exit}

def paired(+a: Nat, +b: Nat, +i: Nat, +s: Nat) -> Paired(a,b,i,s):
  match a b i:
    case 0n 0n 0n: {==}
    case 0n 0n 1n+_: {==}
    case 0n 1n+_ _: {==}
    case 1n+_ 0n _: {==}
    case 1n+x 1n+y 0n: {==}
    case 1n+x 1n+y 1n+j: paired(x,y,j,s)

# A fixed array has one slot for the largest possible index plus
# an arbitrary number of trailing elements. Cover every index from
# zero through that maximum, even for an effectful index expression.
def Fixed(+maximum: Nat, +extra: Nat, +i: Nat, +s: Nat) -> Type:
  +skip = Bool.not(Nat.is_le(i,maximum))
  +size = Nat.add(maximum,1n+extra)
  {after(skip,Nat.is_lt(i,size),s) == after(skip,True{},s) : Exit}

def fixed(+maximum: Nat, +extra: Nat, +i: Nat, +s: Nat) -> Fixed(maximum,extra,i,s):
  match maximum i:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+m 1n+j: fixed(m,extra,j,s)

# The selected edge can have arbitrary prior effects, even a trap.
# The two predicates describe validity at the end of each arm.
def reached(taken: Bool, yes: Exit, no: Exit) -> Exit:
  match taken:
    case True{}: yes
    case False{}: no

def checked(taken: Bool, a: Bool, b: Bool, yes: Exit, no: Exit) -> Exit:
  reached(taken,then(yes,s => guard(a,s)),then(no,s => guard(b,s)))

def merged(skip: Bool, +taken: Bool, +a: Bool, +b: Bool, +yes: Exit, +no: Exit) -> Exit:
  match skip:
    case True{}: reached(taken,yes,no)
    case False{}: checked(taken,a,b,yes,no)

def Join(+taken: Bool, +a: Bool, +b: Bool, +yes: Exit, +no: Exit) -> Type:
  {checked(taken,a,b,yes,no) == merged(Bool.and(a,b),taken,a,b,yes,no) : Exit}

def join(+a: Bool, +b: Bool, +taken: Bool, +yes: Exit, +no: Exit) ->
  Join(taken,a,b,yes,no):
  match a b taken:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} True{}: retained(yes)
    case True{} True{} False{}: retained(no)

# A loop tests i < n before every turn. A turn is a series of steps with
# arbitrary effects, and reads decides which of them index the array.
# That covers branches, inner loops and an early continue. Stopped also
# means leaving the loop. The length must still be n at each access.
def probe(ok: Bool, reads: Bool, s: Nat) -> Exit:
  match reads:
    case True{}: guard(ok,s)
    case False{}: Next{s}

def steps(~reads: Nat -> Nat -> Nat -> Bool, ~step: Nat -> Nat -> Nat -> Exit,
          count: Nat, +ok: Bool, +i: Nat, r: Exit) -> Exit:
  match count:
    case 0n: r
    case 1n+ +k:
      match r:
        case Next{+s}: steps(~reads,~step,k,ok,i,then(probe(ok,reads(i,k,s),s),t => step(i,k,t)))
        case Bounds{s}: Bounds{s}
        case Stopped{s}: Stopped{s}

def turn(~reads: Nat -> Nat -> Nat -> Bool, ~step: Nat -> Nat -> Nat -> Exit,
         count: Nat, skip: Bool, test: Bool, ok: Bool, +i: Nat, s: Nat) -> Exit:
  match test:
    case False{}: Stopped{s}
    case True{}: steps(~reads,~step,count,Bool.or(skip,ok),i,Next{s})

def loop(~reads: Nat -> Nat -> Nat -> Bool, ~step: Nat -> Nat -> Nat -> Exit,
         turns: Nat, +count: Nat, +skip: Bool, +i: Nat, +n: Nat, r: Exit) -> Exit:
  match turns:
    case 0n: r
    case 1n+k:
      match r:
        case Next{s}:
          loop(~reads,~step,k,count,skip,1n+i,n,turn(~reads,~step,count,skip,Nat.is_lt(i,n),Nat.is_lt(i,n),i,s))
        case Bounds{s}: Bounds{s}
        case Stopped{s}: Stopped{s}

def Turn(~reads: Nat -> Nat -> Nat -> Bool, ~step: Nat -> Nat -> Nat -> Exit,
         +count: Nat, +ok: Bool, +i: Nat, +s: Nat) -> Type:
  {turn(~reads,~step,count,False{},ok,ok,i,s) == turn(~reads,~step,count,True{},ok,ok,i,s) : Exit}

def turned(~reads: Nat -> Nat -> Nat -> Bool, ~step: Nat -> Nat -> Nat -> Exit,
           +count: Nat, +ok: Bool, +i: Nat, +s: Nat) -> Turn(~reads,~step,count,ok,i,s):
  match ok:
    case False{}: {==}
    case True{}: {==}

def Counted(~reads: Nat -> Nat -> Nat -> Bool, ~step: Nat -> Nat -> Nat -> Exit,
            +turns: Nat, +count: Nat, +i: Nat, +n: Nat, +r: Exit) -> Type:
  {loop(~reads,~step,turns,count,False{},i,n,r) == loop(~reads,~step,turns,count,True{},i,n,r) : Exit}

def counted(~reads: Nat -> Nat -> Nat -> Bool, ~step: Nat -> Nat -> Nat -> Exit,
            +turns: Nat, +count: Nat, +i: Nat, +n: Nat, +r: Exit) -> Counted(~reads,~step,turns,count,i,n,r):
  match turns r:
    case 0n _: {==}
    case 1n+_ Bounds{_}: {==}
    case 1n+_ Stopped{_}: {==}
    case 1n+k Next{s}:
      %turned(~reads,~step,count,Nat.is_lt(i,n),i,s) :
        {loop(~reads,~step,k,count,False{},1n+i,n,
              turn(~reads,~step,count,False{},Nat.is_lt(i,n),Nat.is_lt(i,n),i,s)) ==
         loop(~reads,~step,k,count,True{},1n+i,n,_) : Exit}
      counted(~reads,~step,k,count,1n+i,n,
              turn(~reads,~step,count,False{},Nat.is_lt(i,n),Nat.is_lt(i,n),i,s))
