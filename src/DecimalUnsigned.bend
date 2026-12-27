import Base
import ./Binding.bend as I
import ./Bits.bend as B
import ./Complement.bend as C
import ./Grid.bend as G
import ./DecimalCall.bend as Loop
import ./DecimalSite.bend as H
import ./DecimalWrite.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# Below ten the byte is appended at once. Other words take the loop.
def entry(+cap: Nat,+limit: Nat,ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_ge(x,10n)),H.section(Nat.add(limit,11n),Loop.ops(),Loop.space(cap),Loop.rest(),ptr,xs,x,m,limit),Loop.result(xs,[H.ascii(x)]))

# Both keep the round limit abstract, so no turn of the loop runs here.
def emitted(+cap: Nat,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,has: G.Le(1n,cap)) ->
  {W.run_with(T.writer0(),Loop.params(cap,xs,x,ptr),m,limit) == entry(cap,limit,ptr,xs,B.low(64n,x),m) : S.Value}:
  match cap:
    case 0n: match has:
    case 1n: {==}
    case 2n+_: {==}

def single(+x: Nat,+xs: List<&2,Nat>,few: {Nat.is_lt(x,10n) == True{} : Bool}) ->
  {Loop.result(xs,[H.ascii(x)]) == Loop.result(xs,D.text(x)) : S.Value}:
  match x:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n++r:
      I.impossible({Loop.result(xs,[H.ascii(10n+r)]) == Loop.result(xs,D.text(10n+r)) : S.Value},
        Equal.trans(Bool,True{},Nat.is_lt(r,0n),False{},Equal.sym(Bool,Nat.is_lt(r,0n),True{},few),D.nonnegative(r)))

# Both sides test the word against ten. Keep it abstract meanwhile.
def arms(+few: Bool,+x: Nat,+xs: List<&2,Nat>,+slow: S.Value,eq: {Nat.is_lt(x,10n) == few : Bool},
         done: {slow == Loop.result(xs,S.decimal(20n,x,[])) : S.Value}) ->
  {S.choose(S.bit(Bool.not(few)),slow,Loop.result(xs,[H.ascii(x)])) == Loop.result(xs,D.text(x)) : S.Value}:
  match few:
    case True{}: single(x,xs,eq)
    case False{}:
      %D.same(x,eq) : {slow == Loop.result(xs,_) : S.Value}
      done

def opposite(c: Cmp) -> {Bool.not(Cmp.is_lt(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def pick(+x: Nat,+xs: List<&2,Nat>,+slow: S.Value,
         done: {slow == Loop.result(xs,S.decimal(20n,x,[])) : S.Value}) ->
  {S.choose(S.bit(Nat.is_ge(x,10n)),slow,Loop.result(xs,[H.ascii(x)])) == Loop.result(xs,D.text(x)) : S.Value}:
  %opposite(Nat.cmp(x,10n)) : {S.choose(S.bit(_),slow,Loop.result(xs,[H.ascii(x)])) == Loop.result(xs,D.text(x)) : S.Value}
  arms(Nat.is_lt(x,10n),x,xs,slow,{==},done)

def entered(+cap: Nat,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,
            done: {H.section(Nat.add(limit,11n),Loop.ops(),Loop.space(cap),Loop.rest(),ptr,xs,x,m,limit) == Loop.result(xs,S.decimal(20n,x,[])) : S.Value}) ->
  {entry(cap,limit,ptr,xs,x,m) == Loop.result(xs,D.text(x)) : S.Value}:
  pick(x,xs,H.section(Nat.add(limit,11n),Loop.ops(),Loop.space(cap),Loop.rest(),ptr,xs,x,m,limit),done)

def bounded(+cap: Nat,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,
            rounds: {21n == Nat.add(limit,11n) : Nat},fit: G.Le(S.count(D.text(B.low(64n,x))),cap) & G.Le(S.count(D.text(B.low(64n,x))),cap)) ->
  {W.run_with(T.writer0(),Loop.params(cap,xs,x,ptr),m,limit) == Loop.result(xs,D.text(B.low(64n,x))) : S.Value}:
  (one,many) = fit
  +v = B.low(64n,x)
  +n = S.count(D.text(v))
  Equal.trans(S.Value,W.run_with(T.writer0(),Loop.params(cap,xs,x,ptr),m,limit),entry(cap,limit,ptr,xs,v,m),Loop.result(xs,D.text(v)),
    emitted(cap,limit,ptr,xs,x,m,G.chain(1n,n,cap,D.positive(v),one)),
    entered(cap,limit,ptr,xs,v,m,Loop.sized(cap,Nat.add(limit,11n),ptr,xs,v,m,limit,rounds,B.low_fits(64n,x),D.below(v,cap,many))))

def sized(+cap: Nat,+xs: List<&2,Nat>,+x: Nat,+ptr: Nat,+m: Nat,
          fit: G.Le(S.count(D.text(B.low(64n,x))),cap)) ->
  {W.run(T.writer0(),Loop.params(cap,xs,x,ptr),m) == S.Good{S.Buffer{xs,D.text(B.low(64n,x))}} : S.Value}:
  bounded(cap,10n,ptr,xs,x,m,{==},C.twice(S.count(D.text(B.low(64n,x))),1n+cap,fit))

# The body appends the decimal text and nothing else, at any address.
law correct:
  for +xs: List<&2,Nat>
  for +x: Nat
  for +ptr: Nat
  for +m: Nat
  {W.run(T.writer0(),Loop.frame(xs,x,ptr),m) == S.Good{S.Buffer{xs,D.text(B.low(64n,x))}} : S.Value}

def correct(xs,x,ptr,m):
  +x = x
  +v = B.low(64n,x)
  sized(T.writer_room0(),xs,x,ptr,m,G.chain(S.count(D.text(v)),20n,T.writer_room0(),D.bound(v),Unit{}))
