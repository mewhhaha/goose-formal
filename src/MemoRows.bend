import Base
import ./Bits.bend as B
import ./ListLinks.bend as L
import ./Positive.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# An existing-row write preserves the number of rows. The next write
# can therefore use the same bounds evidence, even for the same index.
def length(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Nat) ->
  {S.rows(S.replaced(xs,i,k,v)) == S.rows(xs) : Nat}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> +t 1n+n:
      %length(t,n,k,v) : {1n+S.rows(S.replaced(t,n,k,v)) == 1n+_ : Nat}
      {==}

def owner(xs: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{5n,S.Table{xs},S.EmptyRecord{}}

def write(+p: S.Value, i: Nat, k: Nat, v: S.Value) -> S.Value:
  change = S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(k),v))
  S.update(S.apply(~S.revise,S.member(p,5n),change),p,5n)

def store(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
          ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {write(S.Good{owner(xs)},i,k,S.word(v)) == S.Good{owner(S.replaced(xs,i,k,v))} : S.Value}:
  %L.allowed(xs,i,k,v,ok) :
    {S.update(S.set_row(xs,i,k,v),S.Good{owner(xs)},5n) == S.update(_,S.Good{owner(xs)},5n) : S.Value}
  {==}

def tag(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),24n)

def bits(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),25n)

def reset(xs: List<&2,List<&2,Nat>>, +i: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(S.replaced(xs,i,24n,v),i,25n,0n)

def clean(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,Nat.is_ne(tag(xs,i),v),reset(xs,i,v),xs)

def invalidate(xs: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  S.chain(write(S.Good{owner(xs)},i,24n,v),+p => write(p,i,25n,S.word(0n)))

def cleared(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
            +ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {invalidate(xs,i,S.word(v)) == S.Good{owner(reset(xs,i,v))} : S.Value}:
  +ys = S.replaced(xs,i,24n,v)
  %Equal.sym(S.Value,write(S.Good{owner(xs)},i,24n,S.word(v)),S.Good{owner(ys)},store(xs,i,24n,v,ok)) :
    {S.chain(_,+p => write(p,i,25n,S.word(0n))) == S.Good{owner(reset(xs,i,v))} : S.Value}
  store(ys,i,25n,0n,Equal.trans(Bool,Nat.is_lt(i,S.rows(ys)),Nat.is_lt(i,S.rows(xs)),True{},
    (%length(xs,i,24n,v) : {Nat.is_lt(i,S.rows(ys)) == Nat.is_lt(i,_) : Bool} {==}),ok))

def select(+miss: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: S.Value,
           ok: {r == S.Good{owner(ys)} : S.Value}) ->
  {S.choose(S.bit(miss),r,S.Good{owner(xs)}) ==
   S.Good{owner(Bool.pick(List<&2,List<&2,Nat>>,miss,ys,xs))} : S.Value}:
  match miss:
    case True{}: ok
    case False{}: {==}

def run(+xs: List<&2,List<&2,Nat>>, +i: Nat, inside: Bool, +v: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(tag(xs,i))),v),
    invalidate(xs,i,v),S.Good{owner(xs)})

def ready(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
          ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {run(xs,i,True{},S.word(v)) == S.Good{owner(clean(xs,i,v))} : S.Value}:
  select(Nat.is_ne(tag(xs,i),v),xs,reset(xs,i,v),invalidate(xs,i,S.word(v)),cleared(xs,i,v,ok))

def valid(a: Bool, b: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(b),S.bit(False{}))

def exact(+xs: List<&2,List<&2,Nat>>, +i: Nat, +inside: Bool, +fits: Bool, negative: Bool,
          range: {Nat.is_lt(i,S.rows(xs)) == inside : Bool},
          sign: {S.bit(Bool.not(Z.high(31n,i))) == S.bit(fits) : S.Value},
          ok: T.Active(valid(inside,fits))) ->
  {run(xs,i,inside,S.within(Bool.or(fits,negative),S.word(B.low(32n,i)))) ==
   S.Good{owner(clean(xs,i,i))} : S.Value}:
  match inside fits:
    case True{} True{}:
      %Equal.sym(Nat,B.low(32n,i),i,B.recover(32n,i,P.extend(31n,i,P.below(31n,i,sign)))) :
        {run(xs,i,True{},S.word(_)) == S.Good{owner(clean(xs,i,i))} : S.Value}
      ready(xs,i,i,range)
    case True{} False{}: match ok:
    case False{} _: match ok:
