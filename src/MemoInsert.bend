import Base
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TwoBits.bend as U

# The whole result is observable, including the updated tag, unchanged
# neighbouring rows and the flags left by a hit or an invalidation.
def replace(+xs: List<&2,List<&2,Nat>>, +i: Nat, k: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,25n,B.value(U.patch(32n,B.low(5n,k),M.bits(xs,i),v)))

def result(xs: List<&2,List<&2,Nat>>, +i: Nat, k: Nat, v: Nat) -> S.Atom:
  M.owner(replace(M.clean(xs,i,i),i,k,v))

def packed(+xs: List<&2,List<&2,Nat>>, +i: Nat, k: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,25n,B.value(U.raw(32n,B.low(5n,k),M.bits(xs,i),v)))

def calculate(x: S.Value, +k: Nat, v: Nat) -> S.Value:
  mask = S.binary(S.ShiftLeft{32n},S.Exact{},S.word(3n),S.word(B.low(5n,k)))
  keep = S.binary(S.BitXor{32n},S.Exact{},mask,S.literal32([127n,127n,127n,127n,15n]))
  bits = S.binary(S.ShiftLeft{32n},S.Exact{},S.word(v),S.word(B.low(5n,k)))
  S.binary(S.BitOr{32n},S.Exact{},S.binary(S.BitAnd{32n},S.Exact{},x,keep),bits)

def assign(+p: S.Value, +i: Nat, k: Nat, v: Nat) -> S.Value:
  x = S.apply(~S.column,S.member(p,5n),S.apply(~S.pair,S.word(i),S.word(25n)))
  M.write(p,i,25n,calculate(x,k,v))

def after(prepare: S.Value, +i: Nat, +k: Nat, +v: Nat) -> S.Value:
  S.chain(prepare,+p => assign(p,i,k,v))

def update(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
           +ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {assign(S.Good{M.owner(xs)},i,k,v) == S.Good{M.owner(packed(xs,i,k,v))} : S.Value}:
  +p : S.Value = S.Good{M.owner(xs)}
  +value = B.value(U.raw(32n,B.low(5n,k),M.bits(xs,i),v))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},ok) :
    {M.write(p,i,25n,calculate(S.within(_,S.word(M.bits(xs,i))),k,v)) == S.Good{M.owner(packed(xs,i,k,v))} : S.Value}
  M.store(xs,i,25n,value,ok)

def rows(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +miss: Bool,
         same: {S.rows(ys) == S.rows(xs) : Nat}) ->
  {S.rows(Bool.pick(List<&2,List<&2,Nat>>,miss,ys,xs)) == S.rows(xs) : Nat}:
  match miss:
    case True{}: same
    case False{}: {==}

def size(+xs: List<&2,List<&2,Nat>>, +i: Nat, +tag: Nat) ->
  {S.rows(M.clean(xs,i,tag)) == S.rows(xs) : Nat}:
  rows(xs,M.reset(xs,i,tag),Nat.is_ne(M.tag(xs,i),tag),
    Equal.trans(Nat,S.rows(M.reset(xs,i,tag)),S.rows(S.replaced(xs,i,24n,tag)),S.rows(xs),
      M.length(S.replaced(xs,i,24n,tag),i,25n,0n),M.length(xs,i,24n,tag)))

def finish(+xs: List<&2,List<&2,Nat>>, +i: Nat, +tag: Nat, +k: Nat, +v: Nat, +p: S.Value,
           ready: {p == S.Good{M.owner(M.clean(xs,i,tag))} : S.Value},
           ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {after(p,i,k,v) == S.Good{M.owner(packed(M.clean(xs,i,tag),i,k,v))} : S.Value}:
  +ys = M.clean(xs,i,tag)
  %Equal.sym(S.Value,p,S.Good{M.owner(ys)},ready) :
    {after(_,i,k,v) == S.Good{M.owner(packed(ys,i,k,v))} : S.Value}
  update(ys,i,k,v,(%Equal.sym(Nat,S.rows(ys),S.rows(xs),size(xs,i,tag)) :
    {Nat.is_lt(i,_) == True{} : Bool} ok))

def exact(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat, +inside: Bool, +fits: Bool, negative: Bool,
          +range: {Nat.is_lt(i,S.rows(xs)) == inside : Bool},
          sign: {S.bit(Bool.not(Z.high(31n,i))) == S.bit(fits) : S.Value},
          ok: T.Active(M.valid(inside,fits))) ->
  {after(M.run(xs,i,inside,S.within(Bool.or(fits,negative),S.word(B.low(32n,i)))),i,k,v) ==
   S.Good{result(xs,i,k,v)} : S.Value}:
  match inside fits:
    case True{} True{}:
      +ys = M.clean(xs,i,i)
      +prior = M.bits(ys,i)
      %U.faithful(32n,B.low(5n,k),prior,v) :
        {after(M.run(xs,i,True{},S.word(B.low(32n,i))),i,k,v) ==
         S.Good{M.owner(S.replaced(ys,i,25n,B.value(_)))} : S.Value}
      finish(xs,i,i,k,v,M.run(xs,i,True{},S.word(B.low(32n,i))),
        M.exact(xs,i,True{},True{},False{},range,sign,ok),range)
    case True{} False{}: match ok:
    case False{} _: match ok:

def proof(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
          ok: {M.valid(Nat.is_lt(i,S.rows(xs)),Bool.not(Z.high(31n,i))) == S.bit(True{}) : S.Value}) ->
  {after(M.run(xs,i,Nat.is_lt(i,S.rows(xs)),S.cast32(S.Exact{},S.word(i))),i,k,v) ==
   S.Good{result(xs,i,k,v)} : S.Value}:
  +small = Bool.not(Z.high(31n,i))
  +inside = Nat.is_lt(i,S.rows(xs))
  exact(xs,i,k,v,inside,small,Nat.is_eq(B.extend(31n,32n,B.low(32n,i)),i),{==},{==},
    T.yes(M.valid(inside,small),ok))
