import Base
import ./Enlarge.bend as E
import ./LAWS.bend as L
import ./ListLinks.bend as Links
import ./RootKeys.bend as K
import ./RootTables.bend as T
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def save(+owner: S.Value, i: Nat, v: Nat) -> S.Value:
  S.chain(S.update(S.apply(~S.revise,S.member(owner,33n),
    S.Good{S.Pair{S.Word{i},S.Pair{S.Word{0n},S.Word{v}}}}),owner,33n),+w => w)

def extend(+xs: Rows(), size: S.Value, i: Nat, v: Nat) -> S.Value:
  resized = S.apply(~S.fit,S.table(xs),S.apply(~S.pair,size,S.Good{S.PendingRow{[L.missing()]}}))
  S.chain(S.update(resized,S.Good{L.record(xs)},33n),+owner => save(owner,i,v))

def allowed(+xs: Rows(), +i: Nat) -> S.Value:
  S.choose(S.bit(K.safe(i)),K.pass(xs,S.word(i)),S.bit(False{}))

def saved(+xs: Rows(), +i: Nat, +v: Nat, ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {save(S.Good{L.record(xs)},i,v) == S.Good{L.stored(xs,i,v)} : S.Value}:
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.table(S.replaced(xs,i,0n,v)),Links.allowed(xs,i,0n,v,ok)) :
    {S.chain(S.update(_,S.Good{L.record(xs)},33n),+w => w) == S.Good{L.stored(xs,i,v)} : S.Value}
  {==}

# On the growing path the signed test makes the index nonnegative and
# places it at or beyond the old end.
def not_less(order: Cmp, ok: {Cmp.is_ge(order) == True{} : Bool}) ->
  {Cmp.is_lt(order) == False{} : Bool}:
  match order:
    case LT{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))
    case EQ{}: {==}
    case GT{}: {==}

def past(negative: Bool, +i: Nat, +n: Nat, ok: {Cmp.is_ge(Z.order(negative,False{},i,n)) == True{} : Bool}) ->
  {negative == False{} : Bool} & {Nat.is_lt(i,n) == False{} : Bool}:
  match negative:
    case True{}: Empty.absurd({True{} == False{} : Bool} & {Nat.is_lt(i,n) == False{} : Bool},E.conflict(ok))
    case False{}: ({==},not_less(Nat.cmp(i,n),ok))

def extended(+xs: Rows(), +i: Nat, +v: Nat,
             past: {Z.high(63n,i) == False{} : Bool} & {Nat.is_lt(i,S.rows(xs)) == False{} : Bool},
             bounds: {K.safe(i) == True{} : Bool} & {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) ->
  {extend(xs,K.next(S.word(i)),i,v) == S.Good{L.stored(E.filled_rows(L.missing(),xs,1n+i),i,v)} : S.Value}:
  (positive,after) = past
  (safe,low) = bounds
  +n = S.rows(xs)
  +successor = E.successor(63n,i,positive)
  +more = E.beyond(n,i,after)
  +new = E.filled_rows(L.missing(),xs,1n+i)
  +goal : S.Value = S.Good{L.stored(new,i,v)}
  fits : {Z.high(32n,1n+i) == False{} : Bool} = %successor : {Z.high(32n,_) == False{} : Bool} low
  inside : {Nat.is_lt(i,S.rows(new)) == True{} : Bool} = %Equal.sym(Nat,S.rows(new),1n+i,T.size([L.missing()],xs,1n+i,more)) :
    {Nat.is_lt(i,_) == True{} : Bool} E.last(i)
  %Equal.sym(Bool,K.safe(i),True{},safe) :
    {extend(xs,S.checked(_,S.sum(64n,i,1n)),i,v) == goal : S.Value}
  %Equal.sym(Nat,S.sum(64n,i,1n),1n+i,successor) : {extend(xs,S.word(_),i,v) == goal : S.Value}
  %Equal.sym(S.Value,S.fit_rows(xs,1n+i,[L.missing()]),S.table(new),E.fit_one(L.missing(),xs,1n+i,fits,more)) :
    {S.chain(S.update(_,S.Good{L.record(xs)},33n),+owner => save(owner,i,v)) == goal : S.Value}
  saved(new,i,v,inside)

def grew(+xs: Rows(), +i: Nat, +v: Nat,
         at_end: {Cmp.is_ge(Z.compare(i,S.rows(xs))) == True{} : Bool}, limits: K.Facts(xs,i)) ->
  {extend(xs,K.next(S.word(i)),i,v) == S.Good{L.stored(E.filled_rows(L.missing(),xs,1n+i),i,v)} : S.Value}:
  (long,bounds) = limits
  +n = S.rows(xs)
  extended(xs,i,v,past(Z.high(63n,i),i,n,%long : {Cmp.is_ge(Z.order(Z.high(63n,i),_,i,n)) == True{} : Bool} at_end),bounds)

def checked(+b: Bool,+rest: S.Value, split: {b == True{} : Bool} & {rest == S.bit(True{}) : S.Value}) ->
  {rest == S.bit(True{}) : S.Value}:
  (_,ok) = split
  ok

def absent(+xs: Rows(), +i: Nat, +v: Nat, skip: Bool,
           at_end: {Cmp.is_ge(Z.compare(i,S.rows(xs))) == True{} : Bool},
           ok: {S.choose(S.bit(skip),S.bit(True{}),allowed(xs,i)) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(skip),S.Good{L.record(xs)},extend(xs,K.next(S.word(i)),i,v)) ==
   S.Good{Bool.pick(S.Atom,skip,L.record(xs),L.stored(E.filled_rows(L.missing(),xs,1n+i),i,v))} : S.Value}:
  match skip:
    case True{}: {==}
    case False{}:
      +rest = K.pass(xs,S.word(i))
      grew(xs,i,v,at_end,K.facts(xs,i,checked(K.safe(i),rest,K.split(K.safe(i),rest,ok))))

def select(+xs: Rows(), +i: Nat, +v: Nat, grow: Bool, +skip: Bool,
           same: {Cmp.is_ge(Z.compare(i,S.rows(xs))) == grow : Bool},
           ok: {S.choose(S.bit(grow),S.choose(S.bit(skip),S.bit(True{}),allowed(xs,i)),
             S.bit(Nat.is_lt(i,S.rows(xs)))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(grow),S.choose(S.bit(skip),S.Good{L.record(xs)},extend(xs,K.next(S.word(i)),i,v)),
     save(S.Good{L.record(xs)},i,v)) ==
   S.Good{Bool.pick(S.Atom,grow,
     Bool.pick(S.Atom,skip,L.record(xs),L.stored(E.filled_rows(L.missing(),xs,1n+i),i,v)),L.stored(xs,i,v))} : S.Value}:
  match grow:
    case True{}: absent(xs,i,v,skip,same,ok)
    case False{}: saved(xs,i,v,K.holds(Nat.is_lt(i,S.rows(xs)),ok))

def L.assigned(xs,node,proof,ok):
  +i = S.bits64(node)
  +v = S.bits64(proof)
  select(xs,i,v,Cmp.is_ge(Z.compare(i,S.rows(xs))),S.negative_equal(1n,v),{==},ok)

def Safety.total(xs,node,proof,ok):
  +xs = xs
  +node = node
  +proof = proof
  (L.final(xs,S.bits64(node),S.bits64(proof)),L.assigned(xs,node,proof,ok))

def Safety.satisfiable():
  ([[0n]],(0n,(1n,{==})))
