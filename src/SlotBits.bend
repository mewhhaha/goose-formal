import Base
import ./Bits.bend as B
import ./LiveCell.bend as V
import ./PairWrites.bend as P
import ./Revision.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./Trailing.bend as D

# A record holds a bitmap, a scalar and a borrowed table of signed slots.
# The slot of a key selects the bit that changes. A missing key or a
# negative slot leaves the bitmap alone.
def record(xs: List<&2,List<&2,Nat>>, last: Nat, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{1n,S.Table{xs},S.Field{2n,S.Word{last},S.Field{4n,S.Table{ys},S.EmptyRecord{}}}}

def slot(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  B.extend(31n,32n,P.cell(ys,i))

def side(live: Bool) -> P.Edit:
  match live:
    case True{}: P.Mark{}
    case False{}: P.Clear{}

# a orders the key against zero and b against the length, both signed.
# e is the unsigned bounds check. c is the sign of the slot.
def applies(a: Cmp, b: Cmp, c: Cmp) -> Bool:
  Bool.and(Bool.and(Cmp.is_ge(a),Cmp.is_lt(b)),Cmp.is_ge(c))

def shifted(p: S.Policy, v: S.Value) -> S.Value:
  S.binary(S.ShiftLeft{64n},S.Exact{},S.word(1n),S.apply(~S.narrow,S.word(6n),
    S.checked_signed(p,6n,S.binary(S.BitAnd{64n},S.Exact{},v,S.word(63n)))))

def store(+live: Bool, +xs: List<&2,List<&2,Nat>>, +old: S.Value, +v: S.Value, +x: S.Value) -> S.Value:
  +at = S.apply(~S.shr_signed,v,S.word(6n))
  +word = S.apply(~S.column,S.table(xs),S.apply(~S.pair,at,S.word(0n)))
  S.choose(S.bit(live),
    S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,at,S.apply(~S.pair,S.word(0n),S.binary(S.BitOr{64n},S.Exact{},word,x)))),old,1n),
    S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,at,S.apply(~S.pair,S.word(0n),S.binary(S.AndNot64{},S.Exact{},word,x)))),old,1n))

def model(p: S.Policy, +a: Cmp, +b: Cmp, +e: Cmp, +live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +old : S.Value = S.Good{record(xs,i,ys)}
  S.choose(S.choose(S.bit(Cmp.is_ge(a)),S.bit(Cmp.is_lt(b)),S.bit(False{})),
    S.bind(S.widen32(S.within(Cmp.is_lt(e),S.word(P.cell(ys,i)))),+v =>
      S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.bind(shifted(p,v),+x => store(live,xs,old,v,x)),old)),old)

def new(+live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat) -> S.Value:
  S.Good{record(P.edited(side(live),xs,j,x),i,ys)}

def machine(+a: Cmp, +b: Cmp, +e: Cmp, +c: Cmp, +live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat) -> S.Value:
  +old : S.Value = S.Good{record(xs,i,ys)}
  +d = Nat.cmp(j,S.rows(xs))
  S.choose(S.bit(Cmp.is_lt(a)),old,S.choose(S.bit(Cmp.is_ge(b)),old,P.guard(e,S.choose(S.bit(Cmp.is_lt(c)),old,
    S.choose(S.bit(Bool.not(live)),P.guard(d,new(False{},xs,ys,i,j,x)),P.guard(d,new(True{},xs,ys,i,j,x)))))))

def placed(ok: Bool, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {S.within(ok,S.Good{record(zs,i,ys)}) == S.update(S.within(ok,S.table(zs)),S.Good{record(xs,i,ys)},1n) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def edits(+e: P.Edit, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat) ->
  {P.guard(Nat.cmp(j,S.rows(xs)),S.Good{record(P.edited(e,xs,j,x),i,ys)}) ==
   S.update(P.edit(e,S.table(xs),j,x),S.Good{record(xs,i,ys)},1n) : S.Value}:
  +zs = P.edited(e,xs,j,x)
  +out : S.Value = S.Good{record(zs,i,ys)}
  +d = Nat.cmp(j,S.rows(xs))
  %P.stored(e,xs,j,x) : {P.guard(d,out) == S.update(_,S.Good{record(xs,i,ys)},1n) : S.Value}
  Equal.trans(S.Value,P.guard(d,out),S.within(Cmp.is_lt(d),out),S.update(S.within(Cmp.is_lt(d),S.table(zs)),S.Good{record(xs,i,ys)},1n),
    P.gate(d,out),placed(Cmp.is_lt(d),zs,xs,ys,i))

def written(live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +x: Nat) ->
  {S.choose(S.bit(Bool.not(live)),P.guard(Nat.cmp(P.group(v),S.rows(xs)),new(False{},xs,ys,i,P.group(v),x)),
     P.guard(Nat.cmp(P.group(v),S.rows(xs)),new(True{},xs,ys,i,P.group(v),x))) ==
   store(live,xs,S.Good{record(xs,i,ys)},S.word(v),S.word(x)) : S.Value}:
  match live:
    case True{}: edits(P.Mark{},xs,ys,i,P.group(v),x)
    case False{}: edits(P.Clear{},xs,ys,i,P.group(v),x)

def tested(+c: Cmp, +live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +x: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(c)),S.Good{record(xs,i,ys)},
     S.choose(S.bit(Bool.not(live)),P.guard(Nat.cmp(P.group(v),S.rows(xs)),new(False{},xs,ys,i,P.group(v),x)),
       P.guard(Nat.cmp(P.group(v),S.rows(xs)),new(True{},xs,ys,i,P.group(v),x)))) ==
   S.choose(S.bit(Cmp.is_ge(c)),store(live,xs,S.Good{record(xs,i,ys)},S.word(v),S.word(x)),S.Good{record(xs,i,ys)}) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: written(live,xs,ys,i,v,x)
    case GT{}: written(live,xs,ys,i,v,x)

def compiled(+a: Cmp, +b: Cmp, +e: Cmp, +live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat) ->
  {machine(a,b,e,Z.compare(slot(ys,i),0n),live,xs,ys,i,P.group(slot(ys,i)),V.mask(slot(ys,i))) == model(S.Modulo{m},a,b,e,live,xs,ys,i) : S.Value}:
  match a b e:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} EQ{}: {==}
    case EQ{} LT{} GT{}: {==}
    case GT{} LT{} EQ{}: {==}
    case GT{} LT{} GT{}: {==}
    case EQ{} LT{} LT{}: tested(Z.compare(slot(ys,i),0n),live,xs,ys,i,slot(ys,i),V.mask(slot(ys,i)))
    case GT{} LT{} LT{}: tested(Z.compare(slot(ys,i),0n),live,xs,ys,i,slot(ys,i),V.mask(slot(ys,i)))

# The entry condition only constrains a slot that is used.
def allowed(+a: Cmp, +b: Cmp, +e: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +v = S.widen32(S.within(Cmp.is_lt(e),S.word(P.cell(ys,i))))
  S.choose(S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(a)),S.bit(Cmp.is_ge(b))),S.bit(True{}),
    S.choose(S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),S.bit(True{}),
      S.binary(S.Lt{},S.Exact{},S.apply(~S.shr_signed,v,S.word(6n)),S.length(S.table(xs)))))

def result(held: Bool, +live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Atom:
  record(Bool.pick(List<&2,List<&2,Nat>>,held,P.edited(side(live),xs,P.group(v),V.mask(v)),xs),i,ys)

def kept(live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat,
         inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  {S.choose(S.bit(live),S.update(P.edit(P.Mark{},S.table(xs),j,x),S.Good{record(xs,i,ys)},1n),
     S.update(P.edit(P.Clear{},S.table(xs),j,x),S.Good{record(xs,i,ys)},1n)) == new(live,xs,ys,i,j,x) : S.Value}:
  match live:
    case True{}:
      %P.stored(P.Mark{},xs,j,x) : {S.update(_,S.Good{record(xs,i,ys)},1n) == new(True{},xs,ys,i,j,x) : S.Value}
      %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},inside) :
        {S.update(S.within(_,S.table(P.edited(P.Mark{},xs,j,x))),S.Good{record(xs,i,ys)},1n) == new(True{},xs,ys,i,j,x) : S.Value}
      {==}
    case False{}:
      %P.stored(P.Clear{},xs,j,x) : {S.update(_,S.Good{record(xs,i,ys)},1n) == new(False{},xs,ys,i,j,x) : S.Value}
      %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},inside) :
        {S.update(S.within(_,S.table(P.edited(P.Clear{},xs,j,x))),S.Good{record(xs,i,ys)},1n) == new(False{},xs,ys,i,j,x) : S.Value}
      {==}

# A masked index always fits the six bits of a shift count.
def count(+k: Nat) ->
  {S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,k,63n))) == S.word(B.masked(64n,k,63n)) : S.Value}:
  %D.count(k) : {S.within(Bool.not(_),S.word(B.masked(64n,k,63n))) == S.word(B.masked(64n,k,63n)) : S.Value}
  {==}

def ready(first: S.Value, +live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  S.bind(S.binary(S.ShiftLeft{64n},S.Exact{},S.word(1n),S.apply(~S.narrow,S.word(6n),first)),+x =>
    store(live,xs,S.Good{record(xs,i,ys)},S.word(v),x))

def reached(+live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
            inside: {S.bit(Nat.is_lt(P.group(v),S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {S.bind(shifted(S.Exact{},S.word(v)),+x => store(live,xs,S.Good{record(xs,i,ys)},S.word(v),x)) ==
   new(live,xs,ys,i,P.group(v),V.mask(v)) : S.Value}:
  %Equal.sym(S.Value,S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,v,63n))),S.word(B.masked(64n,v,63n)),count(v)) :
    {ready(_,live,xs,ys,i,v) == new(live,xs,ys,i,P.group(v),V.mask(v)) : S.Value}
  kept(live,xs,ys,i,P.group(v),V.mask(v),R.bound(Nat.is_lt(P.group(v),S.rows(xs)),inside))

def signs(+c: Cmp, +live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
          ok: {S.choose(S.bit(Cmp.is_lt(c)),S.bit(True{}),S.bit(Nat.is_lt(P.group(v),S.rows(xs)))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(c)),S.bind(shifted(S.Exact{},S.word(v)),+x => store(live,xs,S.Good{record(xs,i,ys)},S.word(v),x)),
     S.Good{record(xs,i,ys)}) == S.Good{result(Cmp.is_ge(c),live,xs,ys,i,v)} : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: reached(live,xs,ys,i,v,ok)
    case GT{}: reached(live,xs,ys,i,v,ok)

def faults(+live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +a: Cmp, ok: {S.Fault{} == S.bit(True{}) : S.Value}) ->
  {S.Fault{} == S.Good{result(applies(a,LT{},Z.compare(slot(ys,i),0n)),live,xs,ys,i,slot(ys,i))} : S.Value}:
  Empty.absurd({S.Fault{} == S.Good{result(applies(a,LT{},Z.compare(slot(ys,i),0n)),live,xs,ys,i,slot(ys,i))} : S.Value},T.yes(S.Fault{},ok))

def closed(+a: Cmp, +b: Cmp, +e: Cmp, +live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
           ok: {allowed(a,b,e,xs,ys,i) == S.bit(True{}) : S.Value}) ->
  {model(S.Exact{},a,b,e,live,xs,ys,i) ==
   S.Good{result(applies(a,b,Z.compare(slot(ys,i),0n)),live,xs,ys,i,slot(ys,i))} : S.Value}:
  match a b e:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} LT{}: signs(Z.compare(slot(ys,i),0n),live,xs,ys,i,slot(ys,i),ok)
    case GT{} LT{} LT{}: signs(Z.compare(slot(ys,i),0n),live,xs,ys,i,slot(ys,i),ok)
    case EQ{} LT{} EQ{}: faults(live,xs,ys,i,EQ{},ok)
    case EQ{} LT{} GT{}: faults(live,xs,ys,i,EQ{},ok)
    case GT{} LT{} EQ{}: faults(live,xs,ys,i,GT{},ok)
    case GT{} LT{} GT{}: faults(live,xs,ys,i,GT{},ok)
