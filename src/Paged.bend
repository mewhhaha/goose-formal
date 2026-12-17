import Base
import ./Bits.bend as B
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# The page directory and the backing store are independent i32 slices.
def extend(x: Nat) -> Nat:
  B.extend(31n,32n,x)

def raw(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def at(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  extend(raw(xs,i))

def miss() -> S.Value:
  S.boundary(True{},0n)

def start(neg: Bool, past: Bool, found: S.Value) -> S.Value:
  S.choose(S.bit(neg),miss(),S.choose(S.bit(past),miss(),found))

def finish(absent: Bool, safe: Bool, inside: Bool, answer: Nat) -> S.Value:
  S.choose(S.bit(absent),miss(),S.within(safe,S.within(inside,S.word(answer))))

def check(policy: S.Policy, safe: Bool) -> Bool:
  match policy:
    case S.Exact{}: safe
    case S.Modulo{m}: True{}

def loc(+x: Nat, +y: Nat) -> Nat:
  S.sum(64n,x,y)

def fits(x: Nat, y: Nat) -> Bool:
  S.safe(S.Plus{},63n,x,y)

def lookup(+d: List<&2,List<&2,Nat>>, +p: List<&2,List<&2,Nat>>, +k: Nat, policy: S.Policy) -> S.Value:
  +page = S.signed_shift(k,10n)
  +off = at(d,page)
  +slot = B.masked(64n,k,1023n)
  +i = loc(off,slot)
  start(Cmp.is_lt(Z.compare(k,0n)),Cmp.is_ge(Z.compare(page,S.rows(d))),
    S.within(Nat.is_lt(page,S.rows(d)),finish(Cmp.is_lt(Z.compare(off,0n)),check(policy,fits(off,slot)),
      Nat.is_lt(i,S.rows(p)),at(p,i))))

def read(p: List<&2,List<&2,Nat>>, i: S.Value) -> S.Value:
  S.widen32(S.apply(~S.column,S.table(p),S.apply(~S.pair,i,S.word(0n))))

def offset(inside: Bool, v: Nat) -> S.Value:
  S.widen32(S.within(inside,S.word(v)))

def pool(+p: List<&2,List<&2,Nat>>, +v: S.Value, y: Nat, +policy: S.Policy) -> S.Value:
  S.seq(v,S.choose(S.binary(S.SignedLt{},policy,v,S.word(0n)),miss(),
    read(p,S.calculate(S.Plus{},False{},policy,v,S.word(y)))))

def source(+d: List<&2,List<&2,Nat>>, p: List<&2,List<&2,Nat>>, +k: Nat, policy: S.Policy) -> S.Value:
  +page = S.signed_shift(k,10n)
  start(Cmp.is_lt(Z.compare(k,0n)),Cmp.is_ge(Z.compare(page,S.rows(d))),
    pool(p,offset(Nat.is_lt(page,S.rows(d)),raw(d,page)),B.masked(64n,k,1023n),policy))

def widened(+inbounds: Bool, +v: Nat) ->
  {offset(inbounds,v) == S.within(inbounds,S.word(extend(v))) : S.Value}:
  match inbounds:
    case True{}: {==}
    case False{}: {==}

def loaded(+p: List<&2,List<&2,Nat>>, +policy: S.Policy, +safe: Bool, +i: Nat) ->
  {read(p,S.decide(False{},policy,safe,i)) ==
   S.within(check(policy,safe),S.within(Nat.is_lt(i,S.rows(p)),S.word(at(p,i)))) : S.Value}:
  match policy safe:
    case S.Exact{} False{}: {==}
    case S.Exact{} True{}: widened(Nat.is_lt(i,S.rows(p)),raw(p,i))
    case S.Modulo{m} _: widened(Nat.is_lt(i,S.rows(p)),raw(p,i))

def fetched(+p: List<&2,List<&2,Nat>>, +inside: Bool, +v: Nat, +y: Nat, +policy: S.Policy) ->
  {pool(p,offset(inside,v),y,policy) ==
   S.within(inside,finish(Cmp.is_lt(Z.compare(extend(v),0n)),check(policy,fits(extend(v),y)),
     Nat.is_lt(loc(extend(v),y),S.rows(p)),at(p,loc(extend(v),y)))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +x = extend(v)
      %loaded(p,policy,fits(x,y),loc(x,y)) :
        {pool(p,S.word(x),y,policy) == S.choose(S.bit(Cmp.is_lt(Z.compare(x,0n))),miss(),_) : S.Value}
      {==}

def resolves(+d: List<&2,List<&2,Nat>>, +p: List<&2,List<&2,Nat>>, +k: Nat, +policy: S.Policy) ->
  {source(d,p,k,policy) == lookup(d,p,k,policy) : S.Value}:
  +page = S.signed_shift(k,10n)
  %fetched(p,Nat.is_lt(page,S.rows(d)),raw(d,page),B.masked(64n,k,1023n),policy) :
    {source(d,p,k,policy) == start(Cmp.is_lt(Z.compare(k,0n)),Cmp.is_ge(Z.compare(page,S.rows(d))),_) : S.Value}
  {==}

# The contract accepts exactly those executions that produce a value.
# In particular, a negative directory entry needs no backing store.
def returns(v: S.Value) -> Bool:
  match v:
    case S.Good{x}: True{}
    case S.Fault{}: False{}

def accepts(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{True{}}}: True{}
    case _: False{}

def Defined(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def defined(+v: S.Value, ok: {returns(v) == True{} : Bool}) -> R.Defined(v):
  match v:
    case S.Good{x}: Unit{}
    case S.Fault{}:
      %Equal.sym(Bool,False{},True{},ok) : Defined(_) Unit{}

def admitted(+v: S.Value, +predicate: S.Value, same: {returns(v) == accepts(predicate) : Bool},
    proof: {predicate == S.bit(True{}) : S.Value}) -> R.Defined(v):
  defined(v,Equal.trans(Bool,returns(v),accepts(predicate),True{},same,
    %Equal.sym(S.Value,predicate,S.bit(True{}),proof) : {accepts(_) == True{} : Bool}
    {==}))

def bounds(negative: Bool, past: Bool, inside: Bool, tail: S.Value) -> S.Value:
  S.choose(S.bit(negative),S.bit(True{}),S.choose(S.bit(past),S.bit(True{}),
    S.choose(S.bit(inside),tail,S.bit(False{}))))

def enough(+v: S.Value, y: Nat, n: Nat) -> S.Value:
  sum = S.calculate(S.Plus{},False{},S.Exact{},v,S.word(y))
  S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),
    S.binary(S.Lt{},S.Exact{},sum,S.word(n)))

def entry(+d: List<&2,List<&2,Nat>>, p: List<&2,List<&2,Nat>>, +k: Nat) -> S.Value:
  +page = S.signed_shift(k,10n)
  +inside = Nat.is_lt(page,S.rows(d))
  bounds(Cmp.is_lt(Z.compare(k,0n)),Cmp.is_ge(Z.compare(page,S.rows(d))),inside,
    enough(offset(inside,raw(d,page)),B.masked(64n,k,1023n),S.rows(p)))

def exact_read(+inside: Bool, +x: Nat) ->
  {returns(S.within(inside,S.word(x))) == accepts(S.bit(inside)) : Bool}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def exact_end(+neg: Bool, +safe: Bool, +i: Nat, +n: Nat, +x: Nat) ->
  {returns(finish(neg,safe,Nat.is_lt(i,n),x)) ==
   accepts(S.choose(S.bit(neg),S.bit(True{}),S.binary(S.Lt{},S.Exact{},S.checked(safe,i),S.word(n)))) : Bool}:
  match neg safe:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}:
      exact_read(Nat.is_lt(i,n),x)

def exact_dir(+neg: Bool, +past: Bool, +inside: Bool, +v: Nat, +y: Nat, +n: Nat, +answer: Nat) ->
  {returns(start(neg,past,S.within(inside,finish(Cmp.is_lt(Z.compare(extend(v),0n)),fits(extend(v),y),
       Nat.is_lt(loc(extend(v),y),n),answer)))) ==
   accepts(bounds(neg,past,inside,enough(offset(inside,v),y,n))) : Bool}:
  match neg past inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}:
      +x = extend(v)
      exact_end(Cmp.is_lt(Z.compare(x,0n)),fits(x,y),loc(x,y),n,answer)

def exact(+d: List<&2,List<&2,Nat>>, +p: List<&2,List<&2,Nat>>, +k: Nat) ->
  {returns(lookup(d,p,k,S.Exact{})) == accepts(entry(d,p,k)) : Bool}:
  +page = S.signed_shift(k,10n)
  +slot = B.masked(64n,k,1023n)
  exact_dir(Cmp.is_lt(Z.compare(k,0n)),Cmp.is_ge(Z.compare(page,S.rows(d))),Nat.is_lt(page,S.rows(d)),
    raw(d,page),slot,S.rows(p),at(p,loc(at(d,page),slot)))

# The optimized body branches on the opposite comparisons at both levels.
def machine_tail(sign: Cmp, +order: Cmp, x: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),S.word(x),S.Fault{})),miss())

def bottom(+sign: Cmp, +order: Cmp, +x: Nat) ->
  {machine_tail(sign,order,x) == finish(Cmp.is_lt(sign),True{},Cmp.is_lt(order),x) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def machine_head(sign: Cmp, limit: Cmp, inside: Bool, tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),S.choose(S.bit(Cmp.is_lt(limit)),
    S.choose(S.bit(inside),tail,S.Fault{}),miss()),miss())

def first(+sign: Cmp, +limit: Cmp, +inside: Bool, +tail: S.Value) ->
  {machine_head(sign,limit,inside,tail) ==
   start(Cmp.is_lt(sign),Cmp.is_ge(limit),S.within(inside,tail)) : S.Value}:
  match sign limit inside:
    case LT{} _ _: {==}
    case EQ{} GT{} _: {==}
    case EQ{} EQ{} _: {==}
    case GT{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: {==}
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: {==}

def machine(+d: List<&2,List<&2,Nat>>, +p: List<&2,List<&2,Nat>>, +k: Nat) -> S.Value:
  +page = S.signed_shift(k,10n)
  +off = at(d,page)
  +i = loc(off,B.masked(64n,k,1023n))
  machine_head(Z.compare(k,0n),Z.compare(page,S.rows(d)),Nat.is_lt(page,S.rows(d)),
    machine_tail(Z.compare(off,0n),Nat.cmp(i,S.rows(p)),at(p,i)))

def execution(+d: List<&2,List<&2,Nat>>, +p: List<&2,List<&2,Nat>>, +k: Nat, +m: Nat) ->
  {machine(d,p,k) == source(d,p,k,S.Modulo{m}) : S.Value}:
  +page = S.signed_shift(k,10n)
  +off = at(d,page)
  +i = loc(off,B.masked(64n,k,1023n))
  +sign = Z.compare(k,0n)
  +limit = Z.compare(page,S.rows(d))
  +inside = Nat.is_lt(page,S.rows(d))
  +order = Nat.cmp(i,S.rows(p))
  +policy : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,source(d,p,k,policy),lookup(d,p,k,policy),resolves(d,p,k,policy)) :
    {machine(d,p,k) == _ : S.Value}
  %bottom(Z.compare(off,0n),order,at(p,i)) :
    {machine(d,p,k) == start(Cmp.is_lt(sign),Cmp.is_ge(limit),S.within(inside,_)) : S.Value}
  first(sign,limit,inside,machine_tail(Z.compare(off,0n),order,at(p,i)))
