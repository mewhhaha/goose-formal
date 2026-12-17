import Base
import ./Bits.bend as B
import ./Memo.bend as M
import ./Query.bend as Q
import ./Revision.bend as V
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# Each cached word uses a signed key above the low sixteen bits.
def left(x: Nat, k: Nat) -> Nat:
  B.low(64n,B.shift(k,x))

def combine(old: Nat, +k: Nat, bits: Nat) -> Nat:
  clear = B.xor_negative(left(3n,k),0n)
  B.word_or(64n,B.masked(64n,old,clear),left(bits,k))

def base(miss: Bool, old: Nat, tag: Nat) -> Nat:
  Bool.pick(Nat,miss,left(tag,16n),old)

def packed(+old: Nat, +tag: Nat, count: Nat, bits: Nat) -> Nat:
  miss = Nat.is_ne(S.signed_shift(old,16n),tag)
  combine(base(miss,old,tag),B.low(6n,count),bits)

def prior(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),23n)

def store(+xs: List<&2,List<&2,Nat>>, i: Nat, +shift: S.Value, old: S.Value, bits: Nat) -> S.Value:
  mask = S.binary(S.ShiftLeft{64n},S.Exact{},S.word(3n),shift)
  keep = S.binary(S.BitAnd{64n},S.Exact{},old,S.binary(S.BitXor{64n},S.Exact{},mask,S.boundary(True{},0n)))
  field = S.binary(S.ShiftLeft{64n},S.Exact{},S.word(bits),shift)
  v = S.binary(S.BitOr{64n},S.Exact{},keep,field)
  S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(23n),v))),
    S.Good{V.owner(5n,xs)},5n)

def update(xs: List<&2,List<&2,Nat>>, i: Nat, tag: S.Value, count: S.Value, bits: Nat,
           memo: S.Value, policy: S.Policy) -> S.Value:
  +tag = tag
  S.bind(memo,+old =>
    S.bind(S.choose(S.binary(S.Ne{},S.Exact{},S.apply(~S.shr_signed,old,S.word(16n)),tag),
      S.binary(S.ShiftLeft{64n},S.Exact{},tag,S.word(16n)),old),+cur =>
    S.bind(count,+k => store(xs,i,S.apply(~S.narrow,S.word(6n),S.checked_signed(policy,6n,k)),cur,bits))))

def select(+miss: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +old: Nat, +tag: Nat, +k: Nat, +bits: Nat) ->
  {S.bind(S.choose(S.bit(miss),S.word(left(tag,16n)),S.word(old)),+cur =>
     store(xs,i,S.word(k),cur,bits)) ==
   V.change(5n,xs,i,23n,combine(base(miss,old,tag),k,bits)) : S.Value}:
  match miss:
    case True{}: {==}
    case False{}: {==}

def checked(+inside: Bool, +increment: Bool, +double: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat,
            +old: Nat, +tag: Nat, +count: Nat, +bits: Nat,
            ok: T.Active(M.permitted(inside,increment,double,count))) ->
  {update(xs,i,S.checked(increment,tag),S.checked(double,count),bits,
     S.within(inside,S.word(old)),S.Exact{}) ==
    V.change(5n,xs,i,23n,packed(old,tag,count,bits)) : S.Value}:
  match inside increment double:
    case True{} True{} True{}:
      +small = Bool.not(Z.high(6n,count))
      valid : T.Active(S.bit(small)) = %Equal.sym(Bool,small,Nat.is_lt(count,64n),Z.within(6n,count)) :
        T.Active(S.bit(_)) ok
      %Equal.sym(S.Value,S.within(small,S.word(count)),S.word(count),M.in_range(small,count,valid)) :
        {S.bind(S.choose(S.bit(Nat.is_ne(S.signed_shift(old,16n),tag)),S.word(left(tag,16n)),S.word(old)),
          +cur => store(xs,i,S.apply(~S.narrow,S.word(6n),_),cur,bits)) ==
          V.change(5n,xs,i,23n,packed(old,tag,count,bits)) : S.Value}
      select(Nat.is_ne(S.signed_shift(old,16n),tag),xs,i,old,tag,B.low(6n,count),bits)
    case True{} True{} False{}: match ok:
    case True{} False{} _: match ok:
    case False{} _ _: match ok:

def inside(+test: Bool, +a: Bool, +b: Bool, +k: Nat,
           ok: T.Active(M.permitted(test,a,b,k))) -> {test == True{} : Bool}:
  match test:
    case True{}: {==}
    case False{}: match ok:

def requires(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, frozen: Bool) -> S.Value:
  S.choose(S.bit(frozen),S.bit(True{}),M.permitted(Nat.is_lt(i,S.rows(xs)),S.safe(S.Plus{},63n,i,1n),
    S.safe(S.Plus{},63n,p,p),S.sum(64n,p,p)))

def revised(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, bits: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,23n,packed(prior(xs,i),S.sum(64n,i,1n),S.sum(64n,p,p),bits))

def result(+xs: List<&2,List<&2,Nat>>, i: Nat, p: Nat, bits: Nat, frozen: Bool) -> S.Atom:
  Bool.pick(S.Atom,frozen,V.owner(5n,xs),V.owner(5n,revised(xs,i,p,bits)))

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, bits: Nat, frozen: Bool, +policy: S.Policy) -> S.Value:
  S.choose(S.bit(frozen),S.Good{V.owner(5n,xs)},update(xs,i,
    S.calculate(S.Plus{},False{},policy,S.word(i),S.word(1n)),
    S.calculate(S.Plus{},False{},policy,S.word(p),S.word(p)),bits,
    S.within(Nat.is_lt(i,S.rows(xs)),S.word(prior(xs,i))),policy))

def correct(+frozen: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +bits: Nat,
            +ok: {requires(xs,i,p,frozen) == S.bit(True{}) : S.Value}) ->
  {source(xs,i,p,bits,frozen,S.Exact{}) == S.Good{result(xs,i,p,bits,frozen)} : S.Value}:
  match frozen:
    case True{}: {==}
    case False{}:
      +within = Nat.is_lt(i,S.rows(xs))
      +a = S.safe(S.Plus{},63n,i,1n)
      +b = S.safe(S.Plus{},63n,p,p)
      +tag = S.sum(64n,i,1n)
      +k = S.sum(64n,p,p)
      +old = prior(xs,i)
      %V.write(5n,xs,i,23n,packed(old,tag,k,bits),inside(within,a,b,k,T.yes(requires(xs,i,p,False{}),ok))) :
        {source(xs,i,p,bits,False{},S.Exact{}) == _ : S.Value}
      checked(within,a,b,xs,i,old,tag,k,bits,T.yes(requires(xs,i,p,False{}),ok))

def payload(v: Bool) -> Nat:
  Bool.pick(Nat,v,3n,1n)

def pair(v: Bool, out: S.Value) -> S.Value:
  S.chain(out,+rec => S.apply(~S.pair,S.bit(v),rec))

def set(+v: Bool, xs: List<&2,List<&2,Nat>>, i: Nat, p: Nat, frozen: Bool) -> S.Atom:
  S.Pair{S.Bit{v},result(xs,i,p,payload(v),frozen)}

def setter(+v: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +frozen: Bool,
           ok: {requires(xs,i,p,frozen) == S.bit(True{}) : S.Value}) ->
  {pair(v,source(xs,i,p,payload(v),frozen,S.Exact{})) == S.Good{set(v,xs,i,p,frozen)} : S.Value}:
  +x = source(xs,i,p,payload(v),frozen,S.Exact{})
  +r : S.Value = S.Good{result(xs,i,p,payload(v),frozen)}
  %Equal.sym(S.Value,x,r,correct(frozen,xs,i,p,payload(v),ok)) : {pair(v,_) == S.Good{set(v,xs,i,p,frozen)} : S.Value}
  {==}

def call(+v: Bool, +guard: S.Value, +out: S.Value, ok: {guard == S.bit(True{}) : S.Value}) ->
  {pair(v,S.choose(guard,out,S.Fault{})) == pair(v,out) : S.Value}:
  %Equal.sym(S.Value,guard,S.bit(True{}),ok) : {pair(v,S.choose(_,out,S.Fault{})) == pair(v,out) : S.Value}
  {==}

# The inlined writer and its caller execute the same stores. The writer
# exposes the table, the setter returns the flag together with its owner.
type Return is Data:
  Table{}
  Flag{v: Bool}

def output(mode: Return, xs: List<&2,List<&2,Nat>>) -> S.Value:
  match mode:
    case Table{}: S.table(xs)
    case Flag{v}: S.Good{S.Pair{S.Bit{v},V.owner(5n,xs)}}

def finish(mode: Return, x: S.Value) -> S.Value:
  match mode:
    case Table{}: S.put(5n,x,S.blank())
    case Flag{v}: x

def after(mode: Return, x: S.Value) -> S.Value:
  match mode:
    case Table{}: x
    case Flag{v}: pair(v,x)

def matches(+mode: Return, +xs: List<&2,List<&2,Nat>>) ->
  {finish(mode,output(mode,xs)) == after(mode,S.Good{V.owner(5n,xs)}) : S.Value}:
  match mode:
    case Table{}: {==}
    case Flag{v}: {==}

def edit(+mode: Return, +xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat,
         ok: {Nat.cmp(i,S.rows(xs)) == LT{} : Cmp}) ->
  {finish(mode,output(mode,S.replaced(xs,i,23n,n))) == after(mode,V.change(5n,xs,i,23n,n)) : S.Value}:
  fits : {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} = %Equal.sym(Cmp,Nat.cmp(i,S.rows(xs)),LT{},ok) :
    {Cmp.is_lt(_) == True{} : Bool} {==}
  %Equal.sym(S.Value,V.change(5n,xs,i,23n,n),S.Good{V.owner(5n,S.replaced(xs,i,23n,n))},
    V.write(5n,xs,i,23n,n,fits)) : {finish(mode,output(mode,S.replaced(xs,i,23n,n))) == after(mode,_) : S.Value}
  matches(mode,S.replaced(xs,i,23n,n))

def written(mode: Return, xs: List<&2,List<&2,Nat>>, i: Nat, old: Nat, k: Nat, bits: Nat) -> S.Value:
  output(mode,S.replaced(xs,i,23n,combine(old,k,bits)))

def branch(+hit: Bool, +mode: Return, +xs: List<&2,List<&2,Nat>>, +i: Nat, +old: Nat, +tag: Nat, +k: Nat,
           +bits: Nat, ok: {Nat.cmp(i,S.rows(xs)) == LT{} : Cmp}) ->
  {finish(mode,S.choose(S.bit(hit),written(mode,xs,i,old,k,bits),written(mode,xs,i,left(tag,16n),k,bits))) ==
   after(mode,S.bind(S.choose(S.bit(Bool.not(hit)),S.word(left(tag,16n)),S.word(old)),+cur =>
     store(xs,i,S.word(k),cur,bits))) : S.Value}:
  match hit:
    case True{}: edit(mode,xs,i,combine(old,k,bits),ok)
    case False{}: edit(mode,xs,i,combine(left(tag,16n),k,bits),ok)

def access(+mode: Return, +o: Cmp, +xs: List<&2,List<&2,Nat>>, +i: Nat, +old: Nat, +tag: Nat, +k: Nat, +bits: Nat) -> S.Value:
  Q.load(1n,o,S.choose(S.bit(Nat.is_eq(S.signed_shift(old,16n),tag)),
    Q.load(0n,o,written(mode,xs,i,old,k,bits)),Q.load(0n,o,written(mode,xs,i,left(tag,16n),k,bits))))

def agree(+o: Cmp, +mode: Return, +xs: List<&2,List<&2,Nat>>, +i: Nat, +old: Nat, +tag: Nat, +count: Nat,
          +bits: Nat, +m: Nat, ok: {Nat.cmp(i,S.rows(xs)) == o : Cmp}) ->
  {finish(mode,access(mode,o,xs,i,old,tag,B.low(6n,count),bits)) ==
   after(mode,update(xs,i,S.word(tag),S.word(count),bits,S.within(Cmp.is_lt(o),S.word(old)),S.Modulo{m})) : S.Value}:
  match o mode:
    case LT{} ret: branch(Nat.is_eq(S.signed_shift(old,16n),tag),ret,xs,i,old,tag,B.low(6n,count),bits,ok)
    case EQ{} Table{}: {==}
    case EQ{} Flag{v}: {==}
    case GT{} Table{}: {==}
    case GT{} Flag{v}: {==}

def machine(+mode: Return, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, bits: Nat, frozen: Bool) -> S.Value:
  S.choose(S.bit(Bool.not(frozen)),
    access(mode,Nat.cmp(i,S.rows(xs)),xs,i,prior(xs,i),S.sum(64n,i,1n),B.low(6n,S.sum(64n,p,p)),bits),
    output(mode,xs))

def execution(+frozen: Bool, +mode: Return, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +bits: Nat, +m: Nat) ->
  {finish(mode,machine(mode,xs,i,p,bits,frozen)) == after(mode,source(xs,i,p,bits,frozen,S.Modulo{m})) : S.Value}:
  match frozen:
    case True{}: matches(mode,xs)
    case False{}:
      agree(Nat.cmp(i,S.rows(xs)),mode,xs,i,prior(xs,i),S.sum(64n,i,1n),S.sum(64n,p,p),bits,m,{==})
