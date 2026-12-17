import Base
import ./ByteClass.bend as D
import ./ListLinks.bend as L
import ./PackedMemo.bend as P
import ./Semantics.bend as S

# The memo is column 23 of the type table. Every other field,
# including the node table being scanned, survives a setter call.
def store(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, v: Nat) -> S.Value:
  S.update(S.set_row(ys,i,23n,v),S.Good{D.record(xs,ys)},5n)

def publish(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
            ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {store(xs,ys,i,v) == S.Good{D.record(xs,S.replaced(ys,i,23n,v))} : S.Value}:
  %L.allowed(ys,i,23n,v,ok) :
    {store(xs,ys,i,v) == S.update(_,S.Good{D.record(xs,ys)},5n) : S.Value}
  {==}

def assign(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, base: S.Value, bits: Nat) -> S.Value:
  keep = S.binary(S.AndNot64{},S.Exact{},base,S.word(3n))
  value = S.binary(S.BitOr{64n},S.Exact{},keep,S.binary(S.ShiftLeft{64n},S.Exact{},S.word(bits),S.word(0n)))
  S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(23n),value))),
    S.Good{D.record(xs,ys)},5n)

def save(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, +old: S.Value, +tag: S.Value,
         bits: Nat) -> S.Value:
  S.seq(old,S.bind(S.choose(S.binary(S.Ne{},S.Exact{},S.apply(~S.shr_signed,old,S.word(16n)),tag),
    S.binary(S.ShiftLeft{64n},S.Exact{},tag,S.word(16n)),old),+cur => assign(xs,ys,i,cur,bits)))

def guarded(+guard: S.Value, v: Bool, value: S.Value) -> S.Value:
  S.choose(guard,P.pair(v,S.choose(guard,value,S.Fault{})),S.Fault{})

def raw(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, f: Bool, +v: Bool,
        guard: S.Value, tag: S.Value) -> S.Value:
  guarded(guard,v,S.choose(S.bit(f),S.Good{D.record(xs,ys)},
    save(xs,ys,i,S.within(Nat.is_lt(i,S.rows(ys)),S.word(P.prior(ys,i))),tag,P.payload(v))))

def tag(i: Nat,p: S.Policy) -> S.Value:
  S.calculate(S.Plus{},False{},p,S.word(i),S.word(1n))

def check(test: Bool, ys: List<&2,List<&2,Nat>>, i: Nat, f: Bool) -> S.Value:
  Bool.pick(S.Value,test,P.requires(ys,i,0n,f),S.bit(True{}))

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, v: Bool,
           test: Bool, p: S.Policy) -> S.Value:
  raw(xs,ys,i,f,v,check(test,ys,i,f),tag(i,p))

def selected(+miss: Bool,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
             +old: Nat, +tag: Nat, +bits: Nat) ->
  {S.bind(S.choose(S.bit(miss),S.word(P.left(tag,16n)),S.word(old)),+cur => assign(xs,ys,i,cur,bits)) ==
    store(xs,ys,i,P.combine(P.base(miss,old,tag),0n,bits)) : S.Value}:
  match miss:
    case True{}: {==}
    case False{}: {==}

def saved(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          +old: Nat,+tag: Nat,+bits: Nat) ->
  {save(xs,ys,i,S.word(old),S.word(tag),bits) == store(xs,ys,i,P.packed(old,tag,0n,bits)) : S.Value}:
  selected(Nat.is_ne(S.signed_shift(old,16n),tag),xs,ys,i,old,tag,bits)

def permitted(+test: Bool, +f: Bool, +a: Bool, +b: Bool,
              inside: {a == True{} : Bool}, safe: {b == True{} : Bool}) ->
  {Bool.pick(S.Value,test,S.choose(S.bit(f),S.bit(True{}),
     S.choose(S.bit(a),S.choose(S.bit(b),S.bit(True{}),S.bit(False{})),S.bit(False{}))),S.bit(True{}))
    == S.bit(True{}) : S.Value}:
  match test f:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}:
      %Equal.sym(Bool,a,True{},inside) :
        {S.choose(S.bit(_),S.choose(S.bit(b),S.bit(True{}),S.bit(False{})),S.bit(False{})) == S.bit(True{}) : S.Value}
      %Equal.sym(Bool,b,True{},safe) :
        {S.choose(S.bit(_),S.bit(True{}),S.bit(False{})) == S.bit(True{}) : S.Value}
      {==}

def revision(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +bits: Nat,
             inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {save(xs,ys,i,S.word(P.prior(ys,i)),S.word(S.sum(64n,i,1n)),bits) ==
   S.Good{D.record(xs,P.revised(ys,i,0n,bits))} : S.Value}:
  +old = P.prior(ys,i)
  +tag = S.sum(64n,i,1n)
  +out = P.packed(old,tag,0n,bits)
  Equal.trans(S.Value,save(xs,ys,i,S.word(old),S.word(tag),bits),store(xs,ys,i,out),
    S.Good{D.record(xs,P.revised(ys,i,0n,bits))},saved(xs,ys,i,old,tag,bits),publish(xs,ys,i,out,inside))

def loaded(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +bits: Nat,
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {save(xs,ys,i,S.within(Nat.is_lt(i,S.rows(ys)),S.word(P.prior(ys,i))),S.word(S.sum(64n,i,1n)),bits) ==
   S.Good{D.record(xs,P.revised(ys,i,0n,bits))} : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {save(xs,ys,i,S.within(_,S.word(P.prior(ys,i))),S.word(S.sum(64n,i,1n)),bits) ==
     S.Good{D.record(xs,P.revised(ys,i,0n,bits))} : S.Value}
  revision(xs,ys,i,bits,inside)

def tagged(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, +v: Bool,
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {raw(xs,ys,i,f,v,S.bit(True{}),S.word(S.sum(64n,i,1n))) == S.Good{D.write(xs,ys,i,f,v)} : S.Value}:
  match f:
    case True{}: {==}
    case False{}:
      +bits = P.payload(v)
      %Equal.sym(S.Value,
        save(xs,ys,i,S.within(Nat.is_lt(i,S.rows(ys)),S.word(P.prior(ys,i))),S.word(S.sum(64n,i,1n)),bits),
        S.Good{D.record(xs,P.revised(ys,i,0n,bits))},loaded(xs,ys,i,bits,inside)) :
        {P.pair(v,_) == S.Good{D.write(xs,ys,i,False{},v)} : S.Value}
      {==}

def exact(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, +v: Bool, +test: Bool,
          +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}, +safe: {S.safe(S.Plus{},63n,i,1n) == True{} : Bool}) ->
  {source(xs,ys,i,f,v,test,S.Exact{}) == S.Good{D.write(xs,ys,i,f,v)} : S.Value}:
  %Equal.sym(S.Value,check(test,ys,i,f),S.bit(True{}),
    permitted(test,f,Nat.is_lt(i,S.rows(ys)),S.safe(S.Plus{},63n,i,1n),inside,safe)) :
    {raw(xs,ys,i,f,v,_,tag(i,S.Exact{})) == S.Good{D.write(xs,ys,i,f,v)} : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,i,1n),True{},safe) :
    {raw(xs,ys,i,f,v,S.bit(True{}),S.checked(_,S.sum(64n,i,1n))) == S.Good{D.write(xs,ys,i,f,v)} : S.Value}
  tagged(xs,ys,i,f,v,inside)
