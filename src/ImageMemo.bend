import Base
import ./Bits.bend as B
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./FieldMemo.bend as F
import ./ListLinks.bend as L
import ./Memo.bend as M
import ./PackedMemo.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z

# FieldMemo for the record-image predicate. It is number two in the
# packed word, so its two bits start at bit four.
def known(+ys: List<&2,List<&2,Nat>>,+i: Nat,test: Bool,p: S.Policy) -> S.Value:
  +inside = Nat.is_lt(i,S.rows(ys))
  guard = Bool.pick(S.Value,test,M.permitted(inside,S.safe(S.Plus{},63n,i,1n),True{},4n),S.bit(True{}))
  T.guarded(guard,M.read(S.within(inside,S.word(D.cell(ys,i,23n))),F.tag(i,p),S.word(4n)))

def assign(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,base: S.Value,bits: Nat) -> S.Value:
  keep = S.binary(S.AndNot64{},S.Exact{},base,S.word(48n))
  value = S.binary(S.BitOr{64n},S.Exact{},keep,S.binary(S.ShiftLeft{64n},S.Exact{},S.word(bits),S.word(4n)))
  S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(23n),value))),
    S.Good{D.record(xs,ys)},5n)

def save(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,+old: S.Value,+tag: S.Value,bits: Nat) -> S.Value:
  S.seq(old,S.bind(S.choose(S.binary(S.Ne{},S.Exact{},S.apply(~S.shr_signed,old,S.word(16n)),tag),
    S.binary(S.ShiftLeft{64n},S.Exact{},tag,S.word(16n)),old),+cur => assign(xs,ys,i,cur,bits)))

def check(test: Bool,ys: List<&2,List<&2,Nat>>,i: Nat,f: Bool) -> S.Value:
  Bool.pick(S.Value,test,P.requires(ys,i,2n,f),S.bit(True{}))

def raw(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,f: Bool,+v: Bool,guard: S.Value,tag: S.Value) -> S.Value:
  F.guarded(guard,v,S.choose(S.bit(f),S.Good{D.record(xs,ys)},
    save(xs,ys,i,S.within(Nat.is_lt(i,S.rows(ys)),S.word(P.prior(ys,i))),tag,P.payload(v))))

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,v: Bool,test: Bool,p: S.Policy) -> S.Value:
  raw(xs,ys,i,f,v,check(test,ys,i,f),F.tag(i,p))

# The word stored for one answer.
def word(+ys: List<&2,List<&2,Nat>>,+i: Nat,v: Bool) -> Nat:
  P.packed(P.prior(ys,i),S.sum(64n,i,1n),4n,P.payload(v))

def write(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,f: Bool,+v: Bool) -> S.Atom:
  D.keep(xs,Bool.pick(List<&2,List<&2,Nat>>,f,ys,S.replaced(ys,i,23n,word(ys,i,v))),v)

def selected(+miss: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+old: Nat,+tag: Nat,+bits: Nat) ->
  {S.bind(S.choose(S.bit(miss),S.word(P.left(tag,16n)),S.word(old)),+cur => assign(xs,ys,i,cur,bits)) ==
    F.store(xs,ys,i,P.combine(P.base(miss,old,tag),4n,bits)) : S.Value}:
  match miss:
    case True{}: {==}
    case False{}: {==}

def saved(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+old: Nat,+tag: Nat,+bits: Nat) ->
  {save(xs,ys,i,S.word(old),S.word(tag),bits) == F.store(xs,ys,i,P.packed(old,tag,4n,bits)) : S.Value}:
  selected(Nat.is_ne(S.signed_shift(old,16n),tag),xs,ys,i,old,tag,bits)

def loaded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Bool,
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {save(xs,ys,i,S.within(Nat.is_lt(i,S.rows(ys)),S.word(P.prior(ys,i))),S.word(S.sum(64n,i,1n)),P.payload(v)) ==
   S.Good{D.record(xs,S.replaced(ys,i,23n,word(ys,i,v)))} : S.Value}:
  +old = P.prior(ys,i)
  +tag = S.sum(64n,i,1n)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {save(xs,ys,i,S.within(_,S.word(old)),S.word(tag),P.payload(v)) == S.Good{D.record(xs,S.replaced(ys,i,23n,word(ys,i,v)))} : S.Value}
  Equal.trans(S.Value,save(xs,ys,i,S.word(old),S.word(tag),P.payload(v)),F.store(xs,ys,i,word(ys,i,v)),
    S.Good{D.record(xs,S.replaced(ys,i,23n,word(ys,i,v)))},saved(xs,ys,i,old,tag,P.payload(v)),F.publish(xs,ys,i,word(ys,i,v),inside))

def tagged(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+v: Bool,
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {raw(xs,ys,i,f,v,S.bit(True{}),S.word(S.sum(64n,i,1n))) == S.Good{write(xs,ys,i,f,v)} : S.Value}:
  match f:
    case True{}: {==}
    case False{}:
      %Equal.sym(S.Value,
        save(xs,ys,i,S.within(Nat.is_lt(i,S.rows(ys)),S.word(P.prior(ys,i))),S.word(S.sum(64n,i,1n)),P.payload(v)),
        S.Good{D.record(xs,S.replaced(ys,i,23n,word(ys,i,v)))},loaded(xs,ys,i,v,inside)) :
        {P.pair(v,_) == S.Good{write(xs,ys,i,False{},v)} : S.Value}
      {==}

# A write that meets its condition stores the answer in its own row,
# with the check or without it.
def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+v: Bool,+test: Bool,
          +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+safe: {S.safe(S.Plus{},63n,i,1n) == True{} : Bool}) ->
  {source(xs,ys,i,f,v,test,S.Exact{}) == S.Good{write(xs,ys,i,f,v)} : S.Value}:
  %Equal.sym(S.Value,check(test,ys,i,f),S.bit(True{}),
    F.permitted(test,f,Nat.is_lt(i,S.rows(ys)),S.safe(S.Plus{},63n,i,1n),inside,safe)) :
    {raw(xs,ys,i,f,v,_,F.tag(i,S.Exact{})) == S.Good{write(xs,ys,i,f,v)} : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,i,1n),True{},safe) :
    {raw(xs,ys,i,f,v,S.bit(True{}),S.checked(_,S.sum(64n,i,1n))) == S.Good{write(xs,ys,i,f,v)} : S.Value}
  tagged(xs,ys,i,f,v,inside)

# Every input gives a flag beside the same number of rows, or a fault.
def saving(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+b: Bool,+old: S.Value,
           +tag: S.Value,+bits: Nat,length: {S.rows(ys) == n : Nat}) -> H.Proper(xs,n,P.pair(b,save(xs,ys,i,old,tag,bits))):
  +cur = S.choose(S.binary(S.Ne{},S.Exact{},S.apply(~S.shr_signed,old,S.word(16n)),tag),
    S.binary(S.ShiftLeft{64n},S.Exact{},tag,S.word(16n)),old)
  +set = assign(xs,ys,i,cur,bits)
  +keep = S.binary(S.AndNot64{},S.Exact{},cur,S.word(48n))
  +value = S.binary(S.BitOr{64n},S.Exact{},keep,S.binary(S.ShiftLeft{64n},S.Exact{},S.word(bits),S.word(4n)))
  H.skip(xs,n,b,old,S.seq(cur,set),H.skip(xs,n,b,cur,set,H.assigned(xs,ys,n,i,b,value,length)))

def proper(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+f: Bool,+v: Bool,+test: Bool,
           +p: S.Policy,+length: {S.rows(ys) == n : Nat}) -> H.Proper(xs,n,source(xs,ys,i,f,v,test,p)):
  +guard = check(test,ys,i,f)
  +old = S.within(Nat.is_lt(i,S.rows(ys)),S.word(P.prior(ys,i)))
  +rec : S.Value = S.Good{D.record(xs,ys)}
  +save = save(xs,ys,i,old,F.tag(i,p),P.payload(v))
  +value = S.choose(S.bit(f),rec,save)
  H.choose(xs,n,guard,P.pair(v,S.choose(guard,value,S.Fault{})),S.Fault{},
    H.pick(w => H.Proper(xs,n,P.pair(v,w)),guard,value,S.Fault{},H.fault(xs,n),
      H.pick(w => H.Proper(xs,n,P.pair(v,w)),S.bit(f),rec,save,H.fault(xs,n),H.good(xs,ys,n,v,length),
        saving(xs,ys,n,i,v,old,F.tag(i,p),P.payload(v),length)),H.fault(xs,n)),H.fault(xs,n))
