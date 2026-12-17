import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./MaskPacking.bend as P
import ./Model.bend as Model
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def Active(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{True{}}}: Unit
    case _: Empty

def reject(p: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> Empty:
  %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),p) : Active(_)
  Unit{}

def split(-T: Type, +b: Bool, +y: S.Value, p: {S.choose(S.bit(b),y,S.bit(False{})) == S.bit(True{}) : S.Value},
          next: A.Truth(b) -> {y == S.bit(True{}) : S.Value} -> T) -> T:
  match b:
    case True{}: next(Unit{},p)
    case False{}: Empty.absurd(T,reject(p))

def allowed(+b: Bool, p: {S.bit(b) == S.bit(True{}) : S.Value}) -> A.Truth(b):
  match b:
    case True{}: Unit{}
    case False{}: reject(p)

def counter(+x: Nat) -> S.Value:
  S.apply(~S.checked_narrow,S.word(32n),Model.callee0(S.word(2n),S.word(x)))

def pair(+x: Nat) -> List<&2,Bool>:
  [Nat.is_eq(x,1n),Nat.is_ge(x,2n)]

def positive(+neg: Bool, +n: Nat, h: A.Truth(Bool.not(Cmp.is_lt(Z.order(neg,False{},2n+n,0n))))) ->
  {Cmp.is_lt(Z.order(neg,False{},2n+n,2n)) == False{} : Bool}:
  match neg:
    case True{}:
      match h:
    case False{}:
      match n:
        case 0n: {==}
        case 1n+i: {==}

def final_count(+n: Nat) -> {S.word(2n) == P.number(False{},pair(2n+n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+i: {==}

def saturated(+x: Nat, ok: A.Truth(L.nonnegative(x))) ->
  {counter(x) == P.number(False{},pair(x)) : S.Value}:
  match x:
    case 0n: {==}
    case 1n: {==}
    case 2n++n:
      +v : Nat = 2n+n
      %Equal.sym(Bool,Cmp.is_lt(Z.compare(v,2n)),False{},positive(Z.high(63n,v),n,ok)) :
        {S.apply(~S.checked_narrow,S.word(32n),S.choose(S.bit(_),S.word(v),S.word(2n))) ==
         P.number(False{},pair(v)) : S.Value}
      final_count(n)

def Safety.satisfiable():
  (True{},False{},3n,0n,1n,3n,False{},True{},False{},False{},True{},False{},{==})

def low(pool: Bool, slice: Bool, f0: Bool, f1: Bool, +r: Nat, +i: Nat, +m: Nat) -> List<&2,Bool>:
  [pool,slice,f0,f1,Nat.is_eq(r,1n),Nat.is_ge(r,2n),
   Nat.is_eq(i,1n),Nat.is_ge(i,2n),Nat.is_eq(m,1n),Nat.is_ge(m,2n)]

def output(lo: List<&2,Bool>, maps: Bool, owns: Bool, val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) -> S.Atom:
  P.atom(Bool.or(Bool.or(addr,prior),reusable),P.cat(lo,P.pad([maps,owns,val,addr,prior,reusable],16n)))

def high(v: S.Value, +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) -> S.Value:
  P.flags(22n,10n,v,[maps,owns,val,addr,prior,reusable],+x => x)

def after5(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
           +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) ->
  {P.flags(17n,15n,P.number(Bool.or(addr,prior),P.pad(P.cat(low(pool,slice,f0,f1,r,i,m),[maps,owns,val,addr,prior]),17n)),[reusable],+x => x) ==
   S.Good{output(low(pool,slice,f0,f1,r,i,m),maps,owns,val,addr,prior,reusable)} : S.Value}:
  +lo = low(pool,slice,f0,f1,r,i,m)
  +out : S.Value = S.Good{output(lo,maps,owns,val,addr,prior,reusable)}
  P.more(Bool.or(addr,prior),P.cat(lo,[maps,owns,val,addr,prior]),16n,reusable,[],out,+x => x,{==},{==},
    15n,P.atom(Bool.or(Bool.or(addr,prior),reusable),P.pad(P.cat(lo,[maps,owns,val,addr,prior,reusable]),16n)),{==},{==},
    {==})

def after4(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
           +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) ->
  {P.flags(18n,14n,P.number(addr,P.pad(P.cat(low(pool,slice,f0,f1,r,i,m),[maps,owns,val,addr]),18n)),[prior,reusable],+x => x) ==
   S.Good{output(low(pool,slice,f0,f1,r,i,m),maps,owns,val,addr,prior,reusable)} : S.Value}:
  +lo = low(pool,slice,f0,f1,r,i,m)
  +out : S.Value = S.Good{output(lo,maps,owns,val,addr,prior,reusable)}
  P.more(addr,P.cat(lo,[maps,owns,val,addr]),17n,prior,[reusable],out,+x => x,{==},{==},
    14n,P.atom(Bool.or(addr,prior),P.pad(P.cat(lo,[maps,owns,val,addr,prior]),17n)),{==},{==},
    after5(pool,slice,f0,f1,r,i,m,maps,owns,val,addr,prior,reusable))

def after3(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
           +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) ->
  {P.flags(19n,13n,P.number(False{},P.pad(P.cat(low(pool,slice,f0,f1,r,i,m),[maps,owns,val]),19n)),[addr,prior,reusable],+x => x) ==
   S.Good{output(low(pool,slice,f0,f1,r,i,m),maps,owns,val,addr,prior,reusable)} : S.Value}:
  +lo = low(pool,slice,f0,f1,r,i,m)
  +out : S.Value = S.Good{output(lo,maps,owns,val,addr,prior,reusable)}
  P.more(False{},P.cat(lo,[maps,owns,val]),18n,addr,[prior,reusable],out,+x => x,{==},{==},
    13n,P.atom(addr,P.pad(P.cat(lo,[maps,owns,val,addr]),18n)),{==},{==},
    after4(pool,slice,f0,f1,r,i,m,maps,owns,val,addr,prior,reusable))

def after2(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
           +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) ->
  {P.flags(20n,12n,P.number(False{},P.pad(P.cat(low(pool,slice,f0,f1,r,i,m),[maps,owns]),20n)),[val,addr,prior,reusable],+x => x) ==
   S.Good{output(low(pool,slice,f0,f1,r,i,m),maps,owns,val,addr,prior,reusable)} : S.Value}:
  +lo = low(pool,slice,f0,f1,r,i,m)
  +out : S.Value = S.Good{output(lo,maps,owns,val,addr,prior,reusable)}
  P.more(False{},P.cat(lo,[maps,owns]),19n,val,[addr,prior,reusable],out,+x => x,{==},{==},
    12n,P.atom(False{},P.pad(P.cat(lo,[maps,owns,val]),19n)),{==},{==},
    after3(pool,slice,f0,f1,r,i,m,maps,owns,val,addr,prior,reusable))

def after1(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
           +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) ->
  {P.flags(21n,11n,P.number(False{},P.pad(P.cat(low(pool,slice,f0,f1,r,i,m),[maps]),21n)),[owns,val,addr,prior,reusable],+x => x) ==
   S.Good{output(low(pool,slice,f0,f1,r,i,m),maps,owns,val,addr,prior,reusable)} : S.Value}:
  +lo = low(pool,slice,f0,f1,r,i,m)
  +out : S.Value = S.Good{output(lo,maps,owns,val,addr,prior,reusable)}
  P.more(False{},P.cat(lo,[maps]),20n,owns,[val,addr,prior,reusable],out,+x => x,{==},{==},
    11n,P.atom(False{},P.pad(P.cat(lo,[maps,owns]),20n)),{==},{==},
    after2(pool,slice,f0,f1,r,i,m,maps,owns,val,addr,prior,reusable))

def finish(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
           +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) ->
  {high(P.number(False{},P.pad(low(pool,slice,f0,f1,r,i,m),22n)),maps,owns,val,addr,prior,reusable) ==
   S.Good{output(low(pool,slice,f0,f1,r,i,m),maps,owns,val,addr,prior,reusable)} : S.Value}:
  +lo = low(pool,slice,f0,f1,r,i,m)
  +out : S.Value = S.Good{output(lo,maps,owns,val,addr,prior,reusable)}
  P.more(False{},lo,21n,maps,[owns,val,addr,prior,reusable],out,+x => x,{==},{==},
    10n,P.atom(False{},P.pad(P.cat(lo,[maps]),21n)),{==},{==},
    after1(pool,slice,f0,f1,r,i,m,maps,owns,val,addr,prior,reusable))

def counts(start: S.Value, raw: S.Value, indexes: S.Value, mutations: S.Value) -> S.Value:
  P.combine(start,P.combine(P.combine(P.shift(raw,4n),P.shift(indexes,6n)),P.shift(mutations,8n)))

def shifted(+n: Nat, k: Nat) -> S.Value:
  P.shift(P.number(False{},pair(n)),k)

def join(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat) ->
  {counts(P.number(False{},P.pad([pool,slice,f0,f1],28n)),P.number(False{},pair(r)),
          P.number(False{},pair(i)),P.number(False{},pair(m))) ==
   P.number(False{},P.pad(low(pool,slice,f0,f1,r,i,m),22n)) : S.Value}:
  +first : List<&2,Bool> = [pool,slice,f0,f1]
  +ri = P.cat(pair(r),pair(i))
  +fields = P.pad(P.cat(ri,pair(m)),22n)
  +two = P.combine(shifted(r,4n),shifted(i,6n))
  P.fields(first,fields,P.number(False{},P.pad(first,28n)),P.combine(two,shifted(m,8n)),{==},{==},{==},
    P.fields(B.zeros(4n,ri),P.pad(pair(m),22n),two,shifted(m,8n),{==},{==},
      P.fields(B.zeros(4n,pair(r)),P.pad(pair(i),24n),shifted(r,4n),shifted(i,6n),{==},{==},
        P.shifted(pair(r),4n,26n,{==}),P.shifted(pair(i),6n,24n,{==})),
      P.shifted(pair(m),8n,22n,{==})))

def pair_value(n: Nat) -> S.Value:
  P.number(False{},pair(n))

def write(start: S.Value, raw: S.Value, indexes: S.Value, mutations: S.Value,
          end: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(counts(start,raw,indexes,mutations),end)

def last(start: S.Value, x: S.Value, y: S.Value, m: Nat, end: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(counter(m),+z => write(start,x,y,z,end))

def second(start: S.Value, x: S.Value, i: Nat, m: Nat, end: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(counter(i),+y => last(start,x,y,m,end))

def fill(start: S.Value, r: Nat, i: Nat, m: Nat, end: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(counter(r),+x => second(start,x,i,m,end))

def store(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
          end: @+v:S.Value -> S.Value, +out: S.Value,
          valid: {L.valid(r,i,m) == S.bit(True{}) : S.Value},
          next: {end(P.number(False{},P.pad(low(pool,slice,f0,f1,r,i,m),22n))) == out : S.Value}) ->
  {fill(P.number(False{},P.pad([pool,slice,f0,f1],28n)),r,i,m,end) == out : S.Value}:
  +old = P.number(False{},P.pad([pool,slice,f0,f1],28n))
  split({fill(old,r,i,m,end) == out : S.Value},L.nonnegative(r),
    S.choose(S.bit(L.nonnegative(i)),S.bit(L.nonnegative(m)),S.bit(False{})),valid,h => t =>
  split({fill(old,r,i,m,end) == out : S.Value},L.nonnegative(i),S.bit(L.nonnegative(m)),t,k => u =>
  P.step(counter(r),P.atom(False{},pair(r)),out,+x => second(old,x,i,m,end),saturated(r,h),
  P.step(counter(i),P.atom(False{},pair(i)),out,+y => last(old,pair_value(r),y,m,end),saturated(i,k),
  P.step(counter(m),P.atom(False{},pair(m)),out,+z => write(old,pair_value(r),pair_value(i),z,end),
         saturated(m,allowed(L.nonnegative(m),u)),
  P.step(counts(old,pair_value(r),pair_value(i),pair_value(m)),P.atom(False{},P.pad(low(pool,slice,f0,f1,r,i,m),22n)),
         out,end,join(pool,slice,f0,f1,r,i,m),next))))))

def compute(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
            +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool) -> S.Value:
  P.flags(32n,0n,S.word(0n),[pool,slice,f0,f1],+v =>
    fill(v,r,i,m,+x => high(x,maps,owns,val,addr,prior,reusable)))

def start(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +out: S.Value, end: @+v:S.Value -> S.Value,
          next: {end(P.number(False{},P.pad([pool,slice,f0,f1],28n))) == out : S.Value}) ->
  {P.flags(32n,0n,S.word(0n),[pool,slice,f0,f1],end) == out : S.Value}:
  P.more(False{},[],31n,pool,[slice,f0,f1],out,end,{==},{==},
    0n,P.atom(False{},P.pad([pool],31n)),{==},{==},
  P.more(False{},[pool],30n,slice,[f0,f1],out,end,{==},{==},
    1n,P.atom(False{},P.pad([pool,slice],30n)),{==},{==},
  P.more(False{},[pool,slice],29n,f0,[f1],out,end,{==},{==},
    2n,P.atom(False{},P.pad([pool,slice,f0],29n)),{==},{==},
  P.more(False{},[pool,slice,f0],28n,f1,[],out,end,{==},{==},
    3n,P.atom(False{},P.pad([pool,slice,f0,f1],28n)),{==},{==},next))))

def field_order(+pool: Bool, +slice: Bool, +f0: Bool, +f1: Bool, +r: Nat, +i: Nat, +m: Nat,
                +maps: Bool, +owns: Bool, +val: Bool, +addr: Bool, +prior: Bool, +reusable: Bool, ok: {L.valid(r,i,m) == S.bit(True{}) : S.Value}) ->
  {compute(pool,slice,f0,f1,r,i,m,maps,owns,val,addr,prior,reusable) == S.Good{output(low(pool,slice,f0,f1,r,i,m),maps,owns,val,addr,prior,reusable)} : S.Value}:
  +out : S.Value = S.Good{output(low(pool,slice,f0,f1,r,i,m),maps,owns,val,addr,prior,reusable)}
  start(pool,slice,f0,f1,out,+v => fill(v,r,i,m,+x => high(x,maps,owns,val,addr,prior,reusable)),
    store(pool,slice,f0,f1,r,i,m,+x => high(x,maps,owns,val,addr,prior,reusable),out,ok,
      finish(pool,slice,f0,f1,r,i,m,maps,owns,val,addr,prior,reusable)))

def L.fields(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior,ok):
  +f0 = Nat.is_ne(B.masked(64n,formats,1n),0n)
  +f1 = Nat.is_ne(B.masked(64n,formats,2n),0n)
  +src = Model.run(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior)
  %B.masked_bit(0n,63n,formats) :
    {src == S.Good{output(low(pool,slice,_,B.odd(B.half(formats)),raw,indexes,mutations),maps,owns,val,addr,prior,reusable)} : S.Value}
  %B.masked_bit(1n,62n,formats) :
    {src == S.Good{output(low(pool,slice,f0,_,raw,indexes,mutations),maps,owns,val,addr,prior,reusable)} : S.Value}
  field_order(pool,slice,f0,f1,raw,indexes,mutations,maps,owns,val,addr,prior,reusable,ok)

def Safety.total(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior,ok):
  (L.result(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior),
    L.fields(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior,ok))
