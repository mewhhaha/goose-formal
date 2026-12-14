import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Groups.bend as F
import ./Leb.bend as D
import ./LebWrite.bend as L
import ./Mask.bend as M
import ./Parts.bend as P
import ./Refine.bend as R
import ./Semantics.bend as S

# For a short immediate the fast path inspects the argument directly.
# The shared integer encoder takes the low 64 bits.
def fits(+x: Nat, stop: {B.high(14n,x) == 0n : Nat}) ->
  {B.low(64n,x) == x : Nat}:
  %A.right_zero(B.low(64n,x)) : {_ == x : Nat}
  %stop : {B.join(64n,B.low(64n,x),B.high(50n,_)) == x : Nat}
  D.reconstruct(64n,x)

def short_fit(+x: Nat, stop: {B.high(7n,x) == 0n : Nat} & {B.high(7n,x) == 0n : Nat}) ->
  {P.unsigned(x) == [B.low(7n,x)] : List<&2,Nat>}:
  (p,q) = stop
  +lo = B.low(7n,x)
  wide = fits(x,%Equal.sym(Nat,B.high(7n,x),0n,p) : {B.high(7n,_) == 0n : Nat} {==})
  %Equal.sym(Nat,B.low(64n,x),x,wide) : {D.encode(10n,_) == [lo] : List<&2,Nat>}
  %Equal.sym(Nat,B.high(7n,x),0n,q) :
    {D.emit(lo,_,D.encode(9n,B.high(7n,x))) == [lo] : List<&2,Nat>}
  {==}

def short(+x: Nat, stop: {B.high(7n,x) == 0n : Nat}) ->
  {P.unsigned(x) == [B.low(7n,x)] : List<&2,Nat>}:
  short_fit(x,R.duplicate(Nat,B.high(7n,x),0n,stop))

def medium_fit(+x: Nat, +k: Nat, more: {B.high(7n,x) == 1n+k : Nat},
           stop: {B.high(14n,x) == 0n : Nat} & {B.high(14n,x) == 0n : Nat}) ->
  {P.unsigned(x) == [128n+B.low(7n,x),B.low(7n,B.high(7n,x))] : List<&2,Nat>}:
  (p,q) = stop
  +lo = B.low(7n,x)
  +hi = B.low(7n,B.high(7n,x))
  %Equal.sym(Nat,B.low(64n,x),x,fits(x,p)) : {D.encode(10n,_) == [128n+lo,hi] : List<&2,Nat>}
  %Equal.sym(Nat,B.high(7n,x),1n+k,more) :
    {D.emit(lo,_,D.encode(9n,B.high(7n,x))) == [128n+lo,hi] : List<&2,Nat>}
  %Equal.sym(Nat,B.high(14n,x),0n,q) :
    {(128n+lo) <> D.emit(hi,_,D.encode(8n,B.high(14n,x))) == [128n+lo,hi] : List<&2,Nat>}
  {==}

def medium(+x: Nat, +k: Nat, more: {B.high(7n,x) == 1n+k : Nat},
           stop: {B.high(14n,x) == 0n : Nat}) ->
  {P.unsigned(x) == [128n+B.low(7n,x),B.low(7n,B.high(7n,x))] : List<&2,Nat>}:
  medium_fit(x,k,more,R.duplicate(Nat,B.high(14n,x),0n,stop))

def choose(+q: Nat, +r: Nat, +a: S.Value, +b: S.Value, +c: S.Value, +goal: S.Value,
           first: {q == 0n : Nat} -> {a == goal : S.Value},
           second: @+k:Nat -> {q == 1n+k : Nat} -> {r == 0n : Nat} -> {b == goal : S.Value},
           last: {c == goal : S.Value}) -> {L.branches(q,r,a,b,c) == goal : S.Value}:
  match q r:
    case 0n _:
      first({==})
    case 1n+k 0n:
      second(k,{==},{==})
    case 1n+k 1n+j:
      last

def dispatch(+x: Nat, +a: S.Value, +b: S.Value, +c: S.Value, +goal: S.Value,
             first: {B.high(7n,x) == 0n : Nat} -> {a == goal : S.Value},
             second: @+k:Nat -> {B.high(7n,x) == 1n+k : Nat} -> {B.high(14n,x) == 0n : Nat} -> {b == goal : S.Value},
             last: {c == goal : S.Value}) -> {L.paths(x,a,b,c) == goal : S.Value}:
  +q = B.high(7n,x)
  +r = B.high(14n,x)
  %Equal.sym(S.Value,L.paths(x,a,b,c),L.branches(q,r,a,b,c),L.split(x,a,b,c)) : {_ == goal : S.Value}
  choose(q,r,a,b,c,goal,first,second,last)

def either(q: Nat, +a: S.Value, +b: S.Value, +goal: S.Value,
           first: {q == 0n : Nat} -> {a == goal : S.Value}, last: {b == goal : S.Value}) ->
  {S.choose(S.bit(Nat.is_eq(q,0n)),a,b) == goal : S.Value}:
  match q:
    case 0n:
      first({==})
    case 1n+k:
      last

def split(+x: Nat, +a: S.Value, +b: S.Value, +goal: S.Value,
          first: {B.high(7n,x) == 0n : Nat} -> {a == goal : S.Value}, last: {b == goal : S.Value}) ->
  {S.choose(S.bit(Nat.is_lt(x,128n)),a,b) == goal : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(x,128n),Nat.is_eq(B.high(7n,x),0n),F.small(7n,x)) :
    {S.choose(S.bit(_),a,b) == goal : S.Value}
  either(B.high(7n,x),a,b,goal,first,last)

def done(value: S.Value) -> S.Value:
  S.chain(value,+v => v)

def triple(+out: S.Value, +a: S.Value, +b: S.Value, +c: S.Value) -> S.Value:
  +pair = S.apply(~S.push,S.apply(~S.push,S.buffer(Nil{}),a),b)
  S.seq(out,S.seq(a,S.seq(b,S.seq(c,S.bind(S.apply(~S.push,pair,c),
    +arg => S.bind(S.apply(~S.splice,out,arg),+end => end))))))

def end(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat) ->
  {done(L.number(P.buffer(xs,ys),x)) == P.buffer(xs,S.concat(ys,P.unsigned(x))) : S.Value}:
  +answer = P.buffer(xs,S.concat(ys,P.unsigned(x)))
  %Equal.sym(S.Value,L.number(P.buffer(xs,ys),x),answer,L.integer(xs,ys,x)) :
    {done(_) == answer : S.Value}
  {==}

def cast(x: Nat) -> S.Value:
  S.checked_narrow(S.Word{8n},S.Word{x})

def op(+xs: List<&2,Nat>, +tag: S.Value, +x: Nat) -> S.Value:
  +out = S.buffer(xs)
  a = done(L.array(out,tag,cast(x)))
  b = done(triple(out,tag,L.marked(x),L.other(x)))
  c = S.bind(S.apply(~S.push,out,tag),+v => done(L.number(v,x)))
  L.paths(x,a,b,c)

def small_op(+xs: List<&2,Nat>, +tag: Nat, +x: Nat,
             stop: {B.high(7n,x) == 0n : Nat} & {B.high(7n,x) == 0n : Nat}) ->
  {done(L.array(S.buffer(xs),S.word(tag),cast(x))) == P.buffer(xs,tag <> P.unsigned(x)) : S.Value}:
  (p,q) = stop
  +out = S.buffer(xs)
  +a = S.word(tag)
  %Equal.sym(List<&2,Nat>,P.unsigned(x),[B.low(7n,x)],short(x,p)) :
    {done(L.array(out,a,cast(x))) == P.buffer(xs,tag <> _) : S.Value}
  %Equal.sym(S.Value,cast(x),S.word(B.low(7n,x)),F.final_cast(x,q)) :
    {done(L.array(out,a,_)) == P.buffer(xs,[tag,B.low(7n,x)]) : S.Value}
  {==}

def medium_op(+xs: List<&2,Nat>, +tag: Nat, +x: Nat, +k: Nat, more: {B.high(7n,x) == 1n+k : Nat},
              stop: {B.high(14n,x) == 0n : Nat} & {B.high(14n,x) == 0n : Nat}) ->
  {done(triple(S.buffer(xs),S.word(tag),L.marked(x),L.other(x))) == P.buffer(xs,tag <> P.unsigned(x)) : S.Value}:
  (p,q) = stop
  +out = S.buffer(xs)
  +a = S.word(tag)
  +lo : Nat = 128n+B.low(7n,x)
  +hi = B.low(7n,B.high(7n,x))
  %Equal.sym(List<&2,Nat>,P.unsigned(x),[lo,hi],medium(x,k,more,p)) :
    {done(triple(out,a,L.marked(x),L.other(x))) == P.buffer(xs,tag <> _) : S.Value}
  %Equal.sym(S.Value,L.marked(x),S.word(lo),F.continuation(x)) :
    {done(triple(out,a,_,L.other(x))) == P.buffer(xs,[tag,lo,hi]) : S.Value}
  %Equal.sym(S.Value,L.other(x),S.word(hi),L.upper(x,R.duplicate(Nat,B.high(14n,x),0n,q))) :
    {done(triple(out,a,S.word(lo),_)) == P.buffer(xs,[tag,lo,hi]) : S.Value}
  {==}

def opcode(+xs: List<&2,Nat>, +tag: Nat, +x: Nat) ->
  {op(xs,S.word(tag),x) == P.buffer(xs,tag <> P.unsigned(x)) : S.Value}:
  +out = S.buffer(xs)
  +t = S.word(tag)
  a = done(L.array(out,t,cast(x)))
  b = done(triple(out,t,L.marked(x),L.other(x)))
  c = done(L.number(P.buffer(xs,[tag]),x))
  dispatch(x,a,b,c,P.buffer(xs,tag <> P.unsigned(x)),
    p => small_op(xs,tag,x,R.duplicate(Nat,B.high(7n,x),0n,p)),
    +k => p => q => medium_op(xs,tag,x,k,p,R.duplicate(Nat,B.high(14n,x),0n,q)),
    end(xs,[tag],x))

def instruction(+xs: List<&2,Nat>, +code: Nat, +x: Nat) ->
  {S.bind(P.cast(code),+v => op(xs,v,x)) == P.buffer(xs,B.low(8n,code) <> P.unsigned(x)) : S.Value}:
  +tag = B.low(8n,code)
  %Equal.sym(S.Value,P.cast(code),S.word(tag),M.masked_cast(8n,56n,code)) :
    {S.bind(_,+v => op(xs,v,x)) == P.buffer(xs,tag <> P.unsigned(x)) : S.Value}
  opcode(xs,tag,x)

def mem(+xs: List<&2,Nat>, +tag: S.Value, +align: S.Value, +x: Nat) -> S.Value:
  +out = S.buffer(xs)
  a = done(triple(out,tag,align,cast(x)))
  b = S.chain(L.array(out,tag,align),+v => done(L.number(v,x)))
  S.choose(S.bit(Nat.is_lt(x,128n)),a,b)

def small_mem(+xs: List<&2,Nat>, +tag: Nat, +align: Nat, +x: Nat,
              stop: {B.high(7n,x) == 0n : Nat} & {B.high(7n,x) == 0n : Nat}) ->
  {done(triple(S.buffer(xs),S.word(tag),S.word(align),cast(x))) ==
    P.buffer(xs,tag <> align <> P.unsigned(x)) : S.Value}:
  (p,q) = stop
  +out = S.buffer(xs)
  +a = S.word(tag)
  +b = S.word(align)
  %Equal.sym(List<&2,Nat>,P.unsigned(x),[B.low(7n,x)],short(x,p)) :
    {done(triple(out,a,b,cast(x))) == P.buffer(xs,tag <> align <> _) : S.Value}
  %Equal.sym(S.Value,cast(x),S.word(B.low(7n,x)),F.final_cast(x,q)) :
    {done(triple(out,a,b,_)) == P.buffer(xs,[tag,align,B.low(7n,x)]) : S.Value}
  {==}

def offset(+xs: List<&2,Nat>, +tag: Nat, +align: Nat, +x: Nat) ->
  {mem(xs,S.word(tag),S.word(align),x) == P.buffer(xs,tag <> align <> P.unsigned(x)) : S.Value}:
  a = done(triple(S.buffer(xs),S.word(tag),S.word(align),cast(x)))
  b = done(L.number(P.buffer(xs,[tag,align]),x))
  split(x,a,b,P.buffer(xs,tag <> align <> P.unsigned(x)),
    p => small_mem(xs,tag,align,x,R.duplicate(Nat,B.high(7n,x),0n,p)),
    end(xs,[tag,align],x))

def alignment(a: Nat) -> S.Value:
  cast(B.masked(64n,a,127n))

def memory(+xs: List<&2,Nat>, +code: Nat, +a: Nat, +x: Nat) ->
  {S.bind(P.cast(code),+t => S.bind(alignment(a),+v => mem(xs,t,v,x))) ==
   P.buffer(xs,B.low(8n,code) <> B.low(7n,a) <> P.unsigned(x)) : S.Value}:
  +tag = B.low(8n,code)
  +align = B.low(7n,a)
  +goal = P.buffer(xs,tag <> align <> P.unsigned(x))
  %Equal.sym(S.Value,P.cast(code),S.word(tag),M.masked_cast(8n,56n,code)) :
    {S.bind(_,+t => S.bind(alignment(a),+v => mem(xs,t,v,x))) == goal : S.Value}
  %Equal.sym(S.Value,alignment(a),S.word(align),F.digit(a)) :
    {S.bind(_,+v => mem(xs,S.word(tag),v,x)) == goal : S.Value}
  offset(xs,tag,align,x)
