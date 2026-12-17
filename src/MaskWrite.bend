import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Write.bend as W
import ./Slices.bend as L
import ./Signed.bend as Z

# The cache writer extracts four overlapping 32-bit words by shifting
# the original input. The reader specification groups bytes in pairs.
def four(+x: Nat, tail: List<&2,Nat>) -> List<&2,Nat>:
  W.two(x,W.two(B.high(16n,x),tail))

def pair(+x: Nat, +tail: List<&2,Nat>) ->
  {W.two(B.low(16n,x),tail) == W.two(x,tail) : List<&2,Nat>}:
  +hi = W.upper(8n,x)
  %M.lower(8n,8n,x) :
    {W.two(B.low(16n,x),tail) == _ <> hi <> tail : List<&2,Nat>}
  %W.reduced(8n,B.high(8n,x)) :
    {W.two(B.low(16n,x),tail) == B.low(8n,B.low(16n,x)) <> _ <> tail : List<&2,Nat>}
  %M.upper(8n,8n,x) :
    {W.two(B.low(16n,x),tail) == B.low(8n,B.low(16n,x)) <> B.low(8n,_) <> tail : List<&2,Nat>}
  {==}

def halves(+x: Nat, +tail: List<&2,Nat>) ->
  {W.four(x,tail) == four(x,tail) : List<&2,Nat>}:
  %pair(B.high(16n,x),tail) :
    {W.four(x,tail) == W.two(x,_) : List<&2,Nat>}
  pair(x,W.two(W.upper(16n,x),tail))

def output(xs: List<&2,Nat>, suffix: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{xs,suffix}}

def write(+start: S.Value, a: S.Value, b: S.Value, c: S.Value, d: S.Value) -> S.Value:
  +v = S.apply(~S.push,start,a)
  +w = S.apply(~S.push,v,b)
  +y = S.apply(~S.push,w,c)
  +z = S.apply(~S.push,y,d)
  S.seq(v,S.seq(w,S.seq(y,S.seq(z,z))))

def digit(p: S.Policy, value: S.Value) -> S.Value:
  S.apply(~S.checked_narrow,S.word(8n),S.binary(S.BitAnd{32n},p,value,S.word(255n)))

def block(+start: S.Value, +value: S.Value, +p: S.Policy) -> S.Value:
  S.seq(start,S.seq(value,write(start,digit(p,value),digit(p,S.apply(~S.shr,value,S.word(8n))),
    digit(p,S.apply(~S.shr,value,S.word(16n))),digit(p,S.apply(~S.shr,value,S.word(24n))))))

def byte(x: Nat) -> S.Value:
  S.word(B.low(8n,x))

def added(+prefix: List<&2,Nat>, +x: Nat) -> List<&2,Nat>:
  a = S.append(prefix,B.low(8n,x))
  b = S.append(a,B.low(8n,B.high(8n,x)))
  c = S.append(b,B.low(8n,B.high(16n,x)))
  S.append(c,B.low(8n,B.high(24n,x)))

def pushed(+xs: List<&2,Nat>, +before: List<&2,Nat>, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +p: S.Policy) ->
  {write(output(xs,before),digit(p,S.word(a)),digit(p,S.word(b)),digit(p,S.word(c)),digit(p,S.word(d))) ==
    write(output(xs,before),byte(a),byte(b),byte(c),byte(d)) : S.Value}:
  +v = output(xs,before)
  +lhs = write(v,digit(p,S.word(a)),digit(p,S.word(b)),digit(p,S.word(c)),digit(p,S.word(d)))
  %M.masked_cast(8n,24n,a) :
    {lhs == write(v,_,byte(b),byte(c),byte(d)) : S.Value}
  %M.masked_cast(8n,24n,b) :
    {lhs == write(v,digit(p,S.word(a)),_,byte(c),byte(d)) : S.Value}
  %M.masked_cast(8n,24n,c) :
    {lhs == write(v,digit(p,S.word(a)),digit(p,S.word(b)),_,byte(d)) : S.Value}
  %M.masked_cast(8n,24n,d) :
    {lhs == write(v,digit(p,S.word(a)),digit(p,S.word(b)),digit(p,S.word(c)),_) : S.Value}
  {==}

# The offset can follow any previously appended bytes. This is the
# induction step for the two successive calls in the u64 writer.
def block_ok(+xs: List<&2,Nat>, +before: List<&2,Nat>, +x: Nat, +p: S.Policy) ->
  {block(output(xs,before),S.word(x),p) == output(xs,added(before,x)) : S.Value}:
  pushed(xs,before,x,B.high(8n,x),B.high(16n,x),B.high(24n,x),p)

def little(+xs: List<&2,Nat>, +x: Nat, +p: S.Policy) ->
  {block(S.buffer(xs),S.word(x),p) == W.written(W.Four{},True{},xs,x) : S.Value}:
  %Equal.sym(List<&2,Nat>,W.four(x,Nil{}),four(x,Nil{}),halves(x,Nil{})) :
    {block(S.buffer(xs),S.word(x),p) == output(xs,_) : S.Value}
  block_ok(xs,Nil{},x,p)

# Each half of a 64-bit payload is masked before the checked u32 cast.
# The large source constant has a compact representation, so the kernel
# never needs to reduce a chain of 4,294,967,295 successors.
def half_cast(+x: Nat, p: S.Policy) ->
  {S.convert_unsigned(True{},p,32n,S.word(B.low(32n,x))) == S.word(B.low(32n,x)) : S.Value}:
  match p:
    case S.Exact{}:
      M.cast(32n,B.low(32n,x),L.in_range(B.low(32n,x),Z.weight(32n),B.low_fits(32n,x)))
    case S.Modulo{m}:
      %B.recover(32n,B.low(32n,x),B.low_fits(32n,x)) :
        {S.word(B.low(32n,B.low(32n,x))) == S.word(_) : S.Value}
      {==}

def chunk(v: S.Value, x: Nat, +p: S.Policy) -> S.Value:
  block(v,S.convert_unsigned(True{},p,32n,S.word(B.low(32n,x))),p)

def chunk_ok(+xs: List<&2,Nat>, +before: List<&2,Nat>, +x: Nat, +p: S.Policy) ->
  {chunk(output(xs,before),x,p) == output(xs,added(before,B.low(32n,x))) : S.Value}:
  +n = B.low(32n,x)
  %Equal.sym(S.Value,S.convert_unsigned(True{},p,32n,S.word(n)),S.word(n),half_cast(x,p)) :
    {block(output(xs,before),_,p) == output(xs,added(before,n)) : S.Value}
  block_ok(xs,before,n,p)

def returned(v: S.Value) -> S.Value:
  S.chain(v,+x => x)

def second(before: S.Value, x: Nat, p: S.Policy) -> S.Value:
  S.chain(before,+v => returned(chunk(v,x,p)))

def both(xs: List<&2,Nat>, +x: Nat, +p: S.Policy) -> S.Value:
  second(chunk(S.buffer(xs),x,p),B.high(32n,x),p)

def chunks(xs: List<&2,Nat>, lo: Nat, hi: Nat) -> S.Value:
  output(xs,added(added(Nil{},lo),hi))

def both_ok(+xs: List<&2,Nat>, +x: Nat, +p: S.Policy) ->
  {both(xs,x,p) == chunks(xs,B.low(32n,x),W.upper(32n,x)) : S.Value}:
  +lo = B.low(32n,x)
  +hi = W.upper(32n,x)
  +prefix = added(Nil{},lo)
  +first = output(xs,prefix)
  +end = chunks(xs,lo,hi)
  +top = B.high(32n,x)
  %Equal.sym(S.Value,chunk(S.buffer(xs),x,p),first,chunk_ok(xs,Nil{},x,p)) :
    {second(_,top,p) == end : S.Value}
  %Equal.sym(S.Value,chunk(first,top,p),end,chunk_ok(xs,prefix,top,p)) :
    {returned(_) == end : S.Value}
  {==}

def layout(+xs: List<&2,Nat>, +lo: Nat, +hi: Nat) ->
  {chunks(xs,lo,hi) == output(xs,W.four(lo,W.four(hi,Nil{}))) : S.Value}:
  +end = chunks(xs,lo,hi)
  %Equal.sym(List<&2,Nat>,W.four(hi,Nil{}),four(hi,Nil{}),halves(hi,Nil{})) :
    {end == output(xs,W.four(lo,_)) : S.Value}
  %Equal.sym(List<&2,Nat>,W.four(lo,four(hi,Nil{})),four(lo,four(hi,Nil{})),halves(lo,four(hi,Nil{}))) :
    {end == output(xs,_) : S.Value}
  {==}

# The emitted instructions mask and then wrap each half to i32.
def wrapped(x: Nat) -> Nat:
  B.low(32n,B.low(32n,x))

def machine(+xs: List<&2,Nat>, +x: Nat) -> S.Value:
  chunks(xs,wrapped(x),wrapped(B.high(32n,x)))

def same(+xs: List<&2,Nat>, +x: Nat) ->
  {machine(xs,x) == chunks(xs,B.low(32n,x),W.upper(32n,x)) : S.Value}:
  %W.reduced(32n,x) :
    {machine(xs,x) == chunks(xs,_,W.upper(32n,x)) : S.Value}
  %W.reduced(32n,B.high(32n,x)) :
    {machine(xs,x) == chunks(xs,wrapped(x),_) : S.Value}
  {==}

def width(wide: Bool) -> W.Width:
  Bool.pick(W.Width,wide,W.Eight{},W.Four{})

def source(wide: Bool, xs: List<&2,Nat>, x: Nat, p: S.Policy) -> S.Value:
  match wide:
    case True{}:
      both(xs,x,p)
    case False{}:
      block(S.buffer(xs),S.word(x),p)

def target(wide: Bool, xs: List<&2,Nat>, x: Nat) -> S.Value:
  match wide:
    case True{}:
      machine(xs,x)
    case False{}:
      output(xs,added(Nil{},x))

def correct(+wide: Bool, +xs: List<&2,Nat>, +x: Nat) ->
  {source(wide,xs,x,S.Exact{}) == W.written(width(wide),True{},xs,x) : S.Value}:
  match wide:
    case True{}:
      Equal.trans(S.Value,both(xs,x,S.Exact{}),chunks(xs,B.low(32n,x),W.upper(32n,x)),
        W.written(W.Eight{},True{},xs,x),both_ok(xs,x,S.Exact{}),layout(xs,B.low(32n,x),W.upper(32n,x)))
    case False{}:
      little(xs,x,S.Exact{})

def compiled(+wide: Bool, +xs: List<&2,Nat>, +x: Nat, +p: S.Policy) ->
  {target(wide,xs,x) == source(wide,xs,x,p) : S.Value}:
  match wide:
    case True{}:
      +bytes = chunks(xs,B.low(32n,x),W.upper(32n,x))
      Equal.trans(S.Value,machine(xs,x),bytes,both(xs,x,p),same(xs,x),
        Equal.sym(S.Value,both(xs,x,p),bytes,both_ok(xs,x,p)))
    case False{}:
      Equal.sym(S.Value,block(S.buffer(xs),S.word(x),p),output(xs,added(Nil{},x)),block_ok(xs,Nil{},x,p))
