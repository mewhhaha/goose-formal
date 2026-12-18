import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./CursorGroups.bend as Q
import ./Groups.bend as F
import ./Immediate.bend as I
import ./LebWrite.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedWrite.bend as J
import ./Sleb.bend as T

# wb_signed_op always emits two groups in the signed 14-bit range.
# The shorter, one-group encoding belongs to its callers.
def pair(+x: Nat) -> List<&2,Nat>:
  [128n+B.low(7n,x),B.low(7n,S.signed_shift(x,7n))]

def bytes(+x: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Bool.and(S.lower_bound(13n,x),Z.fits(13n,x)),pair(x),T.bytes(x))

def result(xs: List<&2,Nat>,op: Nat,ds: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{xs,op <> ds}}

def fast(xs: List<&2,Nat>,op: Nat,+x: Nat) -> S.Value:
  I.done(I.triple(S.buffer(xs),S.word(op),P.marked(x),J.digit(S.signed_shift(x,7n))))

def triplet(+xs: List<&2,Nat>,+op: Nat,+x: Nat) ->
  {fast(xs,op,x) == result(xs,op,pair(x)) : S.Value}:
  +q = S.signed_shift(x,7n)
  %F.continuation(x) :
    {fast(xs,op,x) == I.done(I.triple(S.buffer(xs),S.word(op),_,S.word(B.low(7n,q)))) : S.Value}
  %F.digit(q) :
    {fast(xs,op,x) == I.done(I.triple(S.buffer(xs),S.word(op),P.marked(x),_)) : S.Value}
  {==}

def copy(xs: List<&2,Nat>,buf: S.Value) -> S.Value:
  S.bind(buf,+after => S.apply(~S.splice,S.buffer(xs),S.cursor_prefix(after)))

def slow(xs: List<&2,Nat>,op: Nat,x: Nat) -> S.Value:
  copy(xs,S.slice_groups(True{},S.scratch_byte(S.word(op),10n),S.word(1n),S.word(x)))

def fits(+ds: List<&2,Nat>,+rest: List<&2,Nat>) ->
  {Nat.is_le(S.count(ds),S.count(S.concat(ds,rest))) == True{} : Bool}:
  match ds:
    case Nil{}:
      match rest:
        case Nil{}: {==}
        case b <> more: {==}
    case b <> more: fits(more,rest)

# Prove the append reads only the written prefix. The tail can be
# arbitrary, so zero padding cannot hide an extra copied byte.
def prefix(+xs: List<&2,Nat>,+ds: List<&2,Nat>,+tail: List<&2,Nat>) ->
  {copy(xs,S.Good{S.Pair{S.View{0n,S.count(S.concat(ds,tail)),S.concat(ds,tail)},S.Word{S.count(ds)}}}) ==
   S.Good{S.Buffer{xs,ds}} : S.Value}:
  +region = S.concat(ds,tail)
  +end = S.count(ds)
  +ok = Nat.is_le(end,S.count(region))
  %Equal.sym(Bool,ok,True{},fits(ds,tail)) :
    {S.apply(~S.splice,S.buffer(xs),S.within(_,S.Good{S.Buffer{Nil{},S.take_bytes(end,region)}})) ==
     S.Good{S.Buffer{xs,ds}} : S.Value}
  %Q.prefix(ds,tail) : {S.Good{S.Buffer{xs,S.take_bytes(end,region)}} == S.Good{S.Buffer{xs,_}} : S.Value}
  {==}

def scratch(+xs: List<&2,Nat>,+op: Nat,+ds: List<&2,Nat>) ->
  {copy(xs,S.Good{Q.result(ds,op <> S.zero_rows(10n),1n)}) == result(xs,op,ds) : S.Value}:
  +tail = Q.drop(S.count(ds),S.zero_rows(10n))
  +data : List<&2,Nat> = op <> S.concat(ds,tail)
  %Equal.sym(Nat,Nat.add(S.count(ds),1n),1n+Nat.add(S.count(ds),0n),A.right_succ(S.count(ds),0n)) :
    {copy(xs,S.Good{S.Pair{S.View{0n,S.count(data),data},S.Word{_}}}) == result(xs,op,ds) : S.Value}
  %Equal.sym(Nat,Nat.add(S.count(ds),0n),S.count(ds),A.right_zero(S.count(ds))) :
    {copy(xs,S.Good{S.Pair{S.View{0n,S.count(data),data},S.Word{1n+_}}}) == result(xs,op,ds) : S.Value}
  prefix(xs,op <> ds,tail)

def written(+xs: List<&2,Nat>,+op: Nat,+x: Nat) ->
  {slow(xs,op,x) == result(xs,op,T.bytes(x)) : S.Value}:
  +data : List<&2,Nat> = op <> S.zero_rows(10n)
  %Equal.sym(S.Value,S.slice_groups(True{},S.view(data),S.word(1n),S.word(x)),
    S.Good{Q.result(T.bytes(x),data,1n)},Q.valid(True{},data,1n,x,{==})) :
    {copy(xs,_) == result(xs,op,T.bytes(x)) : S.Value}
  scratch(xs,op,T.bytes(x))

def pick(+lower: Bool,+upper: Bool,+xs: List<&2,Nat>,+op: Nat,+a: List<&2,Nat>,+b: List<&2,Nat>) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(lower),S.bit(upper)),result(xs,op,a),result(xs,op,b)) ==
   result(xs,op,Bool.pick(List<&2,Nat>,Bool.and(lower,upper),a,b)) : S.Value}:
  match lower upper:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def source(+xs: List<&2,Nat>,+op: Nat,+x: Nat) -> S.Value:
  S.choose(J.predicate(13n,x,J.medium(x)),fast(xs,op,x),slow(xs,op,x))

def emit(+xs: List<&2,Nat>,+op: Nat,+x: Nat) ->
  {source(xs,op,x) == result(xs,op,bytes(x)) : S.Value}:
  +guard = J.predicate(13n,x,J.medium(x))
  %Equal.sym(S.Value,fast(xs,op,x),result(xs,op,pair(x)),triplet(xs,op,x)) :
    {S.choose(guard,_,slow(xs,op,x)) == result(xs,op,bytes(x)) : S.Value}
  %Equal.sym(S.Value,slow(xs,op,x),result(xs,op,T.bytes(x)),written(xs,op,x)) :
    {S.choose(guard,result(xs,op,pair(x)),_) == result(xs,op,bytes(x)) : S.Value}
  pick(S.lower_bound(13n,x),Z.fits(13n,x),xs,op,pair(x),T.bytes(x))
