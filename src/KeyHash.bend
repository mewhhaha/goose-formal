import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Model.bend as M
import ./Hash.bend as H
import ./Window.bend as Win

# The inline hash traversal starts from a subview of the original
# program text. The loop index stays relative to that subview.
def update(h: S.Value, x: S.Value) -> S.Value:
  S.binary(S.Multiply{32n},S.Exact{},S.binary(S.BitXor{32n},S.Exact{},h,S.widen_unsigned(x)),
    S.literal32([19n,3n,0n,8n]))

def raw(n: Nat, i: Nat, a: Win.Range, h: List<&2,Bool>) -> Nat:
  B.value(H.encoded(Win.bytes(n,i,a),32n,H.prime_bits(),h))

def scan(n: Nat, i: Nat, a: Win.Range, h: List<&2,Bool>) -> S.Value:
  M.traverse1(n,Win.view(a),S.Good{S.Flags{h}},i)

def advance(+n: Nat, +i: Nat, +a: Win.Range, +h: List<&2,Bool>,
            read: {S.apply(~S.index,Win.view(a),S.word(i)) == S.word(Win.byte(a,i)) : S.Value} & Win.Live(n,1n+i,a),
            next: @+v:List<&2,Bool> -> Win.Live(n,1n+i,a) -> {scan(n,1n+i,a,v) == S.word(raw(n,1n+i,a,v)) : S.Value}) ->
  {scan(1n+n,i,a,h) == S.word(raw(1n+n,i,a,h)) : S.Value}:
  (p,u) = read
  +first = S.apply(~S.index,Win.view(a),S.word(i))
  %Equal.sym(S.Value,first,S.word(Win.byte(a,i)),p) :
    {S.bind(_,+c => S.bind(update(S.Good{S.Flags{h}},c),
      +v => M.traverse1(n,Win.view(a),v,1n+i))) == S.word(raw(1n+n,i,a,h)) : S.Value}
    next(H.push(32n,H.prime_bits(),h,Win.byte(a,i)),u)

def walk(n: Nat, +i: Nat, +a: Win.Range, +h: List<&2,Bool>, live: Win.Live(n,i,a)) ->
  {scan(n,i,a,h) == S.word(raw(n,i,a,h)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k: advance(k,i,a,h,Win.index(k,i,a,Win.read(k,i,a,live)),
      +v => next => walk(k,1n+i,a,v,next))

def answer(+a: Win.Range, valid: Win.Valid(a)) ->
  {M.callee0(Win.view(a)) == S.word(H.fold(Win.bytes(Win.size(a),0n,a),32n,B.value(H.prime_bits()),B.value(H.seed_bits()))) : S.Value}:
  %H.representation(Win.bytes(Win.size(a),0n,a),32n,H.prime_bits(),H.seed_bits()) : {M.callee0(Win.view(a)) == S.word(_) : S.Value}
    walk(Win.size(a),0n,a,H.seed_bits(),({==},valid))
