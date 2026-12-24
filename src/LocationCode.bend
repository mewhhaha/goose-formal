import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The quoted body has two nested choices. The outer block leaves with
# "<unknown>" from its first part. Its fourth level holds the location
# itself, and "<source>" stands behind it.
def outer() -> W.Code: C.block(20n,T.code())
def unknown() -> W.Code: C.block(0n,outer())
def known() -> W.Code: C.block(32n,outer())
def line() -> W.Code: C.block(0n,known())
def source() -> W.Code: C.after(1n,known())

def budget() -> Nat: W.allowance(T.code())

def part(+code: W.Code,f: W.Flow,+m: Nat,+limit: Nat) -> W.Flow:
  W.limited_in(code,f,m,limit,budget())

# Everything after the outer block, observed as the result.
def closed(f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  W.observe(part(C.after(21n,T.code()),W.leave(f),m,limit))

# Everything after the block that holds the known line.
def rest(f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  closed(part(C.after(33n,outer()),W.leave(f),m,limit),m,limit)

def ending(f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  rest(part(source(),W.leave(f),m,limit),m,limit)

# A test on the way does not change the observed result.
def chosen(+f: W.Flow,+m: Nat,+limit: Nat) -> {ending(f,m,limit) == ending(F.path(f),m,limit) : S.Value}:
  match f:
    case W.Fork{True{},+x,+y}: chosen(x,m,limit)
    case W.Fork{False{},+x,+y}: chosen(y,m,limit)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

# The result once execution has reached a point of the line's code.
def from(+tail: W.Code,f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  ending(part(tail,f,m,limit),m,limit)

# Instructions k to k+n of the line's code, and what follows them.
def piece(+k: Nat,+n: Nat) -> W.Code: C.take(n,C.after(k,line()),W.End{})

# Run one part of straight code. Its paths are chosen before the rest.
def forward(+p: J.Prefix,+tail: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+limit: Nat,
            ok: {F.path(part(J.emit(p,W.End{}),f,m,limit)) == g : W.Flow}) ->
  {from(J.emit(p,tail),f,m,limit) == from(tail,g,m,limit) : S.Value}:
  +a = part(J.emit(p,W.End{}),f,m,limit)
  +whole = part(J.emit(p,tail),f,m,limit)
  %Equal.sym(W.Flow,whole,part(tail,a,m,limit),J.compose_in(p,tail,f,m,limit,budget())) :
    {ending(_,m,limit) == from(tail,g,m,limit) : S.Value}
  %ok : {ending(part(tail,a,m,limit),m,limit) == ending(part(tail,_,m,limit),m,limit) : S.Value}
  %Equal.sym(S.Value,ending(part(tail,a,m,limit),m,limit),ending(F.path(part(tail,a,m,limit)),m,limit),chosen(part(tail,a,m,limit),m,limit)) :
    {_ == ending(part(tail,F.path(a),m,limit),m,limit) : S.Value}
  %Equal.sym(S.Value,ending(part(tail,F.path(a),m,limit),m,limit),ending(F.path(part(tail,F.path(a),m,limit)),m,limit),chosen(part(tail,F.path(a),m,limit),m,limit)) :
    {ending(F.path(part(tail,a,m,limit)),m,limit) == _ : S.Value}
  %F.through_limit(tail,a,m,budget(),limit) :
    {ending(F.path(part(tail,a,m,limit)),m,limit) == ending(_,m,limit) : S.Value}
  {==}
