import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./PROOF.bend as User
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./LAWS.bend as L
import ./SpanInput.bend as F
import ./SpanRun.bend as Run

# The optimized prologue skips the entire loop on a nonpositive
# pattern length. The first signed source test then returns true.
def skip(+c: Cmp,+v: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(c)),S.bit(True{}),S.choose(S.bit(Cmp.is_lt(c)),v,S.bit(True{}))) ==
   S.choose(S.bit(Cmp.is_lt(c)),v,S.bit(True{})) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def positive(+buf: List<&2,Nat>,+at: Nat,+pat: List<&2,Nat>,+m: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(Z.compare(0n,S.count(pat)))),S.bit(True{}),Run.result(F.Pattern{buf,at,pat},m)) ==
   Run.result(F.Pattern{buf,at,pat},m) : S.Value}:
  +r = F.bytes(buf,at,pat)
  +policy : S.Policy = S.Modulo{m}
  +v = F.increment(S.word(0n),policy)
  body = S.choose(F.load(r,S.word(0n),policy),S.bit(False{}),S.seq(v,F.run(S.count(pat),r,v,policy)))
  skip(Z.compare(0n,S.count(pat)),body)

def guard(+c: Cmp,+v: S.Value) ->
  {S.choose(S.bit(Cmp.is_le(c)),v,S.bit(False{})) == S.choose(S.bit(Cmp.is_gt(c)),S.bit(False{}),v) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def enter(+buf: List<&2,Nat>, +at: Nat, +to: Nat, +pat: List<&2,Nat>, +p: Nat, +q: Nat, +m: Nat) ->
  {W.span(T.code(),T.inputs(buf,at,to,pat,p,q),m,3n) == F.matches(buf,S.bits64(at),S.bits64(to),pat,S.Modulo{m}) : S.Value}:
  +x = S.bits64(at)
  +end = S.bits64(to)
  +n = S.count(pat)
  +task : F.Task = F.Pattern{buf,x,pat}
  +c = Z.compare(S.sum(64n,x,n),end)
  +skip = S.bit(Cmp.is_ge(Z.compare(0n,n)))
  %guard(c,Run.result(task,m)) :
    {W.span(T.code(),T.inputs(buf,at,to,pat,p,q),m,3n) == _ : S.Value}
  %positive(buf,x,pat,m) :
    {W.span(T.code(),T.inputs(buf,at,to,pat,p,q),m,3n) == S.choose(S.bit(Cmp.is_le(c)),_,S.bit(False{})) : S.Value}
  %Run.entry(L.Slices{buf,pat},x,p,q,end,m) :
    {W.span(T.code(),T.inputs(buf,at,to,pat,p,q),m,3n) == S.choose(S.bit(Cmp.is_le(c)),S.choose(skip,S.bit(True{}),_),S.bit(False{})) : S.Value}
  {==}

def execute(+buf: List<&2,Nat>, +at: Nat, +to: Nat, +pat: List<&2,Nat>, +p: Nat, +q: Nat, +m: Nat) ->
  {W.span(T.code(),T.inputs(buf,at,to,pat,p,q),m,3n) == G.eval(C.tree(),C.inputs(buf,at,to,pat),S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(buf,at,to,pat),S.Modulo{m}),F.matches(buf,S.bits64(at),S.bits64(to),pat,S.Modulo{m}),
    User.raw(buf,at,to,pat,S.Modulo{m})) : {W.span(T.code(),T.inputs(buf,at,to,pat,p,q),m,3n) == _ : S.Value}
  enter(buf,at,to,pat,p,q,m)

def T.execution(buf,at,to,pat,p,q,m):
  execute(buf,at,to,pat,p,q,m)
