import Base
import ./Signed.bend as Z
import ./Positive.bend as P
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./Token.bend as T

# Keep the potentially faulting addition separate from the stores.
def finish(+next: S.Value, old: S.Value) -> S.Value:
  +a = S.update(next,old,22n)
  +b = S.update(S.boundary(True{},0n),a,23n)
  +c = S.update(S.boundary(True{},0n),b,24n)
  +d = S.update(S.boundary(True{},0n),c,25n)
  +e = S.update(S.boundary(True{},0n),d,26n)
  +f = S.update(S.bit(False{}),e,85n)
  +g = S.update(S.bit(False{}),f,86n)
  S.seq(a,S.seq(b,S.seq(c,S.seq(d,S.seq(e,S.seq(f,S.seq(g,S.update(S.bit(False{}),g,87n))))))))

def checked(+b: Bool, +n: Nat, ok: T.Active(S.bit(b))) ->
  {S.checked(b,n) == S.word(n) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      match ok:

def L.reset(first,last,validated,epoch,barrier,shrink,store,kill,stores,shallow,shrinks,ok):
  +epoch = epoch
  +safe = S.safe(S.Plus{},63n,epoch,1n)
  +n = S.sum(64n,epoch,1n)
  +old = S.put(17n,S.boundary(True{},0n),S.put(18n,S.boundary(True{},0n),S.put(19n,S.bit(False{}),
    S.put(22n,S.word(epoch),S.put(23n,S.word(barrier),S.put(24n,S.word(shrink),S.put(25n,S.word(store),
    S.put(26n,S.word(kill),S.put(85n,S.bit(stores),S.put(86n,S.bit(shallow),S.put(87n,S.bit(shrinks),S.blank())))))))))))
  %Equal.sym(S.Value,S.checked(safe,n),S.word(n),checked(safe,n,T.yes(S.bit(safe),ok))) :
    {finish(_,old) == S.Good{L.cleared(epoch)} : S.Value}
  {==}

def Safety.total(a,b,c,epoch,d,e,f,g,h,i,j,ok):
  +epoch = epoch
  (L.cleared(epoch),L.reset(a,b,c,epoch,d,e,f,g,h,i,j,ok))

# Zero is an admissible initial epoch. Use the signed rank theorem
# so the elaborator need not construct 2^63 as a unary natural.
def initial(+epoch: Nat, valid: Z.Below(Nat.add(epoch,1n),Z.weight(63n))) ->
  {G.eval(Requires.entry(),C.inputs(0n,0n,False{},epoch,0n,0n,0n,0n,False{},False{},False{}),
   S.Exact{}) == S.bit(True{}) : S.Value}:
  %P.safe(63n,epoch,1n,valid) : {S.bit(S.safe(S.Plus{},63n,epoch,1n)) == S.bit(_) : S.Value}
  {==}

def Safety.satisfiable():
  (0n,(0n,(False{},(0n,(0n,(0n,(0n,(0n,(False{},(False{},(False{},initial(0n,Unit{}))))))))))))
