import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Product.bend as P
import ./Requires.bend as Requires
import ./Revision.bend as V
import ./Safety.bend as Safety
import ./Semantics.bend as S

def checked(+x: Nat,+w: Nat) ->
  {S.arithmetic(S.SignedMul{False{}},S.Exact{},x,w) == S.checked(P.exact(x,w),S.multiply(64n,x,w)) : S.Value}:
  %P.fits(x,w) : {S.arithmetic(S.SignedMul{False{}},S.Exact{},x,w) == S.checked(_,S.multiply(64n,x,w)) : S.Value}
  {==}

def L.outcome(n,wide):
  match wide:
    case True{}: checked(S.bits64(n),8n)
    case False{}: checked(S.bits64(n),4n)

def guard(+x: Nat,+w: Nat) ->
  {S.bit(S.product_fits(x,w)) == S.bit(P.exact(x,w)) : S.Value}:
  %P.fits(x,w) : {S.bit(S.product_fits(x,w)) == S.bit(_) : S.Value}
  {==}

def accepted(+n: Nat,+wide: Bool) ->
  {G.eval(Requires.entry(),C.inputs(n,wide),S.Exact{}) == S.bit(P.exact(S.bits64(n),L.width(wide))) : S.Value}:
  match wide:
    case True{}: guard(S.bits64(n),8n)
    case False{}: guard(S.bits64(n),4n)

def L.offset(n,wide,ok):
  +n = n
  +wide = wide
  +fits = P.exact(S.bits64(n),L.width(wide))
  +v = S.multiply(64n,S.bits64(n),L.width(wide))
  +test = G.eval(Requires.entry(),C.inputs(n,wide),S.Exact{})
  safe = Equal.trans(S.Value,S.bit(fits),test,S.bit(True{}),Equal.sym(S.Value,test,S.bit(fits),accepted(n,wide)),ok)
  %Equal.sym(S.Value,Model.run(n,wide),S.checked(fits,v),L.outcome(n,wide)) :
    {_ == S.word(v) : S.Value}
  %Equal.sym(Bool,fits,True{},V.bound(fits,safe)) :
    {S.checked(_,v) == S.word(v) : S.Value}
  {==}

def Safety.total(n,wide,ok):
  +n = n
  +wide = wide
  (S.Word{S.multiply(64n,S.bits64(n),L.width(wide))},L.offset(n,wide,ok))

def Safety.satisfiable():
  (0n,(False{},{==}))
