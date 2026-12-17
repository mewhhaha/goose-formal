import Base
import ./Semantics.bend as S
import ./OperandRows.bend as O
import ./NodeWrites.bend as N
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety

def tokens(+base: Nat, +field: Nat, +i: Nat,
           +ok: {S.choose(S.bit(N.valid(field)),
             S.choose(S.bit(N.valid(base)),S.bit(N.valid(i)),S.bit(False{})),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  N.fits(base) & N.fits(field) & N.fits(i):
  +rest = S.choose(S.bit(N.valid(base)),S.bit(N.valid(i)),S.bit(False{}))
  +both_ok = N.right(N.valid(field),rest,ok)
  (N.left(N.valid(base),S.bit(N.valid(i)),both_ok),
   (N.left(N.valid(field),rest,ok),N.right(N.valid(base),S.bit(N.valid(i)),both_ok)))

def checked(+xs: List<&2,List<&2,Nat>>, +base: Nat, +field: Nat,
            conditions: N.fits(base) & N.fits(field) & N.fits(1n+S.rows(xs))) ->
  {M.run(xs,base,field) == S.Good{L.answer(xs,base,field)} : S.Value}:
  (b_ok,rest) = conditions
  (f_ok,i_ok) = rest
  O.install(S.EmptyRecord{},xs,base,field,S.Exact{},N.cast(base,b_ok),N.cast(field,f_ok),N.cast(1n+S.rows(xs),i_ok))

def L.member(xs,base,field,ok):
  +xs = xs
  +base = base
  +field = field
  checked(xs,base,field,tokens(base,field,1n+S.rows(xs),ok))

def Safety.total(xs,base,field,ok):
  +xs = xs
  +base = base
  +field = field
  (L.answer(xs,base,field),L.member(xs,base,field,ok))

def Safety.satisfiable():
  (Nil{},(3n,(5n,{==})))

def guarded(xs: List<&2,List<&2,Nat>>, base: Nat,field: Nat,b: S.Value,f: S.Value) -> S.Value:
  O.build(S.EmptyRecord{},xs,N.narrow(base),N.narrow(field),S.Exact{},b,f)

def calls(+xs: List<&2,List<&2,Nat>>, +base: Nat, +field: Nat,
          conditions: N.fits(base) & N.fits(field) & N.fits(1n+S.rows(xs))) ->
  {guarded(xs,base,field,S.bit(N.valid(base)),S.bit(N.valid(field))) == M.run(xs,base,field) : S.Value}:
  (b_ok,rest) = conditions
  (f_ok,i_ok) = rest
  %Equal.sym(S.Value,S.bit(N.valid(field)),S.bit(True{}),f_ok) :
    {guarded(xs,base,field,S.bit(N.valid(base)),_) == M.run(xs,base,field) : S.Value}
  %Equal.sym(S.Value,S.bit(N.valid(base)),S.bit(True{}),b_ok) :
    {guarded(xs,base,field,_,S.bit(True{})) == M.run(xs,base,field) : S.Value}
  {==}

def Safety.calls(xs,base,field,ok):
  +xs = xs
  +base = base
  +field = field
  calls(xs,base,field,tokens(base,field,1n+S.rows(xs),ok))
