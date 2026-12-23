import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Q
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./FloatCast.bend as F
import ./FloatSource.bend as FS
import ./NumericForm.bend as NF
import ./NumericResult.bend as NU
import ./Token.bend as Tk

# The entry condition allows a NaN only for a built-in type other than f32.
def Entry(+low: Bool,+inside: Bool,+ordered: Bool,+single: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.choose(S.bit(low),S.bit(True{}),S.bit(inside)),
    S.choose(S.bit(ordered),S.bit(True{}),S.choose(S.bit(low),S.bit(Bool.not(single)),S.bit(False{}))))

def known(+low: Bool,+inside: Bool,+ordered: Bool,+single: Bool,
          ok: {Entry(low,inside,ordered,single) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(low),S.bit(True{}),S.bit(inside)) == S.bit(True{}) : S.Value}:
  match low inside:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: ok

def round(+x: Nat) ->
  {S.choose(S.bit(S.ordered32(S.demoted64(x))),S.f64(S.promoted32(S.demoted64(x))),S.Fault{}) ==
   S.f64(S.promoted32(S.demoted64(x))) : S.Value}:
  %Equal.sym(Bool,S.ordered32(S.demoted64(x)),True{},F.ordered(x)) :
    {S.choose(S.bit(_),S.f64(S.promoted32(S.demoted64(x))),S.Fault{}) == S.f64(S.promoted32(S.demoted64(x))) : S.Value}
  {==}

def narrow(+single: Bool,+x: Nat,ok: {S.ordered64(x) == True{} : Bool}) ->
  {S.choose(S.bit(single),S.promote(S.demote(S.f64(x))),S.f64(x)) ==
   S.f64(Bool.pick(Nat,single,S.promoted32(S.demoted64(x)),x)) : S.Value}:
  match single:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,S.ordered64(x),True{},ok) :
        {S.promote(S.choose(S.bit(_),S.f32(S.demoted64(x)),S.Fault{})) == S.f64(S.promoted32(S.demoted64(x))) : S.Value}
      round(x)

def Kept(+low: Bool,+id: Nat,+other: Nat,+x: Nat,+single: Bool) -> Type:
  {S.choose(S.bit(Nat.is_eq(Bool.pick(Nat,low,id,other),10n)),S.promote(S.demote(S.f64(x))),S.f64(x)) ==
   S.f64(Bool.pick(Nat,Nat.is_eq(Bool.pick(Nat,low,id,other),10n),S.promoted32(S.demoted64(x)),x)) : S.Value}

def keep(+low: Bool,+inside: Bool,+id: Nat,+other: Nat,+x: Nat,+single: Bool,
         at: {Nat.is_eq(id,10n) == single : Bool},
         ok: {Entry(low,inside,False{},single) == S.bit(True{}) : S.Value}) -> Kept(low,id,other,x,single):
  match low inside single:
    case True{} _ False{}:
      %Equal.sym(Bool,Nat.is_eq(id,10n),False{},at) :
        {S.choose(S.bit(_),S.promote(S.demote(S.f64(x))),S.f64(x)) ==
         S.f64(Bool.pick(Nat,_,S.promoted32(S.demoted64(x)),x)) : S.Value}
      {==}
    case True{} _ True{}: Empty.absurd(Kept(True{},id,other,x,True{}),Tk.yes(S.bit(False{}),ok))
    case False{} True{} +s: Empty.absurd(Kept(False{},id,other,x,s),Tk.yes(S.bit(False{}),ok))
    case False{} False{} +s: Empty.absurd(Kept(False{},id,other,x,s),Tk.yes(S.bit(False{}),ok))

def choice(+low: Bool,+inside: Bool,+ordered: Bool,+id: Nat,+other: Nat,+x: Nat,
           at: {S.ordered64(x) == ordered : Bool},
           ok: {Entry(low,inside,ordered,Nat.is_eq(id,10n)) == S.bit(True{}) : S.Value}) ->
  {FS.branch(S.word(Bool.pick(Nat,low,id,other)),x,S.Exact{}) ==
   S.f64(Bool.pick(Nat,Nat.is_eq(Bool.pick(Nat,low,id,other),10n),S.promoted32(S.demoted64(x)),x)) : S.Value}:
  match ordered:
    case True{}: narrow(Nat.is_eq(Bool.pick(Nat,low,id,other),10n),x,at)
    case False{}: keep(low,inside,id,other,x,Nat.is_eq(id,10n),{==},ok)

def translation(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+x: Nat) ->
  {M.run(xs,ty,x) == G.eval(C.tree(),C.inputs(xs,ty,x),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ty,x),S.Exact{}),
    FS.branch(NF.run(xs,S.bits64(ty),S.Exact{}),x,S.Exact{}),FS.raw(xs,ty,x,S.Exact{})) : {M.run(xs,ty,x) == _ : S.Value}
  FS.model(xs,ty,x)

def L.converted(xs,ty,x,ok):
  +xs = xs
  +ty = ty
  +x = x
  +ok = ok
  +id = S.bits64(ty)
  +low = Cmp.is_le(Z.compare(id,11n))
  +inside = Nat.is_lt(id,S.rows(xs))
  +kind = NU.result(xs,id)
  %Equal.sym(S.Value,M.run(xs,ty,x),FS.branch(NF.run(xs,id,S.Exact{}),x,S.Exact{}),FS.model(xs,ty,x)) :
    {_ == S.f64(L.value(xs,ty,x)) : S.Value}
  %Equal.sym(S.Value,NF.run(xs,id,S.Exact{}),S.word(kind),
    NU.total(xs,id,known(low,inside,S.ordered64(x),Nat.is_eq(id,10n),ok))) :
    {FS.branch(_,x,S.Exact{}) == S.f64(L.value(xs,ty,x)) : S.Value}
  choice(low,inside,S.ordered64(x),id,NU.alias(xs,id,S.row_at(xs,id)),x,{==},ok)

def Safety.total(xs,ty,x,ok):
  +xs = xs
  +ty = ty
  +x = x
  (S.Float{64n,L.value(xs,ty,x)},L.converted(xs,ty,x,ok))

def Safety.satisfiable():
  ([],(10n,(0n,{==})))

# The type query needs only the first half of the entry condition.
def inputs(+xs: List<&2,List<&2,Nat>>,+id: Nat,+x: Nat) -> G.Env:
  G.Bind{2n,S.f64(x),G.Bind{1n,S.word(id),G.Bind{0n,S.put(5n,S.table(xs),S.blank()),G.EmptyEnv{}}}}

def checked(+xs: List<&2,List<&2,Nat>>,+id: Nat,+x: Nat,
            ok: {S.choose(S.bit(Cmp.is_le(Z.compare(id,11n))),S.bit(True{}),S.bit(Nat.is_lt(id,S.rows(xs)))) == S.bit(True{}) : S.Value}) ->
  {G.eval(K.enforce(C.tree(),Q.rules()),inputs(xs,id,x),S.Exact{}) == G.eval(C.tree(),inputs(xs,id,x),S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  +query = G.eval(C.body1(),G.Bind{4n,S.word(id),G.Bind{3n,S.put(5n,S.table(xs),S.blank()),inputs(xs,id,x)}},p)
  %Equal.sym(S.Value,S.choose(S.bit(Cmp.is_le(Z.compare(id,11n))),S.bit(True{}),S.bit(Nat.is_lt(id,S.rows(xs)))),S.bit(True{}),ok) :
    {FS.branch(S.choose(_,query,S.Fault{}),x,p) == G.eval(C.tree(),inputs(xs,id,x),p) : S.Value}
  {==}

def Safety.calls(xs,ty,x,ok):
  +id = S.bits64(ty)
  checked(xs,id,x,known(Cmp.is_le(Z.compare(id,11n)),Nat.is_lt(id,S.rows(xs)),S.ordered64(x),Nat.is_eq(id,10n),ok))
