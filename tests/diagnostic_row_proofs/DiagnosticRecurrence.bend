import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Fragments.bend as T
import ./DiagnosticGrid.bend as D
import ./DiagnosticCell.bend as M
import ./DiagnosticSource.bend as A
import ./DiagnosticAgreement.bend as V
import ./DiagnosticLoad.bend as L
import ./DiagnosticCandidate.bend as P

# A successful access is all this step needs. The diagonal price may
# be either zero or one, and the previous minimum is unrestricted.
def add(x: S.Value,amount: Nat,m: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Modulo{m},x,S.word(amount))

def choose(x: S.Value,amount: Nat,+best: Nat,+m: Nat) -> S.Value:
  +candidate = add(x,amount,m)
  S.choose(S.binary(S.SignedLt{},S.Modulo{m},candidate,S.word(best)),candidate,S.word(best))

def source(r: L.Row) -> G.Expr:
  match r:
    case L.Prev2{}: T.swap()
    case L.Prev{}: T.diagonal()
    case L.Curr{}: T.left()

def updated(+r: L.Row,j: Nat,best: Nat,cost: Nat,g: D.Grid,m: Nat) -> S.Value:
  G.eval(source(r),V.env(P.column(r,j),best,cost,g),S.Modulo{m})

def shape(+r: L.Row,+j: Nat,+best: Nat,+cost: Nat,+g: D.Grid,+m: Nat) ->
  {updated(r,j,best,cost,g,m) ==
   choose(A.get(P.slot(r,j),L.history(r,g)),P.price(r,cost),best,m) : S.Value}:
  match r:
    case L.Prev2{}: {==}
    case L.Prev{}: {==}
    case L.Curr{}: {==}

def up(+j: Nat,+g: D.Grid,+p: Nat,+text: List<&2,Nat>,+ls: W.Locals,+m: Nat,
       +fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {M.up(j,D.input(p,text,ls),g,m) == G.eval(T.up(),V.env(j,0n,0n,g),S.Modulo{m}) : S.Value}:
  +v = L.value(L.Prev{},j,g)
  +expected = S.word(S.sum(64n,v,1n))
  %Equal.sym(S.Value,M.up(j,D.input(p,text,ls),g,m),expected,L.up(j,g,p,text,ls,m,fit)) :
    {_ == G.eval(T.up(),V.env(j,0n,0n,g),S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,A.get(j,D.prev(g)),S.word(v),A.read(j,D.prev(g),fit)) :
    {expected == add(_,1n,m) : S.Value}
  {==}

def minimum(+r: L.Row,+j: Nat,+g: D.Grid,+best: Nat,+cost: Nat,+p: Nat,+text: List<&2,Nat>,
            +ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {M.value(15n,P.code(r),P.initial(r,j,best,cost,D.input(p,text,ls)),g,m) ==
   updated(r,j,best,cost,g,m) : S.Value}:
  +v = P.candidate(r,j,g,cost)
  +base = L.history(r,g)
  +amount = P.price(r,cost)
  +expected = M.least(best,v)
  +actual = M.value(15n,P.code(r),P.initial(r,j,best,cost,D.input(p,text,ls)),g,m)
  %Equal.sym(S.Value,actual,expected,P.result(r,j,g,best,cost,p,text,ls,m,fit)) :
    {_ == updated(r,j,best,cost,g,m) : S.Value}
  %Equal.sym(S.Value,updated(r,j,best,cost,g,m),choose(A.get(P.slot(r,j),base),amount,best,m),
    shape(r,j,best,cost,g,m)) : {expected == _ : S.Value}
  %Equal.sym(Nat,P.slot(r,j),j,P.predecessor(r,j)) :
    {expected == choose(A.get(_,base),amount,best,m) : S.Value}
  %Equal.sym(S.Value,A.get(j,base),S.word(L.value(r,j,g)),A.read(j,base,fit)) :
    {expected == choose(_,amount,best,m) : S.Value}
  V.choose(Z.compare(v,best),best,v)
