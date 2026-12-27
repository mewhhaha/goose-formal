import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Goose.bend as G
import ./SelectedFlow.bend as F
import ./Fragments.bend as T
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticLoad.bend as L
import ./DiagnosticSource.bend as A
import ./DiagnosticRotate.bend as R
import ./DiagnosticCopy.bend as C
import ./DiagnosticSeed.bend as B
import ./DiagnosticResult.bend as H

def view(r: L.Row,x: Maybe<&2,W.State>) -> S.Value:
  A.view(Nat.mul(L.base(r),8n),x)

def join(+r: L.Row,+actual: Maybe<&2,W.State>,+expected: W.State,+rhs: S.Value,
         ok: {actual == Some{expected} : Maybe<&2,W.State>},
         eq: {rhs == view(r,Some{expected}) : S.Value}) ->
  {view(r,actual) == rhs : S.Value}:
  %Equal.sym(Maybe<&2,W.State>,actual,Some{expected},ok) : {view(r,_) == rhs : S.Value}
  Equal.sym(S.Value,rhs,view(r,Some{expected}),eq)

def env(+g: D.Grid) -> G.Env:
  A.arrays(D.prev2(g),D.prev(g),D.curr(g))

def seed_prev(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {view(L.Prev{},R.seed(j,g,ls,m)) == G.eval(T.seed_prev(),G.Bind{9n,S.word(j),env(g)},S.Modulo{m}) : S.Value}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      rhs = G.eval(T.seed_prev(),G.Bind{9n,S.word(j),env(here)},S.Modulo{m})
      join(L.Prev{},R.seed(j,here,ls,m),R.seeded(Nat.mul(j,8n),j,here),rhs,
        B.seed(j,here,ls,m,fit),A.seed_b(j,a,b,c,m,fit))

def seed_prev2(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {view(L.Prev2{},R.seed(j,g,ls,m)) ==
   G.eval(T.seed_prev2(),G.Bind{9n,S.word(j),env(B.after(j,g))},S.Modulo{m}) : S.Value}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      rhs = G.eval(T.seed_prev2(),G.Bind{9n,S.word(j),env(B.after(j,here))},S.Modulo{m})
      join(L.Prev2{},R.seed(j,here,ls,m),R.seeded(Nat.mul(j,8n),j,here),rhs,
        B.seed(j,here,ls,m,fit),A.seed_a(j,a,D.prev(B.after(j,here)),c,m,fit))

def start(+i: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat) ->
  {view(L.Curr{},R.frame(Q.preamble(),W.SetAt{9n,W.Long{i},ls},g,m)) ==
   G.eval(T.start(),G.Bind{10n,S.word(i),env(g)},S.Modulo{m}) : S.Value}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      rhs = G.eval(T.start(),G.Bind{10n,S.word(i),env(here)},S.Modulo{m})
      join(L.Curr{},R.frame(Q.preamble(),W.SetAt{9n,W.Long{i},ls},here,m),R.stored(here,0n,i),rhs,
        R.start_row(i,here,ls,m),A.start(i,a,b,c,m))

def save(+j: Nat,+v: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {view(L.Curr{},R.save(j,v,g,ls,m)) ==
   G.eval(T.save(),G.Bind{14n,S.word(j),G.Bind{17n,S.word(v),env(g)}},S.Modulo{m}) : S.Value}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      rhs = G.eval(T.save(),G.Bind{14n,S.word(j),G.Bind{17n,S.word(v),env(here)}},S.Modulo{m})
      join(L.Curr{},R.save(j,v,here,ls,m),R.stored(here,Nat.mul(j,8n),v),rhs,
        H.save(j,v,here,ls,m,fit),A.save(j,v,a,b,c,m,fit))

def rotate_prev2(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {view(L.Prev2{},R.rotate(j,g,ls,m)) ==
   G.eval(T.rotate_prev2(),G.Bind{18n,S.word(j),env(g)},S.Modulo{m}) : S.Value}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      rhs = G.eval(T.rotate_prev2(),G.Bind{18n,S.word(j),env(here)},S.Modulo{m})
      join(L.Prev2{},R.rotate(j,here,ls,m),R.rotated(Nat.mul(j,8n),here),rhs,
        C.rotation(j,here,ls,m,fit),A.rotate_a(j,a,b,c,m,fit))

def rotate_prev(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {view(L.Prev{},R.rotate(j,g,ls,m)) ==
   G.eval(T.rotate_prev(),G.Bind{18n,S.word(j),env(C.mid(j,g))},S.Modulo{m}) : S.Value}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      rhs = G.eval(T.rotate_prev(),G.Bind{18n,S.word(j),env(C.mid(j,here))},S.Modulo{m})
      join(L.Prev{},R.rotate(j,here,ls,m),R.rotated(Nat.mul(j,8n),here),rhs,
        C.rotation(j,here,ls,m,fit),A.rotate_b(j,D.prev2(C.mid(j,here)),b,c,m,fit))

def returned(f: W.Flow) -> S.Value:
  match f:
    case W.Jump{0n,ls,st}: W.result(W.Push{W.get(ls,3n),W.EmptyStack{}})
    case _: S.Fault{}

def answer(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {returned(F.path(D.run(Q.answer(),H.input(j,ls),g,m))) ==
   G.eval(T.answer(),G.Bind{4n,S.word(j),env(g)},S.Modulo{m}) : S.Value}:
  +actual = F.path(D.run(Q.answer(),H.input(j,ls),g,m))
  +rhs = G.eval(T.answer(),G.Bind{4n,S.word(j),env(g)},S.Modulo{m})
  %Equal.sym(W.Flow,actual,H.result(j,g,ls),H.answer(j,g,ls,m,fit)) : {returned(_) == rhs : S.Value}
  Equal.sym(S.Value,rhs,S.word(C.value_a(j,g)),A.answer(j,D.prev2(g),D.prev(g),D.curr(g),m,fit))
