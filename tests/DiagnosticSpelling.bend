import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Refine.bend as R
import ./Capture.bend as C
import ./Requires.bend as Q
import ./LocationCases.bend as X
import ./LocationEntry.bend as E
import ./LocationText.bend as T
import ./LocationTree.bend as Tr

# A stack token is already the word read by load64. Applying the ABI
# conversion at the outer boundary gives the same environment.
def inputs(+p: X.Program,+i: Nat,+xs: List<&2,Nat>) ->
  {C.inputs(X.bytes(p),X.sources(p),X.tokens(p),i,xs) == Tr.env(p,S.bits64(i),xs) : G.Env}:
  {==}

def Allowed(+p: X.Program,+t: Nat,+xs: List<&2,Nat>) -> Type:
  {G.eval(Q.entry(),Tr.env(p,t,xs),S.Exact{}) == S.bit(True{}) : S.Value}

def suffix(+p: X.Program,t: Nat) -> List<&2,Nat>:
  T.described(X.bytes(p),X.sources(p),X.tokens(p),t)

# Instantiate the ordinary entry condition of format_token_location.
# Its exact evaluation gives bytes computed independently from the
# path and the text. A successful value survives wrapping execution.
def admitted(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,ok: Allowed(p,t,xs)) ->
  E.Admitted(E.entry(X.negative(t),X.beyond(t,S.rows(X.tokens(p))),Nat.is_lt(t,S.rows(X.tokens(p))),p,t)):
  ok

def rendered(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+m: Nat,ok: Allowed(p,t,xs)) ->
  {X.answer(p,t,xs) == S.Good{S.Buffer{xs,suffix(p,t)}} : S.Value}:
  +wrapped = G.eval(C.tree(),Tr.env(p,t,xs),S.Modulo{m})
  +out : S.Atom = S.Buffer{xs,suffix(p,t)}
  Equal.trans(S.Value,X.answer(p,t,xs),wrapped,S.Good{out},
    Equal.sym(S.Value,wrapped,X.answer(p,t,xs),Tr.source(p,t,xs,m)),
    R.returned(C.tree(),Tr.env(p,t,xs),m,out,E.exact(p,t,xs,admitted(p,t,xs,ok))))
