import Base
import ./StatementLinks.bend as L
import ./Finite.bend as F
import ./Bits.bend as B
import ./Goose.bend as G
import ./Semantics.bend as S

# A value law only. A declined guard selects the outer continuation after
# two successful strict bindings. No recursive result is required here.
def decline(+sym: S.Atom, +decl: S.Atom, early: S.Value,
            +tail: G.Expr, +outer: G.Env, +mode: S.Policy) ->
  {S.bind(S.Good{sym}, +x => S.bind(S.Good{decl}, +y =>
     S.choose(S.bit(False{}), early, G.execute(tail,outer,mode)))) ==
   G.execute(tail,outer,mode) : S.Value}:
  {==}

def both(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def gate(eq: S.Value, valid: S.Value, numeric: S.Value) -> S.Value:
  both(both(eq,valid),numeric)

def first(+b: Bool, +v: S.Value, +f: S.Value,
          yes: F.Passed(S.predicate(gate(S.bit(b),v,f)))) -> F.Passed(Some{b}):
  match b:
    case False{}: match yes:
    case True{}: Unit{}

def same(k: Nat, tag: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.word(k),S.word(tag))

# Value semantics of the ordered suffix. Each RHS and branch answer
# can be any value, including a fault.
def suffix(+k: Nat, bt: S.Value, by: S.Value, it: S.Value, iy: S.Value,
           ut: S.Value, uy: S.Value, xt: S.Value, xy: S.Value) -> S.Value:
  S.choose(both(same(k,11n),bt),by,
  S.choose(both(same(k,27n),it),iy,
  S.choose(both(same(k,18n),ut),uy,
  S.choose(both(same(k,19n),xt),xy,S.bit(False{})))))

# Derive the name tag from the successful outer conjunction, with the
# signed 32-bit field promoted to the width of the module constants.
def name_suffix(+k: Nat, +v: S.Value, +f: S.Value,
                +bt: S.Value, +by: S.Value, +it: S.Value, +iy: S.Value,
                +ut: S.Value, +uy: S.Value, +xt: S.Value, +xy: S.Value,
                yes: F.Passed(S.predicate(gate(
                  S.binary(S.Eq{},S.Exact{},S.widen32(S.word(k)),S.word(17n)),v,f)))) ->
  {suffix(B.extend(31n,32n,k),bt,by,it,iy,ut,uy,xt,xy) == S.bit(False{}) : S.Value}:
  %Equal.sym(Nat,B.extend(31n,32n,k),17n,
    F.reflect(B.extend(31n,32n,k),17n,first(Nat.is_eq(B.extend(31n,32n,k),17n),v,f,yes))) :
    {suffix(_,bt,by,it,iy,ut,uy,xt,xy) == S.bit(False{}) : S.Value}
  {==}

# Links are root-relative IR node numbers. Each guard names its test
# and block. The final return names the expression it returns.
def rest() -> List<&2,List<&2,Nat>>:
  [[140n,129n,130n],[169n,149n,150n],[189n,178n,179n],[288n,218n,219n],[290n,289n]]

def ordered() ->
  {L.links() == [118n,60n,61n] <> [117n,103n,104n] <> rest() : List<&2,List<&2,Nat>>}:
  {==}

# Separate the local return from the path that leaves both bindings.
# A failed guard or a non-Boolean answer cannot select either outcome.
type Exit is Data:
  Resume{env: G.Env, tail: List<&2,List<&2,Nat>>}
  Returned{answer: Bool}
  Failed{}

def leave(test: S.Value, result: S.Value, inside: G.Env, links: List<&2,List<&2,Nat>>) -> Exit:
  match test:
    case S.Good{S.Bit{True{}}}:
      match result:
        case S.Good{S.Bit{b}}: Returned{b}
        case _: Failed{}
    case S.Good{S.Bit{False{}}}:
      match inside links:
        case G.Bind{i,S.Good{a},G.Bind{j,S.Good{b},outer}} head<>nested<>tail:
          Resume{outer,tail}
        case _ _: Failed{}
    case _: Failed{}

def frame(i: Nat, j: Nat, sym: S.Atom, decl: S.Atom, outer: G.Env) -> G.Env:
  G.Bind{j,S.Good{decl},G.Bind{i,S.Good{sym},outer}}

def restored(+i: Nat, +j: Nat, +sym: S.Atom, +decl: S.Atom, +outer: G.Env, +answer: S.Value) ->
  {leave(S.bit(False{}),answer,frame(i,j,sym,decl,outer),L.links()) ==
   Resume{outer,rest()} : Exit}:
  {==}

def returned_false(+inside: G.Env) ->
  {leave(S.bit(True{}),S.bit(False{}),inside,L.links()) == Returned{False{}} : Exit}:
  {==}

def failed_guard(+inside: G.Env, +answer: S.Value) ->
  {leave(S.Fault{},answer,inside,L.links()) == Failed{} : Exit}:
  {==}

# The continuation is indexed by the entire remaining statement list.
# The lemma is parametric in its interpretation, including possible faults.
def apply_exit(k: List<&2,List<&2,Nat>> -> G.Expr, out: Exit, mode: S.Policy) -> S.Value:
  match out:
    case Resume{env,tail}: G.execute(k(tail),env,mode)
    case Returned{b}: S.bit(b)
    case Failed{}: S.Fault{}

def joined(k: List<&2,List<&2,Nat>> -> G.Expr, +i: Nat, +j: Nat, +sym: S.Atom, +decl: S.Atom, +outer: G.Env, +early: S.Value,
           +mode: S.Policy) ->
  {S.bind(S.Good{sym}, +x => S.bind(S.Good{decl}, +y =>
     S.choose(S.bit(False{}), early, G.execute(k(rest()),outer,mode)))) ==
   apply_exit(k,leave(S.bit(False{}),early,frame(i,j,sym,decl,outer),L.links()),mode) : S.Value}:
  decline(sym,decl,early,k(rest()),outer,mode)
