import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z

# The signed lower and upper checks must agree with the unsigned row
# check whenever the former admit an index. Even an arbitrary logical
# table whose length has the high bit set satisfies this implication.
def Overshoot(hi: Cmp) -> Type:
  match hi:
    case LT{}:
      Empty
    case _:
      Unit

def Outside(lo: Cmp, hi: Cmp) -> Type:
  match lo:
    case LT{}:
      Unit
    case _:
      Overshoot(hi)

def Covered(inside: Bool, lo: Cmp, hi: Cmp) -> Type:
  match inside:
    case True{}:
      Unit
    case False{}:
      Outside(lo,hi)

def lower(+inside: Bool, +hi: Cmp) -> Covered(inside,LT{},hi):
  match inside:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def upper(+inside: Bool, +lo: Cmp) -> Covered(inside,lo,GT{}):
  match inside lo:
    case True{} _:
      Unit{}
    case False{} LT{}:
      Unit{}
    case False{} EQ{}:
      Unit{}
    case False{} GT{}:
      Unit{}

def ordered(+lo: Cmp, +hi: Cmp) -> Covered(Cmp.is_lt(hi),lo,hi):
  match lo hi:
    case LT{} _:
      lower(Cmp.is_lt(hi),hi)
    case _ LT{}:
      Unit{}
    case EQ{} EQ{}:
      Unit{}
    case GT{} EQ{}:
      Unit{}
    case EQ{} GT{}:
      Unit{}
    case GT{} GT{}:
      Unit{}

def signed(+neg: Bool, +huge: Bool, +i: Nat, +size: Nat) ->
  Covered(Nat.is_lt(i,size),Z.order(neg,False{},i,0n),Z.order(neg,huge,i,size)):
  match neg huge:
    case True{} _:
      lower(Nat.is_lt(i,size),Z.order(True{},huge,i,size))
    case False{} True{}:
      upper(Nat.is_lt(i,size),Nat.cmp(i,0n))
    case False{} False{}:
      ordered(Nat.cmp(i,0n),Nat.cmp(i,size))

def covered(+id: Nat, +size: Nat) ->
  Covered(Nat.is_lt(id,size),Z.compare(id,0n),Z.compare(id,size)):
  signed(Z.high(63n,id),Z.high(63n,size),id,size)

# Guess which subexpressions refer to the index. The caller must
# prove the resulting term converts
# to the exact model for the given table, index and body.
type Mode is Data:
  Plain{}
  Row{inside: Bool, lo: Cmp, hi: Cmp}

def access(inside: Bool, table: S.Value, address: S.Value) -> S.Value:
  match table address:
    case S.Good{S.Table{rows}} S.Good{S.Pair{S.Word{i},S.Word{k}}}:
      S.within(inside,S.word(S.cell(S.row_at(rows,i),k)))
    case _ _:
      S.Fault{}

def borrow(inside: Bool, table: S.Value, index: S.Value) -> S.Value:
  match table index:
    case S.Good{S.Table{rows}} S.Good{S.Word{i}}:
      S.within(inside,S.Good{S.Row{S.row_at(rows,i)}})
    case _ _:
      S.apply(~S.index,table,index)

def compare(+op: S.Op, +x: G.Expr, +y: G.Expr, inside: Bool, lo: Cmp, hi: Cmp,
            a: S.Value, b: S.Value) -> S.Value:
  match op x y:
    case S.Lt{} G.Name{i} G.Length{xs}:
      S.bit(inside)
    case S.SignedLt{} G.Name{i} G.Integer{0n}:
      S.bit(Cmp.is_lt(lo))
    case S.SignedGe{} G.Name{i} G.Integer{0n}:
      S.bit(Cmp.is_ge(lo))
    case S.SignedLt{} G.Name{i} G.Length{xs}:
      S.bit(Cmp.is_lt(hi))
    case S.SignedGe{} G.Name{i} G.Length{xs}:
      S.bit(Cmp.is_ge(hi))
    case _ _ _:
      S.binary(op,S.Exact{},a,b)

def visit(+e: G.Expr, +env: G.Env, +inside: Bool, +lo: Cmp, +hi: Cmp) -> S.Value:
  match e:
    case G.Block{x}:
      visit(x,env,inside,lo,hi)
    case G.Return{x}:
      visit(x,env,inside,lo,hi)
    case G.Call{n,x}:
      visit(x,env,inside,lo,hi)
    case G.Let{i,x,body}:
      +v = visit(x,env,inside,lo,hi)
      S.seq(v,visit(body,G.Bind{i,v,env},inside,lo,hi))
    case G.Not{x}:
      S.invert(visit(x,env,inside,lo,hi))
    case G.Widen32{x}:
      S.widen32(visit(x,env,inside,lo,hi))
    case G.Widen8{x}:
      S.widen8(visit(x,env,inside,lo,hi))
    case G.Widen16{x}:
      S.widen16(visit(x,env,inside,lo,hi))
    case G.WrapI16{x}:
      S.wrap_i16(visit(x,env,inside,lo,hi))
    case G.If{c,y,n}:
      S.choose(visit(c,env,inside,lo,hi),visit(y,env,inside,lo,hi),visit(n,env,inside,lo,hi))
    case G.Binary{op,+x,+y}:
      compare(op,x,y,inside,lo,hi,visit(x,env,inside,lo,hi),visit(y,env,inside,lo,hi))
    case G.Index{t,i}:
      borrow(inside,G.eval(t,env,S.Exact{}),G.eval(i,env,S.Exact{}))
    case G.Column{t,a}:
      access(inside,G.eval(t,env,S.Exact{}),G.eval(a,env,S.Exact{}))
    case _:
      G.eval(e,env,S.Exact{})

def guess(mode: Mode, e: G.Expr, env: G.Env) -> S.Value:
  match mode:
    case Plain{}:
      G.eval(e,env,S.Exact{})
    case Row{inside,lo,hi}:
      visit(e,env,inside,lo,hi)
