import Base
import ./Bits.bend as B
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Fragments.bend as T
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticCell.bend as M
import ./DiagnosticLower.bend as L
import ./DiagnosticSource.bend as A

# The source updates on <. The compiled arm exits on >=.
def choose(c: Cmp,+best: Nat,+candidate: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(c)),S.word(best),S.word(candidate)) ==
   S.choose(S.bit(Cmp.is_lt(c)),S.word(candidate),S.word(best)) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def same(c: Cmp) ->
  {S.choose(S.bit(Bool.not(Cmp.is_eq(c))),S.word(1n),S.word(0n)) ==
   S.choose(S.bit(Cmp.is_eq(c)),S.word(0n),S.word(1n)) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cost(+a: Nat,+b: Nat,+ls: W.Locals,+g: D.Grid,+m: Nat) ->
  {M.value(14n,Q.cost(),M.price(a,b,ls),g,m) ==
   G.eval(T.cost(),G.Bind{12n,S.word(a),G.Bind{15n,S.word(b),G.EmptyEnv{}}},S.Modulo{m}) : S.Value}:
  +env : G.Env = G.Bind{12n,S.word(a),G.Bind{15n,S.word(b),G.EmptyEnv{}}}
  %Equal.sym(S.Value,M.value(14n,Q.cost(),M.price(a,b,ls),g,m),
    S.choose(S.bit(Nat.is_ne(a,b)),S.word(1n),S.word(0n)),M.cost(a,b,ls,g,m)) :
    {_ == G.eval(T.cost(),env,S.Modulo{m}) : S.Value}
  same(Nat.cmp(a,b))

def minimum(+best: Nat,+low: Nat,+ls: W.Locals,+g: D.Grid,+m: Nat) ->
  {M.value(10n,Q.minimum(),W.SetAt{15n,W.Long{best},W.SetAt{10n,W.Long{low},ls}},g,m) ==
   G.eval(T.minimum(),G.Bind{17n,S.word(best),G.Bind{11n,S.word(low),G.EmptyEnv{}}},S.Modulo{m}) : S.Value}:
  +env : G.Env = G.Bind{17n,S.word(best),G.Bind{11n,S.word(low),G.EmptyEnv{}}}
  +locals : W.Locals = W.SetAt{15n,W.Long{best},W.SetAt{10n,W.Long{low},ls}}
  %Equal.sym(S.Value,M.value(10n,Q.minimum(),locals,g,m),M.least(low,best),M.minimum(best,low,ls,g,m)) :
    {_ == G.eval(T.minimum(),env,S.Modulo{m}) : S.Value}
  choose(Z.compare(best,low),low,best)

def env(j: Nat,best: Nat,price: Nat,+g: D.Grid) -> G.Env:
  G.Bind{14n,S.word(j),G.Bind{17n,S.word(best),G.Bind{16n,S.word(price),A.arrays(D.prev2(g),D.prev(g),D.curr(g))}}}

# Use the largest legal column, with arbitrary incoming histories.
# The predecessor offsets are respectively 512, 504, 504, and 496.
def up(+g: D.Grid,+p: Nat,+text: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {M.up(64n,D.input(p,text,ls),g,m) == G.eval(T.up(),env(64n,0n,0n,g),S.Modulo{m}) : S.Value}:
  M.up_last(g,p,text,ls,m)

def left(+g: D.Grid,+best: Nat,+p: Nat,+text: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {M.left(64n,best,D.input(p,text,ls),g,m) == G.eval(T.left(),env(64n,best,0n,g),S.Modulo{m}) : S.Value}:
  +v = S.sum(64n,W.word_value(504n,D.curr(g)),1n)
  %Equal.sym(S.Value,M.left(64n,best,D.input(p,text,ls),g,m),M.least(best,v),M.left_last(g,best,p,text,ls,m)) :
    {_ == G.eval(T.left(),env(64n,best,0n,g),S.Modulo{m}) : S.Value}
  choose(Z.compare(v,best),best,v)

def diagonal(+g: D.Grid,+best: Nat,+price: Nat,+p: Nat,+text: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {M.diagonal(64n,best,price,D.input(p,text,ls),g,m) ==
   G.eval(T.diagonal(),env(64n,best,price,g),S.Modulo{m}) : S.Value}:
  +v = S.sum(64n,W.word_value(504n,D.prev(g)),price)
  %Equal.sym(S.Value,M.diagonal(64n,best,price,D.input(p,text,ls),g,m),M.least(best,v),
    M.diagonal_last(g,best,price,p,text,ls,m)) :
    {_ == G.eval(T.diagonal(),env(64n,best,price,g),S.Modulo{m}) : S.Value}
  choose(Z.compare(v,best),best,v)

def swap(+g: D.Grid,+best: Nat,+p: Nat,+text: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {M.swap(64n,best,D.input(p,text,ls),g,m) == G.eval(T.swap(),env(64n,best,0n,g),S.Modulo{m}) : S.Value}:
  +v = S.sum(64n,W.word_value(496n,D.prev2(g)),1n)
  %Equal.sym(S.Value,M.swap(64n,best,D.input(p,text,ls),g,m),M.least(best,v),M.swap_last(g,best,p,text,ls,m)) :
    {_ == G.eval(T.swap(),env(64n,best,0n,g),S.Modulo{m}) : S.Value}
  choose(Z.compare(v,best),best,v)

# The source returns immediately on >. The compiled skip is <=.
# A caller supplies the value of its continuation, including a fault.
def selected(+later: S.Value,f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: later
    case W.Jump{3n,ls,st}: W.result(W.Push{W.get(ls,3n),W.EmptyStack{}})
    case W.Fork{bit,yes,no}: S.choose(S.bit(bit),selected(later,yes),selected(later,no))
    case _: S.Fault{}

def exit(c: Cmp,+later: S.Value,+answer: S.Value) ->
  {S.choose(S.bit(Cmp.is_le(c)),later,answer) == S.choose(S.bit(Cmp.is_gt(c)),answer,later) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cutoff(+low: Nat,+limit: Nat,+later: S.Value,+g: D.Grid,+p: Nat,+text: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {selected(later,D.run(Q.cutoff(),M.cutoff_locals(low,limit,D.input(p,text,ls)),g,m)) ==
   G.eval(T.cutoff(G.Name{19n}),G.Bind{11n,S.word(low),G.Bind{2n,S.word(limit),G.Bind{19n,later,G.EmptyEnv{}}}},
     S.Modulo{m}) : S.Value}:
  +locals = M.cutoff_locals(low,limit,D.input(p,text,ls))
  +next = D.run(Q.cutoff(),locals,g,m)
  +env : G.Env = G.Bind{11n,S.word(low),G.Bind{2n,S.word(limit),G.Bind{19n,later,G.EmptyEnv{}}}}
  +answer = S.sum(64n,limit,1n)
  +actual : W.Flow = W.Fork{Cmp.is_le(Z.compare(low,limit)),
    W.Run{locals,W.EmptyStack{},D.state(g)},W.Jump{3n,W.SetAt{3n,W.Long{answer},locals},D.state(g)}}
  %Equal.sym(W.Flow,next,actual,M.cutoff(low,limit,g,p,text,ls,m)) :
    {selected(later,_) == G.eval(T.cutoff(G.Name{19n}),env,S.Modulo{m}) : S.Value}
  exit(Z.compare(low,limit),later,S.word(answer))

# At i=j=2, all four positions exist and the transposition reads the
# first byte. Distinct formal inputs detect switched current/prior slots.
def letters(b0: Nat,b1: Nat,a0: Nat,a1: Nat) -> G.Env:
  G.Bind{0n,S.view([a0,a1]),G.Bind{1n,S.view([b0,b1]),G.Bind{10n,S.word(2n),G.Bind{14n,S.word(2n),G.EmptyEnv{}}}}}

def ca(+a0: Nat,+a1: Nat,b0: Nat,b1: Nat,+m: Nat,ls: W.Locals,rows: W.WordSpans) ->
  {L.inline_code(Q.first_byte(),28n,17n,a1,m,ls,rows) ==
   G.eval(T.ca(),letters(b0,b1,a0,a1),S.Modulo{m}) : S.Value}:
  L.first(a1,m,ls,rows)

def prior(+a0: Nat,+a1: Nat,b0: Nat,b1: Nat,+m: Nat,ls: W.Locals,rows: W.WordSpans) ->
  {L.inline_code(Q.prior_byte(),30n,18n,a0,m,ls,rows) ==
   G.eval(T.prior(),letters(b0,b1,a0,a1),S.Modulo{m}) : S.Value}:
  L.prior(a0,m,ls,rows)

def cb(a0: Nat,a1: Nat,+b0: Nat,+b1: Nat,+m: Nat,ls: W.Locals,rows: W.WordSpans) ->
  {L.inline_code(Q.next_byte(),30n,19n,b1,m,ls,rows) ==
   G.eval(T.cb(),letters(b0,b1,a0,a1),S.Modulo{m}) : S.Value}:
  L.next(b1,m,ls,rows)

def older(a0: Nat,a1: Nat,+b0: Nat,+b1: Nat,+m: Nat,ls: W.Locals,rows: W.WordSpans) ->
  {L.inline_code(Q.older_byte(),31n,20n,b0,m,ls,rows) ==
   G.eval(T.older(),letters(b0,b1,a0,a1),S.Modulo{m}) : S.Value}:
  L.older(b0,m,ls,rows)

# Short circuiting avoids even a faulting older-byte read.
def first_row(m: Nat) ->
  {G.eval(T.guard(),G.Bind{10n,S.word(1n),G.EmptyEnv{}},S.Modulo{m}) == S.bit(False{}) : S.Value}: {==}

def first_column(m: Nat) ->
  {G.eval(T.guard(),G.Bind{10n,S.word(2n),G.Bind{14n,S.word(1n),G.EmptyEnv{}}},S.Modulo{m}) ==
   S.bit(False{}) : S.Value}: {==}

def folded(+x: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_lt(x,65n),x,Bool.pick(Nat,Nat.is_gt(x,90n),x,B.low(8n,S.sum(32n,x,32n))))

def choice(first: Bool,second: Bool,+x: Nat,+y: Nat) ->
  {S.choose(S.bit(first),S.word(x),S.choose(S.bit(second),S.word(x),S.word(y))) ==
   S.word(Bool.pick(Nat,first,x,Bool.pick(Nat,second,x,y))) : S.Value}:
  match first second:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def byte(+x: Nat,+m: Nat) -> {L.folded(x,m) == S.word(folded(x)) : S.Value}:
  %L.older(x,m,W.BaseLocals{},W.NoSpans{}) : {_ == S.word(folded(x)) : S.Value}
  choice(Nat.is_lt(x,65n),Nat.is_gt(x,90n),x,B.low(8n,S.sum(32n,x,32n)))

def eligible(f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: S.bit(True{})
    case W.Jump{0n,ls,st}: S.bit(False{})
    case W.Fork{bit,yes,no}: S.choose(S.bit(bit),eligible(yes),eligible(no))
    case _: S.Fault{}

def both(x: Bool,y: Bool,+ls: W.Locals,+st: W.State) ->
  {eligible(M.gates(Bool.not(x),Bool.not(y),ls,st)) ==
   S.choose(S.bit(x),S.bit(y),S.bit(False{})) : S.Value}:
  match x y:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def pair(current: Nat,prior: Nat,here: Nat,other: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.word(current),other),S.bit(Nat.is_eq(prior,here)))

def crossing(+current: Nat,+prior: Nat,+here: Nat,+x: Nat,+ls: W.Locals,+g: D.Grid,+m: Nat) ->
  {eligible(W.limited_in(Q.select(Q.transpose(),27n,7n),
    W.Run{M.neighbors(prior,here,folded(x),ls),W.Push{W.Small{current},W.EmptyStack{}},D.state(g)},m,10n,3120n)) ==
   G.eval(T.guard(),G.Bind{12n,S.word(current),G.Bind{13n,S.word(prior),
     G.Bind{15n,S.word(here),letters(x,0n,0n,0n)}}},S.Modulo{m}) : S.Value}:
  +older = folded(x)
  +locals = M.neighbors(prior,here,older,ls)
  +flow = W.limited_in(Q.select(Q.transpose(),27n,7n),
    W.Run{locals,W.Push{W.Small{current},W.EmptyStack{}},D.state(g)},m,10n,3120n)
  +out = M.gates(Nat.is_ne(current,older),Nat.is_ne(prior,here),locals,D.state(g))
  %Equal.sym(W.Flow,flow,out,M.crosses(current,prior,here,older,ls,g,m)) :
    {eligible(_) == pair(current,prior,here,L.folded(x,m)) : S.Value}
  %Equal.sym(S.Value,L.folded(x,m),S.word(older),byte(x,m)) :
    {eligible(out) == pair(current,prior,here,_) : S.Value}
  both(Nat.is_eq(current,older),Nat.is_eq(prior,here),locals,D.state(g))
