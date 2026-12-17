import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Cursor32.bend as D
import ./LinkedGuard.bend as J
import ./WalkAgreement.bend as A
import ./Diverges.bend as V

def program(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.blank())

def read(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.Good{S.Row{S.row_at(xs,i)}})

def scope(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> G.Env:
  G.Bind{2n,read(xs,i),C.inputs(xs,i)}

def rest(+xs: List<&2,List<&2,Nat>>, +i: Nat, step: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),
    S.seq(read(xs,i),S.choose(Model.callee0(program(xs),S.word(i)),S.bit(True{}),
      S.seq(S.member(read(xs,i),8n),step))))

def start(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  rest(xs,i,L.cursor(1n+S.rows(xs),scope(xs,i),S.member(read(xs,i),8n)))

def enter(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,i),p) ==
   rest(xs,i,G.execute(A.loop(1n+S.rows(xs)),G.Bind{7n,S.member(read(xs,i),8n),scope(xs,i)},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,i),p) == start(xs,i) : S.Value}:
  %A.translate(1n+S.rows(xs),scope(xs,i),S.member(read(xs,i),8n),p) :
    {G.eval(C.tree(),C.inputs(xs,i),p) == rest(xs,i,_) : S.Value}
  enter(xs,i,p)

# Keep the kind read strict even when an earlier comparison
# determines the rest of the conjunction.
def comparisons(kinds: List<&2,Nat>, +v: S.Value) -> S.Value:
  match kinds:
    case Nil{}: S.bit(True{})
    case k <> tail:
      S.binary(S.And{},S.Exact{},comparisons(tail,v),S.binary(S.Ne{},S.Exact{},S.widen32(v),S.word(k)))

def tags(+v: S.Value) -> S.Value:
  S.seq(v,comparisons(V.skipped(),v))

def raw_value(neg: S.Value, +v: S.Value) -> S.Value:
  S.choose(neg,S.bit(False{}),S.seq(v,
    S.choose(S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.member(v,1n),S.power(36n)),S.word(0n)),
      S.bit(False{}),tags(S.member(v,2n)))))

def raw(neg: Bool, v: S.Value) -> S.Value:
  raw_value(S.bit(neg),v)

def rule(+negative: Bool, +inside: Bool, +row: List<&2,Nat>) ->
  {raw(negative,S.within(inside,S.Good{S.Row{row}})) ==
   S.choose(S.bit(negative),S.bit(False{}),S.within(inside,S.bit(V.selected(row)))) : S.Value}:
  match negative inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: V.row_case(row)

def query(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.callee0(program(xs),S.word(i)) ==
   S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),
     S.within(Nat.is_lt(i,S.rows(xs)),S.bit(V.selected(S.row_at(xs,i))))) : S.Value}:
  rule(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i))

def state(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat) -> S.Value:
  L.cursor(n,scope(xs,i),S.word(j))

def branch(+sign: Cmp, +inside: Bool, +hit: Bool, +next: Nat,
           f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(
     S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),S.within(inside,S.bit(hit))),
     S.bit(True{}),S.bind(S.within(inside,S.word(next)),f)),S.bit(False{})) ==
   N.step(Cmp.is_lt(sign),inside,hit,S.bit(True{}),S.bit(False{}),f(S.word(next))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: {==}
    case GT{} True{}: {==}

def link(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {state(n,xs,i,j) == L.scan(n,xs,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +index = D.wide(j)
      +inside = Nat.is_lt(index,S.rows(xs))
      +row = S.row_at(xs,index)
      +hit = V.selected(row)
      +next = S.cell(row,6n)
      +neg = Cmp.is_lt(Z.compare(index,0n))
      +again = S.bind(S.within(inside,S.word(next)),+v => L.cursor(k,scope(xs,i),v))
      %link(k,xs,i,next) :
        {state(1n+k,xs,i,j) == N.step(neg,inside,hit,S.bit(True{}),S.bit(False{}),_) : S.Value}
      %Equal.sym(S.Value,Model.callee0(program(xs),S.word(index)),
        S.choose(S.bit(neg),S.bit(False{}),S.within(inside,S.bit(hit))),query(xs,index)) :
        {S.choose(S.bit(Cmp.is_ge(Z.compare32(j,0n))),S.choose(_,S.bit(True{}),again),S.bit(False{})) ==
         N.step(neg,inside,hit,S.bit(True{}),S.bit(False{}),state(k,xs,i,next)) : S.Value}
      %Equal.sym(Cmp,Z.compare32(j,0n),Z.compare(index,0n),J.zero(j)) :
        {S.choose(S.bit(Cmp.is_ge(_)),S.choose(
           S.choose(S.bit(neg),S.bit(False{}),S.within(inside,S.bit(hit))),S.bit(True{}),again),S.bit(False{})) ==
         N.step(neg,inside,hit,S.bit(True{}),S.bit(False{}),state(k,xs,i,next)) : S.Value}
      branch(Z.compare(index,0n),inside,hit,next,+v => L.cursor(k,scope(xs,i),v))

def first(+negative: Bool, +inside: Bool, +row: List<&2,Nat>, +hit: Bool,
          f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(negative),S.bit(False{}),
    S.seq(S.within(inside,S.Good{S.Row{row}}),
      S.choose(S.choose(S.bit(negative),S.bit(False{}),S.within(inside,S.bit(hit))),S.bit(True{}),
        S.bind(S.member(S.within(inside,S.Good{S.Row{row}}),8n),f)))) ==
   L.decide(negative,inside,hit,f(S.word(S.cell(row,8n)))) : S.Value}:
  match negative inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: {==}

def agreement(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {start(xs,i) == L.result(xs,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +row = S.row_at(xs,i)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +hit = V.selected(row)
  +inside = Nat.is_lt(i,S.rows(xs))
  %link(n,xs,i,S.cell(row,8n)) :
    {start(xs,i) == L.decide(neg,inside,hit,_) : S.Value}
  %Equal.sym(S.Value,Model.callee0(program(xs),S.word(i)),
      S.choose(S.bit(neg),S.bit(False{}),S.within(inside,S.bit(hit))),query(xs,i)) :
    {S.choose(S.bit(neg),S.bit(False{}),
      S.seq(read(xs,i),S.choose(_,S.bit(True{}),S.seq(S.member(read(xs,i),8n),
        L.cursor(n,scope(xs,i),S.member(read(xs,i),8n)))))) ==
      L.decide(neg,inside,hit,state(n,xs,i,S.cell(row,8n))) : S.Value}
  first(neg,inside,row,hit,+v => L.cursor(n,scope(xs,i),v))
