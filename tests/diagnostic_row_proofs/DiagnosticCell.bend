import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D

def word(+local: Nat,f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Copying{W.Saved{},top,W.ScratchWords{rows}}}:
      Bool.pick(S.Value,Nat.is_eq(top,3120n),W.result(W.Push{W.get(ls,local),W.EmptyStack{}}),S.Fault{})
    case W.Fork{bit,left,right}: S.choose(S.bit(bit),word(local,left),word(local,right))
    case _: S.Fault{}

def value(k: Nat,code: W.Code,ls: W.Locals,g: D.Grid,m: Nat) -> S.Value:
  word(k,D.run(code,ls,g,m))

def price(a: Nat,b: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{30n,W.Small{b},W.SetAt{28n,W.Small{a},ls}}

def cost(+a: Nat,+b: Nat,ls: W.Locals,g: D.Grid,m: Nat) ->
  {value(14n,Q.cost(),price(a,b,ls),g,m) ==
   S.choose(S.bit(Nat.is_ne(a,b)),S.word(1n),S.word(0n)) : S.Value}:
  match g:
    case D.Rows{aa,bb,cc,x,y,z}: {==}

def least(+best: Nat,+candidate: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(candidate,best))),S.word(best),S.word(candidate))

def minimum(+best: Nat,+low: Nat,ls: W.Locals,g: D.Grid,m: Nat) ->
  {value(10n,Q.minimum(),W.SetAt{15n,W.Long{best},W.SetAt{10n,W.Long{low},ls}},g,m) ==
   least(low,best) : S.Value}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def column(j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{13n,W.Long{j},D.bases(ls)}

def compare(j: Nat,best: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{15n,W.Long{best},column(j,ls)}

def up(j: Nat,ls: W.Locals,g: D.Grid,m: Nat) -> S.Value:
  value(15n,Q.up(),column(j,ls),g,m)

def left(j: Nat,best: Nat,ls: W.Locals,g: D.Grid,m: Nat) -> S.Value:
  value(15n,Q.left(),compare(j,best,ls),g,m)

def diagonal(j: Nat,best: Nat,cost: Nat,ls: W.Locals,g: D.Grid,m: Nat) -> S.Value:
  value(15n,Q.diagonal(),W.SetAt{14n,W.Long{cost},compare(j,best,ls)},g,m)

def swap(j: Nat,best: Nat,ls: W.Locals,g: D.Grid,m: Nat) -> S.Value:
  value(15n,Q.swapped(),compare(j,best,ls),g,m)

# These are the four actual updates of best. The swap block is reached
# only after the two position guards and the two byte comparisons.
def up_last(+g: D.Grid,p: Nat,text: List<&2,Nat>,ls: W.Locals,m: Nat) ->
  {up(64n,D.input(p,text,ls),g,m) == S.word(S.sum(64n,W.word_value(512n,D.prev(g)),1n)) : S.Value}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def left_last(+g: D.Grid,+best: Nat,p: Nat,text: List<&2,Nat>,ls: W.Locals,m: Nat) ->
  {left(64n,best,D.input(p,text,ls),g,m) == least(best,S.sum(64n,W.word_value(504n,D.curr(g)),1n)) : S.Value}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def diagonal_last(+g: D.Grid,+best: Nat,+cost: Nat,p: Nat,text: List<&2,Nat>,ls: W.Locals,m: Nat) ->
  {diagonal(64n,best,cost,D.input(p,text,ls),g,m) == least(best,S.sum(64n,W.word_value(504n,D.prev(g)),cost)) : S.Value}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def swap_last(+g: D.Grid,+best: Nat,p: Nat,text: List<&2,Nat>,ls: W.Locals,m: Nat) ->
  {swap(64n,best,D.input(p,text,ls),g,m) == least(best,S.sum(64n,W.word_value(496n,D.prev2(g)),1n)) : S.Value}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def cutoff_locals(low: Nat,limit: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Long{low},W.SetAt{2n,W.Long{limit},ls}}

# The compiler consumes the nearest block label. Three more labels
# remain on the jump to the function exit. Neither arm rotates a row.
def cutoff(+low: Nat,+limit: Nat,+g: D.Grid,+p: Nat,+text: List<&2,Nat>,+ls: W.Locals,m: Nat) ->
  {D.run(Q.cutoff(),cutoff_locals(low,limit,D.input(p,text,ls)),g,m) ==
   W.Fork{Cmp.is_le(Z.compare(low,limit)),
     W.Run{cutoff_locals(low,limit,D.input(p,text,ls)),W.EmptyStack{},D.state(g)},
     W.Jump{3n,W.SetAt{3n,W.Long{S.sum(64n,limit,1n)},cutoff_locals(low,limit,D.input(p,text,ls))},D.state(g)}} : W.Flow}:
  {==}

# Skipping the transposition leaves best unchanged. The two comparisons
# run before any attempt to address j-2, so the first row and first
# column cannot trigger the extra predecessor read.
def positions(i: Nat,j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Long{i},W.SetAt{13n,W.Long{j},ls}}

def gates(+first: Bool,+second: Bool,+ls: W.Locals,+st: W.State) -> W.Flow:
  +skip : W.Flow = W.Jump{0n,ls,st}
  W.Fork{first,skip,W.Fork{second,skip,W.Run{ls,W.EmptyStack{},st}}}

def dimensions(+i: Nat,+j: Nat,+ls: W.Locals,+g: D.Grid,m: Nat) ->
  {D.run(Q.select(Q.transpose(),0n,8n),positions(i,j,ls),g,m) ==
   gates(Cmp.is_le(Z.compare(i,1n)),Cmp.is_le(Z.compare(j,1n)),positions(i,j,ls),D.state(g)) : W.Flow}: {==}

def neighbors(prior: Nat,here: Nat,older: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{20n,W.Small{older},W.SetAt{29n,W.Small{prior},W.SetAt{30n,W.Small{here},ls}}}

def crosses(+current: Nat,+prior: Nat,+here: Nat,+older: Nat,+ls: W.Locals,+g: D.Grid,m: Nat) ->
  {W.limited_in(Q.select(Q.transpose(),27n,7n),
    W.Run{neighbors(prior,here,older,ls),W.Push{W.Small{current},W.EmptyStack{}},D.state(g)},m,10n,3120n) ==
   gates(Nat.is_ne(current,older),Nat.is_ne(prior,here),neighbors(prior,here,older,ls),D.state(g)) : W.Flow}: {==}
