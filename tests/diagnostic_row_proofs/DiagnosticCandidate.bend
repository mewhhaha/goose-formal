import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./DiagnosticCopy.bend as C
import ./DiagnosticCell.bend as M
import ./DiagnosticLoad.bend as L

# For the three conditional candidates j denotes the *predecessor*
# column. The inner-loop column is j+1 or j+2 respectively.
def distance(r: L.Row) -> Nat:
  match r:
    case L.Prev2{}: 2n
    case L.Prev{}: 1n
    case L.Curr{}: 1n

def column(r: L.Row,j: Nat) -> Nat:
  Nat.add(distance(r),j)

def slot(+r: L.Row,j: Nat) -> Nat:
  S.difference(64n,column(r,j),distance(r))

def predecessor(+r: L.Row,+j: Nat) -> {slot(r,j) == j : Nat}:
  match r j:
    case L.Prev2{} 0n: {==}
    case L.Prev2{} 1n+n: {==}
    case L.Prev{} 0n: {==}
    case L.Prev{} 1n+n: {==}
    case L.Curr{} 0n: {==}
    case L.Curr{} 1n+n: {==}

def code(r: L.Row) -> W.Code:
  match r:
    case L.Prev2{}: Q.swapped()
    case L.Prev{}: Q.diagonal()
    case L.Curr{}: Q.left()

def body(r: L.Row) -> W.Code: Q.block(code(r),0n)
def tail(r: L.Row) -> W.Code: Q.select(body(r),20n,28n)
def final(r: L.Row) -> W.Code: Q.select(body(r),45n,3n)

def price(r: L.Row,cost: Nat) -> Nat:
  match r:
    case L.Prev2{}: 1n
    case L.Prev{}: cost
    case L.Curr{}: 1n

def candidate(+r: L.Row,j: Nat,g: D.Grid,cost: Nat) -> Nat:
  S.sum(64n,L.value(r,j,g),price(r,cost))

def initial(r: L.Row,j: Nat,best: Nat,cost: Nat,ls: W.Locals) -> W.Locals:
  match r:
    case L.Prev2{}: M.compare(2n+j,best,ls)
    case L.Prev{}: W.SetAt{14n,W.Long{cost},M.compare(1n+j,best,ls)}
    case L.Curr{}: M.compare(1n+j,best,ls)

def pins(r: L.Row,j: Nat,ls: W.Locals) -> W.Locals:
  match r:
    case L.Prev2{}: W.SetAt{14n,W.Long{j},W.SetAt{30n,W.Frame{0n},ls}}
    case L.Prev{}: W.SetAt{16n,W.Long{j},W.SetAt{31n,W.Frame{520n},ls}}
    case L.Curr{}: W.SetAt{16n,W.Long{j},W.SetAt{31n,W.Frame{1040n},ls}}

def fetch(+r: L.Row,+sub: Nat,g: D.Grid,ls: W.Locals,m: Nat,next: W.Code) -> W.Flow:
  L.checked(L.base(r),sub,pins(r,sub,ls),C.rows(g),m,next)

def found(+r: L.Row,+j: Nat,+g: D.Grid,ls: W.Locals,m: Nat,next: W.Code) -> W.Flow:
  L.run(next,U.loaded(L.value(r,j,g),pins(r,j,ls),C.rows(g)),m)

def load(+r: L.Row,+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+next: W.Code,
         fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {fetch(r,slot(r,j),g,ls,m,next) == found(r,j,g,ls,m,next) : W.Flow}:
  %Equal.sym(Nat,slot(r,j),j,predecessor(r,j)) :
    {fetch(r,_,g,ls,m,next) == found(r,j,g,ls,m,next) : W.Flow}
  L.loaded(r,j,g,pins(r,j,ls),m,next,fit)

def read_first(+r: L.Row,+j: Nat,+g: D.Grid,+best: Nat,+cost: Nat,+ls: W.Locals,+m: Nat,
               fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {F.path(D.run(body(r),initial(r,j,best,cost,ls),g,m)) ==
   found(r,j,g,initial(r,j,best,cost,ls),m,tail(r)) : W.Flow}:
  match r g:
    case L.Prev2{} D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      load(L.Prev2{},j,here,initial(L.Prev2{},j,best,cost,ls),m,tail(L.Prev2{}),fit)
    case L.Prev{} D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      load(L.Prev{},j,here,initial(L.Prev{},j,best,cost,ls),m,tail(L.Prev{}),fit)
    case L.Curr{} D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      load(L.Curr{},j,here,initial(L.Curr{},j,best,cost,ls),m,tail(L.Curr{}),fit)

def keep(v: Nat,best: Nat) -> Bool: Cmp.is_ge(Z.compare(v,best))

def branch(v: Nat,best: Nat,ls: W.Locals,g: D.Grid,other: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,keep(v,best),W.Jump{0n,ls,D.state(g)},other)

def again(+r: L.Row,+j: Nat,+g: D.Grid,+best: Nat,+cost: Nat,+ls: W.Locals,+m: Nat) -> W.Flow:
  +once = pins(r,j,initial(r,j,best,cost,ls))
  branch(candidate(r,j,g,cost),best,once,g,fetch(r,slot(r,j),g,once,m,final(r)))

def reread(+r: L.Row,+j: Nat,+g: D.Grid,+best: Nat,+cost: Nat,+p: Nat,+text: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {found(r,j,g,initial(r,j,best,cost,D.input(p,text,ls)),m,tail(r)) ==
   again(r,j,g,best,cost,D.input(p,text,ls),m) : W.Flow}:
  match r g:
    case L.Prev2{} D.Rows{a,b,c,x,y,z}: {==}
    case L.Prev{} D.Rows{a,b,c,x,y,z}: {==}
    case L.Curr{} D.Rows{a,b,c,x,y,z}: {==}

def outcome(f: W.Flow) -> S.Value:
  M.word(15n,F.path(W.leave(f)))

def end(f: W.Flow,m: Nat) -> S.Value:
  M.word(15n,W.limited_in(W.End{},W.leave(f),m,10n,3120n))

def leave(+f: W.Flow,+g: W.Flow,+m: Nat,ok: {F.path(f) == g : W.Flow}) ->
  {end(f,m) == outcome(g) : S.Value}:
  +exit = W.leave(f)
  %Equal.sym(W.Flow,W.limited_in(W.End{},exit,m,10n,3120n),exit,F.end_in(exit,m,3120n)) :
    {M.word(15n,_) == outcome(g) : S.Value}
  %Equal.sym(S.Value,M.word(15n,exit),outcome(f),L.observe(exit)) : {_ == outcome(g) : S.Value}
  %Equal.sym(W.Flow,F.path(exit),F.path(W.leave(g)),F.leave(f,g,ok)) :
    {M.word(15n,_) == outcome(g) : S.Value}
  {==}

def wrapped(+r: L.Row,+ls: W.Locals,+g: D.Grid,+m: Nat) ->
  {M.value(15n,code(r),ls,g,m) == end(D.run(body(r),ls,g,m),m) : S.Value}:
  match r:
    case L.Prev2{}: {==}
    case L.Prev{}: {==}
    case L.Curr{}: {==}

def ends(bit: Bool,+r: L.Row,+j: Nat,+g: D.Grid,+ls: W.Locals,m: Nat) -> S.Value:
  +once = pins(r,j,ls)
  outcome(Bool.pick(W.Flow,bit,W.Jump{0n,once,D.state(g)},found(r,j,g,once,m,final(r))))

def selected(+bit: Bool,+r: L.Row,+j: Nat,+g: D.Grid,+best: Nat,+cost: Nat,
             +p: Nat,+text: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {ends(bit,r,j,g,initial(r,j,best,cost,D.input(p,text,ls)),m) ==
   S.choose(S.bit(bit),S.word(best),S.word(candidate(r,j,g,cost))) : S.Value}:
  match bit r g:
    case True{} L.Prev2{} D.Rows{a,b,c,x,y,z}: {==}
    case True{} L.Prev{} D.Rows{a,b,c,x,y,z}: {==}
    case True{} L.Curr{} D.Rows{a,b,c,x,y,z}: {==}
    case False{} L.Prev2{} D.Rows{a,b,c,x,y,z}: {==}
    case False{} L.Prev{} D.Rows{a,b,c,x,y,z}: {==}
    case False{} L.Curr{} D.Rows{a,b,c,x,y,z}: {==}

def result(+r: L.Row,+j: Nat,+g: D.Grid,+best: Nat,+cost: Nat,+p: Nat,+text: List<&2,Nat>,
           +ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {M.value(15n,code(r),initial(r,j,best,cost,D.input(p,text,ls)),g,m) ==
   M.least(best,candidate(r,j,g,cost)) : S.Value}:
  +inlet = D.input(p,text,ls)
  +start = initial(r,j,best,cost,inlet)
  +once = pins(r,j,start)
  +actual = D.run(body(r),start,g,m)
  +middle = found(r,j,g,start,m,tail(r))
  +next = again(r,j,g,best,cost,inlet,m)
  +v = candidate(r,j,g,cost)
  +answer = M.least(best,v)
  %Equal.sym(S.Value,M.value(15n,code(r),start,g,m),end(actual,m),wrapped(r,start,g,m)) :
    {_ == answer : S.Value}
  %Equal.sym(S.Value,end(actual,m),outcome(middle),leave(actual,middle,m,
    read_first(r,j,g,best,cost,inlet,m,fit))) : {_ == answer : S.Value}
  %Equal.sym(W.Flow,middle,next,reread(r,j,g,best,cost,p,text,ls,m)) : {outcome(_) == answer : S.Value}
  %Equal.sym(W.Flow,fetch(r,slot(r,j),g,once,m,final(r)),found(r,j,g,once,m,final(r)),
    load(r,j,g,once,m,final(r),fit)) : {outcome(branch(v,best,once,g,_)) == answer : S.Value}
  selected(keep(v,best),r,j,g,best,cost,p,text,ls,m)
