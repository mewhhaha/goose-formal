import Base
import ./DecimalSite.bend as D
import ./CodeJoin.bend as Join
import ./InlineDigits.bend as I
import ./Semantics.bend as S
import ./Wasm.bend as W

# The tail executes inside the same block as the loop. Each later
# continuation consumes one enclosing block label.
def after(+p: D.Site,+r: D.Rest,tail: W.Code,f: W.Flow,+m: Nat) -> S.Value:
  D.settle(p,r,D.proceed(p,tail,f,m,10n),m,10n)

def fork(+p: D.Site,+r: D.Rest,+tail: W.Code,+b: Bool,+x: W.Flow,+y: W.Flow,+m: Nat) ->
  {after(p,r,tail,W.Fork{b,x,y},m) ==
   S.choose(S.bit(b),after(p,r,tail,x,m),after(p,r,tail,y,m)) : S.Value}:
  +left = D.proceed(p,tail,x,m,10n)
  +right = D.proceed(p,tail,y,m,10n)
  %Equal.sym(W.Flow,D.proceed(p,tail,W.Fork{b,x,y},m,10n),W.Fork{b,left,right},
    D.ahead(p,tail,b,x,y,m,10n)) :
    {D.settle(p,r,_,m,10n) == S.choose(S.bit(b),D.settle(p,r,left,m,10n),D.settle(p,r,right,m,10n)) : S.Value}
  D.apart(p,r,b,left,right,m,10n)

def choose(+p: D.Site,+r: D.Rest,+tail: W.Code,b: Bool,+x: W.Flow,+y: W.Flow,+m: Nat) ->
  {S.choose(S.bit(b),after(p,r,tail,x,m),after(p,r,tail,y,m)) ==
   after(p,r,tail,Bool.pick(W.Flow,b,x,y),m) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The selected path agrees with the ordinary interpreter even when
# an unselected arm traps or takes more steps than the remaining budget.
def selected(+p: D.Site,+r: D.Rest,+tail: W.Code,+f: W.Flow,+m: Nat) ->
  {after(p,r,tail,f,m) == after(p,r,tail,I.path(f),m) : S.Value}:
  match f:
    case W.Fork{+b,+x,+y}:
      +left = I.path(x)
      +right = I.path(y)
      Equal.trans(S.Value,after(p,r,tail,W.Fork{b,x,y},m),
        S.choose(S.bit(b),after(p,r,tail,x,m),after(p,r,tail,y,m)),
        after(p,r,tail,Bool.pick(W.Flow,b,left,right),m),fork(p,r,tail,b,x,y,m),
        %Equal.sym(S.Value,after(p,r,tail,x,m),after(p,r,tail,left,m),selected(p,r,tail,x,m)) :
          {S.choose(S.bit(b),_,after(p,r,tail,y,m)) == after(p,r,tail,Bool.pick(W.Flow,b,left,right),m) : S.Value}
        %Equal.sym(S.Value,after(p,r,tail,y,m),after(p,r,tail,right,m),selected(p,r,tail,y,m)) :
          {S.choose(S.bit(b),after(p,r,tail,left,m),_) == after(p,r,tail,Bool.pick(W.Flow,b,left,right),m) : S.Value}
        choose(p,r,tail,b,left,right,m))
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

# Discharge both equalities on the instructions read at the call site.
# The binding includes the body (not just its first three opcodes) and
# the actual budget chosen by W.bounded.
def Site(+i: Nat,+j: Nat,+code: W.Code) -> Type:
  {code == I.body(i,j) : W.Code} &
  (@+ls:W.Locals -> @+st:W.State -> @first:W.Flow -> @+m:Nat ->
    {W.bounded(I.body(i,j),ls,st,first,m,10n) ==
     W.rounds(21n,I.body(i,j),W.Jump{0n,ls,st},m) : W.Flow})

def execute(+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+code: W.Code,+tail: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,
            site: Site(i,j,code)) ->
  {D.settle(p,r,W.limited_in(W.Loop{code,tail},W.Run{ls,W.EmptyStack{},st},m,10n,D.budget(p)),m,10n) ==
   after(p,r,tail,I.loop(19n,i,j,ls,st,m),m) : S.Value}:
  (same,budget) = site
  +ops = I.body(i,j)
  +start : W.Flow = W.Run{ls,W.EmptyStack{},st}
  +first = W.limited_in(ops,start,m,10n,D.budget(p))
  +rounds = W.rounds(21n,ops,W.Jump{0n,ls,st},m)
  %Equal.sym(W.Code,code,ops,same) :
    {D.settle(p,r,W.limited_in(W.Loop{_,tail},start,m,10n,D.budget(p)),m,10n) == after(p,r,tail,I.path(rounds),m) : S.Value}
  %Equal.sym(W.Flow,W.bounded(ops,ls,st,first,m,10n),rounds,budget(ls,st,first,m)) :
    {after(p,r,tail,_,m) == after(p,r,tail,I.path(rounds),m) : S.Value}
  selected(p,r,tail,rounds,m)

# Split straight-line code without entering a conditional, block or
# callee. The caller separately checks that the pieces are its quote.
def forward(+p: D.Site,+r: D.Rest,+prefix: Join.Prefix,+tail: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,
            step: {I.path(D.proceed(p,Join.emit(prefix,W.End{}),f,m,10n)) == g : W.Flow}) ->
  {after(p,r,Join.emit(prefix,tail),f,m) == after(p,r,tail,g,m) : S.Value}:
  +whole = D.proceed(p,Join.emit(prefix,tail),f,m,10n)
  +a = D.proceed(p,Join.emit(prefix,W.End{}),f,m,10n)
  %Equal.sym(W.Flow,whole,D.proceed(p,tail,a,m,10n),Join.compose_in(prefix,tail,f,m,10n,D.budget(p))) :
    {D.settle(p,r,_,m,10n) == after(p,r,tail,g,m) : S.Value}
  %step : {after(p,r,tail,a,m) == after(p,r,tail,_,m) : S.Value}
  selected(p,r,tail,a,m)

def finish(+p: D.Site,+r: D.Rest,+f: W.Flow,+g: W.Flow,+m: Nat,step: {I.path(f) == g : W.Flow}) ->
  {D.settle(p,r,f,m,10n) == D.settle(p,r,g,m,10n) : S.Value}:
  %D.ended(p,f,m,10n) : {D.settle(p,r,_,m,10n) == D.settle(p,r,g,m,10n) : S.Value}
  %D.ended(p,g,m,10n) : {after(p,r,W.End{},f,m) == D.settle(p,r,_,m,10n) : S.Value}
  %step : {after(p,r,W.End{},f,m) == after(p,r,W.End{},_,m) : S.Value}
  selected(p,r,W.End{},f,m)
