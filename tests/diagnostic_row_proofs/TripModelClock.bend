import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./DiagnosticGrid.bend as D
import ./DiagnosticSource.bend as A
import ./TripGrid.bend as L
import ./TripLoop.bend as T
import ./TripSweep.bend as P
import ./Modular.bend as M
import ./TripClock.bend as K
import ./TripNumbers.bend as N
import ./TripAccess.bend as E
import ./Signed.bend as Z
import ./ListLinks.bend as X

# The unused model locals remain arbitrary, including the result pair
# of the inner loop. They are threaded through on every iteration.
def model(+m:Nat,s: T.Stage,fuel: Nat,+env: List<&2,S.Value>,a: S.Value,b: S.Value,c: S.Value,
          i: S.Value,end: Nat) -> S.Value:
  match s:
    case T.Seed{}:
      M.loop0_3(m,fuel,E.at(0n,env),E.at(1n,env),E.at(2n,env),E.at(3n,env),E.at(4n,env),E.at(5n,env),a,b,c,i,S.word(end))
    case T.Rotate{}:
      M.loop0_2(m,fuel,E.at(0n,env),E.at(1n,env),E.at(2n,env),E.at(3n,env),E.at(4n,env),E.at(5n,env),a,b,c,
                E.at(6n,env),E.at(7n,env),E.at(8n,env),E.at(9n,env),E.at(10n,env),E.at(11n,env),i,S.word(end))

def run(+m:Nat,s: T.Stage,fuel: Nat,env: List<&2,S.Value>,+g: D.Grid,i: Nat,n: Nat) -> S.Value:
  model(m,s,fuel,env,A.table(D.prev2(g)),A.table(D.prev(g)),A.table(D.curr(g)),S.word(i),n)

# The rotation returns the updated pair. The seed code passes all
# three updated rows straight to the outer loop, even if it then faults.
def resume(+m:Nat,s: T.Stage,+env: List<&2,S.Value>,a: S.Value,b: S.Value,c: S.Value) -> S.Value:
  match s:
    case T.Seed{}:
      M.loop0_0(m,S.visits(E.at(0n,env)),E.at(0n,env),E.at(1n,env),E.at(2n,env),E.at(3n,env),E.at(4n,env),E.at(5n,env),a,b,c,
                S.word(1n),S.calculate(S.Plus{},False{},S.Modulo{m},E.at(3n,env),S.word(1n)))
    case T.Rotate{}:
      S.apply(~S.pair,a,b)

def result(+m:Nat,s: T.Stage,env: List<&2,S.Value>,+g: D.Grid) -> S.Value:
  resume(m,s,env,A.table(D.prev2(g)),A.table(D.prev(g)),A.table(D.curr(g)))

def read(+m:Nat,s: T.Stage,env: List<&2,S.Value>,f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.EmptyStack{},+st}:
      resume(m,s,env,A.view(0n,Some{st}),A.view(520n,Some{st}),A.view(1040n,Some{st}))
    case _: S.Fault{}

def project(+m:Nat,+s: T.Stage,+env: List<&2,S.Value>,+g: D.Grid,ls: W.Locals) ->
  {result(m,s,env,g) == read(m,s,env,F.path(W.leave(P.finish(ls,g)))) : S.Value}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def step(+m:Nat,s: T.Stage,+fuel: Nat,+env: List<&2,S.Value>,+a: S.Value,+b: S.Value,+c: S.Value,
         +i: S.Value,+end: Nat) -> S.Value:
  match s:
    case T.Seed{}:
      S.bind(b,+y => S.bind(a,+x => model(m,T.Seed{},fuel,env,x,y,c,i,end)))
    case T.Rotate{}:
      S.bind(a,+x => S.bind(b,+y => model(m,T.Rotate{},fuel,env,x,y,c,i,end)))

def put(s: T.Stage,+i: Nat,dst: W.WordWrites,src: W.WordWrites) -> S.Value:
  match s:
    case T.Seed{}: A.put(i,dst,S.word(i))
    case T.Rotate{}: A.put(i,dst,A.get(i,src))

def next(+m:Nat,+s: T.Stage,fuel: Nat,env: List<&2,S.Value>,+g: D.Grid,+i: Nat,end: Nat) -> S.Value:
  step(m,s,fuel,env,put(s,i,D.prev2(g),D.prev(g)),put(s,i,D.prev(g),D.curr(g)),A.table(D.curr(g)),
       S.calculate(S.Plus{},False{},S.Modulo{m},S.word(i),S.word(1n)),end)

def test(+m:Nat,i: Nat,n: Nat) -> S.Value:
  S.binary(S.SignedLt{},S.Modulo{m},S.word(i),S.word(n))

def equation(+m:Nat,+s: T.Stage,+fuel: Nat,+env: List<&2,S.Value>,+g: D.Grid,+i: Nat,+n: Nat) ->
  {run(m,s,1n+fuel,env,g,i,n) == S.choose(test(m,i,n),next(m,s,fuel,env,g,i,n),result(m,s,env,g)) : S.Value}:
  match s:
    case T.Seed{}: {==}
    case T.Rotate{}: {==}

def first(+s: T.Stage,+g: D.Grid,+i: Nat,fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {put(s,i,D.prev2(g),D.prev(g)) == A.table(D.prev2(T.updated(s,i,g))) : S.Value}:
  match s g:
    case T.Seed{} D.Rows{a,b,c,x,y,z}: A.write(i,a,i,fit)
    case T.Rotate{} D.Rows{a,b,c,x,y,z}: A.copy(i,a,b,fit)

def second(+s: T.Stage,+g: D.Grid,+i: Nat,fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {put(s,i,D.prev(g),D.curr(g)) == A.table(D.prev(T.updated(s,i,g))) : S.Value}:
  match s g:
    case T.Seed{} D.Rows{a,b,c,x,y,z}: A.write(i,b,i,fit)
    case T.Rotate{} D.Rows{a,b,c,x,y,z}: A.copy(i,b,c,fit)

def saved(+m:Nat,+s: T.Stage,+fuel: Nat,+env: List<&2,S.Value>,+g: D.Grid,+i: Nat,+n: Nat) ->
  {step(m,s,fuel,env,A.table(D.prev2(T.updated(s,i,g))),A.table(D.prev(T.updated(s,i,g))),A.table(D.curr(g)),
        S.word(1n+i),n) == run(m,s,fuel,env,T.updated(s,i,g),1n+i,n) : S.Value}:
  match s g:
    case T.Seed{} D.Rows{a,b,c,x,y,z}: {==}
    case T.Rotate{} D.Rows{a,b,c,x,y,z}: {==}

def advance(+m:Nat,+s: T.Stage,+fuel: Nat,+env: List<&2,S.Value>,+g: D.Grid,+i: Nat,+n: Nat,
            +fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {next(m,s,fuel,env,g,i,n) == run(m,s,fuel,env,T.updated(s,i,g),1n+i,n) : S.Value}:
  +rows = T.updated(s,i,g)
  +a = A.table(D.prev2(rows))
  +b = A.table(D.prev(rows))
  +c = A.table(D.curr(g))
  +x = put(s,i,D.prev2(g),D.prev(g))
  +y = put(s,i,D.prev(g),D.curr(g))
  +after = run(m,s,fuel,env,rows,1n+i,n)
  +inc = S.calculate(S.Plus{},False{},S.Modulo{m},S.word(i),S.word(1n))
  %Equal.sym(S.Value,x,a,first(s,g,i,fit)) : {step(m,s,fuel,env,_,y,c,inc,n) == after : S.Value}
  %Equal.sym(S.Value,y,b,second(s,g,i,fit)) : {step(m,s,fuel,env,a,_,c,inc,n) == after : S.Value}
  %Equal.sym(Nat,S.sum(64n,i,1n),1n+i,N.increment(i,fit)) : {step(m,s,fuel,env,a,b,c,S.word(_),n) == after : S.Value}
  saved(m,s,fuel,env,g,i,n)

def outside(+i:Nat,+dst:W.WordWrites,bad:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {A.put(i,dst,S.word(i)) == S.Fault{} : S.Value}:
  +rows = A.row(65n,0n,dst)
  %bad : {S.set_row(rows,i,0n,i) == S.within(_,S.table(X.replace(rows,i,0n,i))) : S.Value}
  X.edit(rows,i,0n,i)

def denied(+s:T.Stage,+i:Nat,+dst:W.WordWrites,+src:W.WordWrites,bad:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {put(s,i,dst,src) == S.Fault{} : S.Value}:
  match s:
    case T.Seed{}: outside(i,dst,bad)
    case T.Rotate{}:
      %Equal.sym(S.Value,A.get(i,src),S.Fault{},E.absent(i,src,bad)) :
        {A.put(i,dst,_) == S.Fault{} : S.Value}
      {==}

def failed(m:Nat,s:T.Stage,k:Nat,env:List<&2,S.Value>,c:S.Value,inc:S.Value,n:Nat) ->
  {step(m,s,k,env,S.Fault{},S.Fault{},c,inc,n) == S.Fault{} : S.Value}:
  match s:
    case T.Seed{}: {==}
    case T.Rotate{}: {==}

def trapped(+m:Nat,+s:T.Stage,+fuel:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+n:Nat,
            +bad:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {next(m,s,fuel,env,g,i,n) == S.Fault{} : S.Value}:
  +a = D.prev2(g)
  +b = D.prev(g)
  +c = D.curr(g)
  +inc = S.calculate(S.Plus{},False{},S.Modulo{m},S.word(i),S.word(1n))
  %Equal.sym(S.Value,put(s,i,a,b),S.Fault{},denied(s,i,a,b,bad)) :
    {step(m,s,fuel,env,_,put(s,i,b,c),A.table(c),inc,n) == S.Fault{} : S.Value}
  %Equal.sym(S.Value,put(s,i,b,c),S.Fault{},denied(s,i,b,c,bad)) :
    {step(m,s,fuel,env,S.Fault{},_,A.table(c),inc,n) == S.Fault{} : S.Value}
  failed(m,s,fuel,env,A.table(c),inc,n)

def value(+m:Nat,+s:T.Stage,+env:List<&2,S.Value>,f:W.Flow) -> S.Value:
  read(m,s,env,F.path(W.leave(f)))

def updated(+m:Nat,+s:T.Stage,+k:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+n:Nat,+after:W.Flow,
            +fits:Bool,+at:{Nat.is_lt(i,65n) == fits : Bool},
            ih:{run(m,s,k,env,T.updated(s,i,g),1n+i,n) == value(m,s,env,after) : S.Value}) ->
  {next(m,s,k,env,g,i,n) == value(m,s,env,Bool.pick(W.Flow,fits,after,W.Trap{})) : S.Value}:
  match fits:
    case True{}:
      Equal.trans(S.Value,next(m,s,k,env,g,i,n),run(m,s,k,env,T.updated(s,i,g),1n+i,n),
                  value(m,s,env,after),advance(m,s,k,env,g,i,n,at),ih)
    case False{}: trapped(m,s,k,env,g,i,n,at)

def guarded(+m:Nat,+s:T.Stage,+env:List<&2,S.Value>,cmp:Cmp,+yes:S.Value,+no:S.Value,+stop:W.Flow,+go:W.Flow,
            more:{yes == value(m,s,env,go) : S.Value},end:{no == value(m,s,env,stop) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(cmp)),yes,no) ==
   value(m,s,env,Bool.pick(W.Flow,Cmp.is_ge(cmp),stop,go)) : S.Value}:
  match cmp:
    case LT{}: more
    case EQ{}: end
    case GT{}: end

def zero(m:Nat,s:T.Stage,env:List<&2,S.Value>,g:D.Grid,i:Nat,n:Nat) ->
  {run(m,s,0n,env,g,i,n) == S.Fault{} : S.Value}:
  match s:
    case T.Seed{}: {==}
    case T.Rotate{}: {==}

def repeat(k:Nat,+m:Nat,+s:T.Stage,+env:List<&2,S.Value>,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid) ->
  {run(m,s,k,env,g,i,n) == value(m,s,env,K.clock(k,s,i,n,p,xs,ls,g)) : S.Value}:
  match k:
    case 0n: zero(m,s,env,g,i,n)
    case 1n++t:
      +args = T.args(s,i,n,p,xs,ls)
      +writes = T.writes(s,i,g,args)
      +rows = T.updated(s,i,g)
      +fit = Nat.is_lt(i,65n)
      +after = K.clock(t,s,1n+i,n,p,xs,writes,rows)
      +yes = next(m,s,t,env,g,i,n)
      +no = result(m,s,env,g)
      %Equal.sym(S.Value,run(m,s,1n+t,env,g,i,n),S.choose(test(m,i,n),yes,no),equation(m,s,t,env,g,i,n)) :
        {_ == value(m,s,env,K.clock(1n+t,s,i,n,p,xs,ls,g)) : S.Value}
      guarded(m,s,env,Z.compare(i,n),yes,no,P.finish(args,g),Bool.pick(W.Flow,fit,after,W.Trap{}),
        updated(m,s,t,env,g,i,n,after,fit,{==},repeat(t,m,s,env,1n+i,n,p,xs,writes,rows)),project(m,s,env,g,args))

def complete(+s:T.Stage,+env:List<&2,S.Value>,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {run(m,s,66n,env,g,0n,n) ==
   read(m,s,env,F.path(L.run(P.lowered(s),D.bases(T.args(s,0n,n,p,xs,ls)),g,m))) : S.Value}:
  +machine = F.path(L.run(P.lowered(s),D.bases(T.args(s,0n,n,p,xs,ls)),g,m))
  +after = F.path(W.leave(K.clock(66n,s,0n,n,p,xs,ls,g)))
  %Equal.sym(W.Flow,machine,after,K.complete(s,n,p,xs,ls,g,m)) :
    {run(m,s,66n,env,g,0n,n) == read(m,s,env,_) : S.Value}
  repeat(66n,m,s,env,0n,n,p,xs,ls,g)
