import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Target.bend as T
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticRows.bend as R
import ./DiagnosticGuards.bend as H
import ./DiagnosticGrid.bend as D
import ./TripFlow.bend as L
import ./TripInitial.bend as I
import ./TripRepeat.bend as B
import ./TripGuard.bend as G
import ./Modular.bend as M

# The first instruction of clear_a is exposed as G.resume. Both the
# initializer and whole-code splits check the remaining 24 instructions.
def suffix(phase:W.Code) -> W.Code:
  +next = I.follow(I.region(Q.clear_b(),I.region(Q.clear_c(),phase)))
  R.before(Q.select(Q.body(),16n,24n),next)

def continuation(+phase:W.Code) ->
  {G.resume(suffix(phase)) == I.region(Q.clear_a(),I.region(Q.clear_b(),I.region(Q.clear_c(),phase))) : W.Code}:
  {==}

def flow(f:W.Flow,m:Nat) -> W.Flow:
  W.looped_within(Q.restore(),W.leave(f),m,3120n)

def returns(f:W.Flow,m:Nat) -> S.Value:
  W.observe(flow(f,m))

def carried(+f:W.Flow,+g:W.Flow,+m:Nat,eq:{F.path(f) == g : W.Flow}) ->
  {F.path(flow(f,m)) == F.path(flow(g,m)) : W.Flow}:
  +a = W.leave(f)
  +b = W.leave(g)
  +mid = F.path(W.looped_within(Q.restore(),F.path(b),m,3120n))
  Equal.trans(W.Flow,F.path(flow(f,m)),mid,F.path(flow(g,m)),
    L.exec(~W.round_start,10n,3120n,Q.restore(),a,m,F.path(b),F.leave(f,g,eq)),
    Equal.sym(W.Flow,F.path(flow(g,m)),mid,L.through(~W.round_start,10n,3120n,Q.restore(),b,m)))

def selected(+f:W.Flow,+g:W.Flow,+m:Nat,eq:{F.path(f) == g : W.Flow}) ->
  {returns(f,m) == returns(g,m) : S.Value}:
  +after = flow(g,m)
  %Equal.sym(S.Value,W.observe(after),W.observe(F.path(after)),F.observe(after)) :
    {returns(f,m) == _ : S.Value}
  F.result(flow(f,m),F.path(after),carried(f,g,m,eq))

def grids(+n:Nat) -> D.Grid:
  +x = I.zeros(n)
  D.Rows{x,x,x,x,x,x}

def stage(code:W.Code,ls:W.Locals,g:D.Grid,+m:Nat) -> S.Value:
  returns(I.go(code,W.Run{ls,W.EmptyStack{},D.state(g)},m),m)

# Match the code for the first clear before specializing the machine to
# all three loops. Compare the resulting stores at an arbitrary count.
def selected_tail(+tail:W.Code,+ls:W.Locals,+m:Nat,+src:W.Code,+f:W.Flow,
                  shape:{G.resume(tail) == src : W.Code},
                  filled:{I.go(src,I.initial(ls),m) == f : W.Flow}) ->
  {G.later(tail,ls,m) == returns(f,m) : S.Value}:
  %Equal.sym(W.Code,G.resume(tail),src,shape) :
    {returns(W.looped_within(_,I.initial(ls),m,3120n),m) == returns(f,m) : S.Value}
  selected(W.looped_within(src,I.initial(ls),m,3120n),f,m,filled)

def initial(+phase:W.Code,+ls:W.Locals,+m:Nat,+n:Nat,
            filled:{I.go(I.region(Q.clear_a(),I.region(Q.clear_b(),I.region(Q.clear_c(),phase))),I.initial(ls),m) ==
                    I.go(phase,I.after_c(n,ls),m) : W.Flow}) ->
  {G.later(suffix(phase),ls,m) == stage(phase,I.third(n,ls),grids(n),m) : S.Value}:
  +src = I.region(Q.clear_a(),I.region(Q.clear_b(),I.region(Q.clear_c(),phase)))
  +after = I.go(phase,I.after_c(n,ls),m)
  Equal.trans(S.Value,G.later(suffix(phase),ls,m),returns(after,m),stage(phase,I.third(n,ls),grids(n),m),
    selected_tail(suffix(phase),ls,m,src,after,continuation(phase),filled),{==})

def cleared(+phase:W.Code,+ls:W.Locals,+m:Nat,
            +base:{W.get(ls,21n) == W.Frame{0n} : W.Slot},
            x:{W.get(ls,23n) == W.Frame{0n} : W.Slot},
            y:{W.get(ls,24n) == W.Frame{520n} : W.Slot},
            z:{W.get(ls,25n) == W.Frame{1040n} : W.Slot}) ->
  {G.later(suffix(phase),ls,m) == stage(phase,I.third(65n,ls),grids(65n),m) : S.Value}:
  initial(phase,ls,m,65n,I.complete(phase,ls,m,base,x,y,z))

# The live registers for the seed do not include the length difference
# (local 6) or any temporary used while filling the three scratch arrays.
def slots(+ls:W.Locals) -> W.Locals:
  W.SetAt{0n,W.get(ls,0n),W.SetAt{1n,W.get(ls,1n),W.SetAt{2n,W.get(ls,2n),
    W.SetAt{3n,W.get(ls,3n),W.SetAt{4n,W.get(ls,4n),W.SetAt{5n,W.get(ls,5n),
    W.SetAt{21n,W.get(ls,21n),W.SetAt{22n,W.get(ls,22n),W.SetAt{23n,W.get(ls,23n),
    W.SetAt{24n,W.get(ls,24n),W.SetAt{25n,W.get(ls,25n),W.BaseLocals{}}}}}}}}}}}}

def current(i:Nat,+k:Nat,+dst:Nat,+ls:W.Locals) ->
  {slots(B.ready(i,k,dst,ls)) == slots(ls) : W.Locals}:
  match i:
    case 0n: {==}
    case 1n+t: current(t,k,dst,ls)

def unchanged(+n:Nat,+ls:W.Locals) ->
  {slots(I.third(n,ls)) == slots(ls) : W.Locals}:
  +x = I.first(n,ls)
  +y = I.second(n,ls)
  %current(n,195n,0n,ls) : {slots(I.third(n,ls)) == _ : W.Locals}
  %current(n,260n,520n,x) : {slots(I.third(n,ls)) == _ : W.Locals}
  current(n,325n,1040n,y)

def expected(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat) -> W.Locals:
  slots(G.environment(p,xs,q,ys,limit,0n))

def Active(+phase:W.Code,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat) -> Type:
  @+ls:W.Locals -> @+d:Nat -> @ok:{slots(ls) == expected(p,xs,q,ys,limit) : W.Locals} ->
  {stage(phase,ls,grids(65n),m) == G.rows(xs,ys,limit,S.word(d),m) : S.Value}

def continued(+phase:W.Code,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,
              +ls:W.Locals,+d:Nat,same:{slots(ls) == expected(p,xs,q,ys,limit) : W.Locals},
              +base:{W.get(ls,21n) == W.Frame{0n} : W.Slot},x:{W.get(ls,23n) == W.Frame{0n} : W.Slot},
              y:{W.get(ls,24n) == W.Frame{520n} : W.Slot},z:{W.get(ls,25n) == W.Frame{1040n} : W.Slot},
              run:Active(phase,p,xs,q,ys,limit,m)) ->
  {G.later(suffix(phase),ls,m) == G.rows(xs,ys,limit,S.word(d),m) : S.Value}:
  %Equal.sym(S.Value,G.later(suffix(phase),ls,m),stage(phase,I.third(65n,ls),grids(65n),m),
    cleared(phase,ls,m,base,x,y,z)) : {_ == G.rows(xs,ys,limit,S.word(d),m) : S.Value}
  run(I.third(65n,ls),d,Equal.trans(W.Locals,slots(I.third(65n,ls)),slots(ls),
      expected(p,xs,q,ys,limit),unchanged(65n,ls),same))

def routed(+phase:W.Code,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,
           pos:Active(phase,p,xs,q,ys,limit,m),neg:Active(phase,p,xs,q,ys,limit,m)) ->
  {G.route(suffix(phase),p,xs,q,ys,limit,m) == M.fn89472(m,S.view(xs),S.view(ys),S.word(limit)) : S.Value}:
  G.reduce(suffix(phase),p,xs,q,ys,limit,m,
    (+d => continued(phase,p,xs,q,ys,limit,m,G.environment(p,xs,q,ys,limit,d),d,{==},{==},{==},{==},{==},pos)),
    (+d => +r => continued(phase,p,xs,q,ys,limit,m,G.negated(G.environment(p,xs,q,ys,limit,d),r),r,
                           {==},{==},{==},{==},{==},neg)))

def root(+code:W.Code,+ls:W.Locals,+m:Nat,+trips:W.Trips,+body:W.Code,+target:S.Value,
         split:{W.with_trips(code,32n,trips,W.NoCallee{}) == body : W.Code},
         frame:{W.allowance(code) == 3120n : Nat},
         initial:{W.prepare(ls,W.initial(W.get(ls,0n))) == W.Plain{W.Saved{}} : W.State},
         done:{W.observe(W.looped_within(body,W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m,3120n)) == target : S.Value}) ->
  {W.looped(code,ls,m,32n,trips,W.NoCallee{}) == target : S.Value}:
  +raw = W.with_trips(code,32n,trips,W.NoCallee{})
  +st = W.prepare(ls,W.initial(W.get(ls,0n)))
  +start : W.Flow = W.Run{ls,W.EmptyStack{},st}
  %Equal.sym(W.Code,raw,body,split) :
    {W.observe(W.looped_within(_,start,m,W.allowance(code))) == target : S.Value}
  %Equal.sym(Nat,W.allowance(code),3120n,frame) :
    {W.observe(W.looped_within(body,start,m,_)) == target : S.Value}
  %Equal.sym(W.State,st,W.Plain{W.Saved{}},initial) :
    {W.observe(W.looped_within(body,W.Run{ls,W.EmptyStack{},_},m,3120n)) == target : S.Value}
  done

def phase(xs:List<&2,Nat>,ys:List<&2,Nat>) -> W.Code:
  I.phase(1n+S.count(xs),1n+S.count(ys))

def trips(xs:List<&2,Nat>,ys:List<&2,Nat>) -> W.Trips:
  I.trips(66n,1n+S.count(xs),1n+S.count(ys))

# Match the schedule and continuation separately before instantiating
# the sixty-six rounds. This keeps the clock comparison outside the
# interpreter and avoids expanding the repeated bodies a second time.
def reschedule(+code:W.Code,+schedule:W.Trips,+actual:W.Trips,+first:W.Code,+last:W.Code,
               same:{schedule == actual : W.Trips},
               parts:{W.with_trips(code,32n,actual,W.NoCallee{}) == first : W.Code},
               joined:{first == last : W.Code}) ->
  {W.with_trips(code,32n,schedule,W.NoCallee{}) == last : W.Code}:
  %Equal.sym(W.Trips,schedule,actual,same) :
    {W.with_trips(code,32n,_,W.NoCallee{}) == last : W.Code}
  Equal.trans(W.Code,W.with_trips(code,32n,actual,W.NoCallee{}),first,last,parts,joined)

def tail_shape(+a:W.Code,+b:W.Code,ok:{a == b : W.Code}) ->
  {I.caller(66n,a) == G.original(suffix(b)) : W.Code}:
  %ok : {I.caller(66n,a) == G.original(suffix(_)) : W.Code}
  {==}

def split(+xs:List<&2,Nat>,+ys:List<&2,Nat>) ->
  {W.with_trips(T.code(),32n,trips(xs,ys),W.NoCallee{}) ==
   G.original(suffix(phase(xs,ys))) : W.Code}:
  +rows : Nat = 1n+S.count(xs)
  +cols : Nat = 1n+S.count(ys)
  +part = I.phase(rows,cols)
  reschedule(T.code(),trips(xs,ys),I.trips(66n,rows,cols),I.caller(66n,part),G.original(suffix(phase(xs,ys))),
    {==},I.split(66n,rows,cols),tail_shape(part,phase(xs,ys),{==}))

# Open the route while its continuation is still arbitrary. Deferring
# that equality until the caller supplies the concrete body would run
# the three initializers again under both observations.
def start(+tail:W.Code,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat) ->
  {W.observe(W.looped_within(G.original(tail),
    W.Run{H.args(p,xs,q,ys,limit),W.EmptyStack{},W.Plain{W.Saved{}}},m,3120n)) ==
   G.route(tail,p,xs,q,ys,limit,m) : S.Value}:
  {==}

def composed(+tail:W.Code,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,+target:S.Value,
             out:{M.fn89472(m,S.view(xs),S.view(ys),S.word(limit)) == target : S.Value},
             steps:{G.route(tail,p,xs,q,ys,limit,m) == M.fn89472(m,S.view(xs),S.view(ys),S.word(limit)) : S.Value}) ->
  {W.observe(W.looped_within(G.original(tail),
    W.Run{H.args(p,xs,q,ys,limit),W.EmptyStack{},W.Plain{W.Saved{}}},m,3120n)) == target : S.Value}:
  +ls = H.args(p,xs,q,ys,limit)
  +value = W.observe(W.looped_within(G.original(tail),W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m,3120n))
  +route = G.route(tail,p,xs,q,ys,limit,m)
  Equal.trans(S.Value,value,route,target,start(tail,p,xs,q,ys,limit,m),
    Equal.trans(S.Value,route,M.fn89472(m,S.view(xs),S.view(ys),S.word(limit)),target,steps,out))

def reduce(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,
           pos:Active(phase(xs,ys),p,xs,q,ys,S.bits64(limit),m),
           neg:Active(phase(xs,ys),p,xs,q,ys,S.bits64(limit),m)) ->
  {W.looped(T.code(),H.args(p,xs,q,ys,S.bits64(limit)),m,32n,trips(xs,ys),W.NoCallee{}) ==
   M.run(m,xs,ys,limit) : S.Value}:
  +body = phase(xs,ys)
  +v = S.bits64(limit)
  root(T.code(),H.args(p,xs,q,ys,v),m,trips(xs,ys),G.original(suffix(body)),M.run(m,xs,ys,limit),
       split(xs,ys),{==},{==},
       composed(suffix(body),p,xs,q,ys,v,m,M.run(m,xs,ys,limit),{==},routed(body,p,xs,q,ys,v,m,pos,neg)))
