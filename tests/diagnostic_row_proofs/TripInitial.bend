import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticRows.bend as R
import ./DiagnosticRepeat.bend as V
import ./TripRepeat.bend as D
import ./TripFlow.bend as L
import ./Target.bend as T

# Compose the actual fill, loop and copy with the following code.
# The same m, loop limit and scratch budget apply throughout.
def go(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(W.looped_within(code,f,m,3120n))

def follow(tail: W.Code) -> W.Code:
  W.Block{D.loop_code(),R.before(Q.snapshot(),tail)}

def region(clear: W.Code,tail: W.Code) -> W.Code:
  R.before(clear,follow(tail))

def finish(rows: Nat,columns: Nat) -> W.Trips:
  W.Trip{Nat.add(65n,1n),W.NoTrips{},W.Trip{rows,
    W.Trip{columns,W.NoTrips{},W.Trip{Nat.add(65n,1n),W.NoTrips{},W.NoTrips{}}},W.NoTrips{}}}

# Keep the trip count symbolic while comparing the two decompositions.
# The separate complete lemma runs precisely 66 rounds of each fill.
def trips(+count: Nat,rows: Nat,columns: Nat) -> W.Trips:
  W.Trip{count,W.NoTrips{},W.Trip{count,W.NoTrips{},W.Trip{count,W.NoTrips{},finish(rows,columns)}}}

def phase(rows: Nat,columns: Nat) -> W.Code:
  W.with_trips(Q.phase(),32n,finish(rows,columns),W.NoCallee{})

def loop(count: Nat) -> W.Code:
  W.with_trips(V.loop_code(),32n,W.Trip{count,W.NoTrips{},W.NoTrips{}},W.NoCallee{})

def stage(count: Nat,clear: W.Code,tail: W.Code) -> W.Code:
  R.before(clear,W.Block{loop(count),R.before(Q.snapshot(),tail)})

def stages(+count: Nat,tail: W.Code) -> W.Code:
  stage(count,Q.clear_a(),stage(count,Q.clear_b(),stage(count,Q.clear_c(),tail)))

def caller(count: Nat,tail: W.Code) -> W.Code:
  R.before(T.prefix(),R.before(Q.bases(),W.Block{R.before(Q.checks(),stages(count,tail)),Q.restore()}))

def split(+count: Nat,+rows: Nat,+columns: Nat) ->
  {W.with_trips(T.code(),32n,trips(count,rows,columns),W.NoCallee{}) ==
   caller(count,phase(rows,columns)) : W.Code}:
  {==}

def last(k: Nat,dst: Nat,ls: W.Locals) -> W.Locals:
  D.ready(65n,k,dst,ls)

def filled(+k: Nat,dst: Nat,ls: W.Locals,rest: W.WordSpans) -> W.Flow:
  R.initialized(last(k,dst,ls),V.rows(65n,k,rest))

def route(+code: W.Code,+tail: W.Code,+before: W.Locals,+prior: W.WordSpans,+ls: W.Locals,+st: W.State,+m: Nat,
          ok: {F.path(W.looped_within(code,R.initialized(before,prior),m,3120n)) == W.Jump{0n,ls,st} : W.Flow}) ->
  {go(W.Block{code,tail},R.initialized(before,prior),m) == go(tail,W.Run{ls,W.EmptyStack{},st},m) : W.Flow}:
  +raw = W.looped_within(code,R.initialized(before,prior),m,3120n)
  +out : W.Flow = W.Jump{0n,ls,st}
  L.exec(~W.round_start,10n,3120n,tail,W.leave(raw),m,W.Run{ls,W.EmptyStack{},st},
    F.leave(raw,out,ok))

def leave(+tail: W.Code,+k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
          size: {I.top(k,spare) == 3120n : Nat}) ->
  {go(W.Block{D.loop_code(),tail},V.start(k,dst,ls,rest),m) == go(tail,filled(k,dst,ls,rest),m) : W.Flow}:
  route(D.loop_code(),tail,V.history(0n,k,dst,ls),V.rows(0n,k,rest),D.ready(65n,k,dst,ls),R.live(V.rows(65n,k,rest)),m,
    D.finished(k,spare,dst,ls,rest,m,size))

def copy(tail: W.Code,src: Nat,dst: Nat,ls: W.Locals,rows: W.WordSpans,+m: Nat) -> W.Flow:
  +stack : W.Stack = W.Push{W.Large{520n},W.Push{W.Frame{src},W.Push{W.Frame{dst},W.EmptyStack{}}}}
  go(tail,W.step_with(W.Copy{},stack,ls,R.live(rows),m,3120n),m)

def copied(+n: Nat,+tail: W.Code,+k: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat) ->
  {go(R.before(Q.snapshot(),tail),R.initialized(D.ready(n,k,dst,ls),V.rows(n,k,rest)),m) ==
   copy(tail,Nat.mul(k,8n),dst,D.ready(n,k,dst,ls),V.rows(n,k,rest),m) : W.Flow}:
  +locals = D.ready(n,k,dst,ls)
  +rows = V.rows(n,k,rest)
  +src = Nat.mul(k,8n)
  +done = copy(tail,src,dst,locals,rows,m)
  %Equal.sym(W.Slot,W.get(locals,26n),W.Frame{dst},D.target(n,k,dst,ls)) :
    {go(R.before(Q.select(Q.snapshot(),1n,7n),tail),W.push(_,locals,W.EmptyStack{},R.live(rows)),m) == done : W.Flow}
  %Equal.sym(W.Slot,W.get(locals,27n),W.Frame{src},D.place(n,k,dst,ls)) :
    {go(R.before(Q.select(Q.snapshot(),4n,4n),tail),W.push(_,locals,W.Push{W.Frame{dst},W.EmptyStack{}},R.live(rows)),m) == done : W.Flow}
  {==}

def sized(+n: Nat,ends: {n == 65n : Nat},+clear: W.Code,+tail: W.Code,+f: W.Flow,+g: W.Flow,
          +k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
          size: {I.top(k,spare) == 3120n : Nat},
          admitted: {go(R.before(clear,follow(tail)),f,m) == go(follow(tail),V.start(k,dst,ls,rest),m) : W.Flow},
          installed: {copy(tail,Nat.mul(k,8n),dst,D.ready(n,k,dst,ls),V.rows(n,k,rest),m) == go(tail,g,m) : W.Flow}) ->
  {go(region(clear,tail),f,m) == go(tail,g,m) : W.Flow}:
  +middle = follow(tail)
  +head = V.start(k,dst,ls,rest)
  +after = R.before(Q.snapshot(),tail)
  +end = filled(k,dst,ls,rest)
  +res = go(tail,g,m)
  %Equal.sym(W.Flow,go(region(clear,tail),f,m),go(middle,head,m),admitted) :
    {_ == res : W.Flow}
  %Equal.sym(W.Flow,go(middle,head,m),go(after,end,m),leave(after,k,spare,dst,ls,rest,m,size)) :
    {_ == res : W.Flow}
  %Equal.sym(W.Flow,go(after,end,m),copy(tail,Nat.mul(k,8n),dst,last(k,dst,ls),V.rows(65n,k,rest),m),
    copied(65n,tail,k,dst,ls,rest,m)) : {_ == res : W.Flow}
  %ends : {copy(tail,Nat.mul(k,8n),dst,D.ready(_,k,dst,ls),V.rows(_,k,rest),m) == res : W.Flow}
  installed

def zeros(+n: Nat) -> W.WordWrites: V.zeroes(n)
def one(+n: Nat) -> W.WordSpans: R.first(zeros(n))
def two(+n: Nat) -> W.WordSpans: R.second(zeros(n),zeros(n))
def three(+n: Nat) -> W.WordSpans: R.third(zeros(n),zeros(n),zeros(n))

def first(+n: Nat,ls: W.Locals) -> W.Locals: D.ready(n,195n,0n,ls)
def second(+n: Nat,ls: W.Locals) -> W.Locals: D.ready(n,260n,520n,first(n,ls))
def third(+n: Nat,ls: W.Locals) -> W.Locals: D.ready(n,325n,1040n,second(n,ls))

def initial(ls: W.Locals) -> W.Flow: W.Run{ls,W.EmptyStack{},R.start()}
def after_a(+n: Nat,ls: W.Locals) -> W.Flow: R.initialized(first(n,ls),one(n))
def after_b(+n: Nat,ls: W.Locals) -> W.Flow: R.initialized(second(n,ls),two(n))
def after_c(+n: Nat,ls: W.Locals) -> W.Flow: R.initialized(third(n,ls),three(n))

# Initialization preserves the base addresses through every backedge.

def origin(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(D.ready(i,k,dst,ls),21n) == W.get(ls,21n) : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: origin(j,k,dst,ls)

def prev(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(D.ready(i,k,dst,ls),24n) == W.get(ls,24n) : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: prev(j,k,dst,ls)

def curr(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(D.ready(i,k,dst,ls),25n) == W.get(ls,25n) : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: curr(j,k,dst,ls)


def base_next(+n: Nat,+ls: W.Locals,base:{W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {W.get(second(n,ls),21n) == W.Frame{0n} : W.Slot}:
  %base : {W.get(second(n,ls),21n) == _ : W.Slot}
  Equal.trans(W.Slot,W.get(second(n,ls),21n),W.get(first(n,ls),21n),W.get(ls,21n),
    origin(n,260n,520n,first(n,ls)),origin(n,195n,0n,ls))

def curr_next(+n: Nat,+ls: W.Locals,dest:{W.get(ls,25n) == W.Frame{1040n} : W.Slot}) ->
  {W.get(second(n,ls),25n) == W.Frame{1040n} : W.Slot}:
  %dest : {W.get(second(n,ls),25n) == _ : W.Slot}
  Equal.trans(W.Slot,W.get(second(n,ls),25n),W.get(first(n,ls),25n),W.get(ls,25n),
    curr(n,260n,520n,first(n,ls)),curr(n,195n,0n,ls))

def clear_a(+tail: W.Code,+ls: W.Locals,+m: Nat,
            dest:{W.get(ls,23n) == W.Frame{0n} : W.Slot},
            base:{W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {go(R.before(Q.clear_a(),tail),initial(ls),m) ==
   go(tail,V.start(195n,0n,ls,W.NoSpans{}),m) : W.Flow}:
  +st = R.start()
  +done = go(tail,V.start(195n,0n,ls,W.NoSpans{}),m)
  +opened : W.Locals = W.SetAt{26n,W.Frame{0n},ls}
  %Equal.sym(W.Slot,W.get(ls,23n),W.Frame{0n},dest) :
    {go(R.before(Q.select(Q.clear_a(),1n,24n),tail),W.push(_,ls,W.EmptyStack{},st),m) == done : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,21n),W.Frame{0n},base) :
    {go(R.before(Q.select(Q.clear_a(),3n,22n),tail),W.push(_,opened,W.EmptyStack{},st),m) == done : W.Flow}
  {==}

def clear_b(+tail: W.Code,+n: Nat,+ls: W.Locals,+m: Nat,
            dest: {W.get(ls,24n) == W.Frame{520n} : W.Slot},
            base: {W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {go(R.before(Q.clear_b(),tail),R.initialized(ls,one(n)),m) ==
   go(tail,V.start(260n,520n,ls,one(n)),m) : W.Flow}:
  +st = R.live(one(n))
  +done = go(tail,V.start(260n,520n,ls,one(n)),m)
  +initial : W.Locals = W.SetAt{26n,W.Frame{520n},ls}
  %Equal.sym(W.Slot,W.get(ls,24n),W.Frame{520n},dest) :
    {go(R.before(Q.select(Q.clear_b(),1n,24n),tail),W.push(_,ls,W.EmptyStack{},st),m) == done : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,21n),W.Frame{0n},base) :
    {go(R.before(Q.select(Q.clear_b(),3n,22n),tail),W.push(_,initial,W.EmptyStack{},st),m) == done : W.Flow}
  {==}

def clear_c(+tail: W.Code,+n: Nat,+ls: W.Locals,+m: Nat,
            dest: {W.get(ls,25n) == W.Frame{1040n} : W.Slot},
            base: {W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {go(R.before(Q.clear_c(),tail),R.initialized(ls,two(n)),m) ==
   go(tail,V.start(325n,1040n,ls,two(n)),m) : W.Flow}:
  +st = R.live(two(n))
  +done = go(tail,V.start(325n,1040n,ls,two(n)),m)
  +initial : W.Locals = W.SetAt{26n,W.Frame{1040n},ls}
  %Equal.sym(W.Slot,W.get(ls,25n),W.Frame{1040n},dest) :
    {go(R.before(Q.select(Q.clear_c(),1n,24n),tail),W.push(_,ls,W.EmptyStack{},st),m) == done : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,21n),W.Frame{0n},base) :
    {go(R.before(Q.select(Q.clear_c(),3n,22n),tail),W.push(_,initial,W.EmptyStack{},st),m) == done : W.Flow}
  {==}

def stack(src: Nat,dst: Nat) -> W.Stack:
  W.Push{W.Large{520n},W.Push{W.Frame{src},W.Push{W.Frame{dst},W.EmptyStack{}}}}

def applied(src: Nat,dst: Nat,ls: W.Locals,rows: W.WordSpans,m: Nat) -> W.Flow:
  W.step_with(W.Copy{},stack(src,dst),ls,R.live(rows),m,3120n)

def snapshot(+tail: W.Code,+src: Nat,+dst: Nat,+ls: W.Locals,+rows: W.WordSpans,+next: W.WordSpans,+m: Nat,
             valid: {F.path(applied(src,dst,ls,rows,m)) == R.initialized(ls,next) : W.Flow}) ->
  {copy(tail,src,dst,ls,rows,m) == go(tail,R.initialized(ls,next),m) : W.Flow}:
  L.exec(~W.round_start,10n,3120n,tail,applied(src,dst,ls,rows,m),m,R.initialized(ls,next),valid)

def snapshot_a(+tail: W.Code,+ls: W.Locals,+a: W.WordWrites,m: Nat) ->
  {copy(tail,1560n,0n,ls,R.first_temp(a),m) == go(tail,R.initialized(ls,R.first(a)),m) : W.Flow}:
  snapshot(tail,1560n,0n,ls,R.first_temp(a),R.first(a),m,{==})

def snapshot_b(+tail: W.Code,+ls: W.Locals,+a: W.WordWrites,+b: W.WordWrites,m: Nat) ->
  {copy(tail,2080n,520n,ls,R.second_temp(a,b),m) == go(tail,R.initialized(ls,R.second(a,b)),m) : W.Flow}:
  snapshot(tail,2080n,520n,ls,R.second_temp(a,b),R.second(a,b),m,{==})

def snapshot_c(+tail: W.Code,+ls: W.Locals,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,m: Nat) ->
  {copy(tail,2600n,1040n,ls,R.third_temp(a,b,c),m) == go(tail,R.initialized(ls,R.third(a,b,c)),m) : W.Flow}:
  snapshot(tail,2600n,1040n,ls,R.third_temp(a,b,c),R.third(a,b,c),m,{==})

def a(+n: Nat,+ends: {n == 65n : Nat},+tail: W.Code,+ls: W.Locals,+m: Nat,
      dest:{W.get(ls,23n) == W.Frame{0n} : W.Slot},base:{W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {go(region(Q.clear_a(),tail),initial(ls),m) == go(tail,after_a(n,ls),m) : W.Flow}:
  sized(n,ends,Q.clear_a(),tail,initial(ls),after_a(n,ls),195n,1040n,0n,ls,W.NoSpans{},m,
    {==},clear_a(follow(tail),ls,m,dest,base),snapshot_a(tail,first(n,ls),zeros(n),m))

def b(+n: Nat,+ends: {n == 65n : Nat},+tail: W.Code,+ls: W.Locals,+m: Nat,
      dest:{W.get(ls,24n) == W.Frame{520n} : W.Slot},base:{W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {go(region(Q.clear_b(),tail),after_a(n,ls),m) == go(tail,after_b(n,ls),m) : W.Flow}:
  sized(n,ends,Q.clear_b(),tail,after_a(n,ls),after_b(n,ls),260n,520n,520n,first(n,ls),one(n),m,
    {==},clear_b(follow(tail),n,first(n,ls),m,Equal.trans(W.Slot,W.get(first(n,ls),24n),W.get(ls,24n),W.Frame{520n},prev(n,195n,0n,ls),dest),
      Equal.trans(W.Slot,W.get(first(n,ls),21n),W.get(ls,21n),W.Frame{0n},origin(n,195n,0n,ls),base)),
    snapshot_b(tail,second(n,ls),zeros(n),zeros(n),m))

def c(+n: Nat,+ends: {n == 65n : Nat},+tail: W.Code,+ls: W.Locals,+m: Nat,
      dest:{W.get(ls,25n) == W.Frame{1040n} : W.Slot},base:{W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {go(region(Q.clear_c(),tail),after_b(n,ls),m) == go(tail,after_c(n,ls),m) : W.Flow}:
  sized(n,ends,Q.clear_c(),tail,after_b(n,ls),after_c(n,ls),325n,0n,1040n,second(n,ls),two(n),m,
    {==},clear_c(follow(tail),n,second(n,ls),m,curr_next(n,ls,dest),base_next(n,ls,base)),
    snapshot_c(tail,third(n,ls),zeros(n),zeros(n),zeros(n),m))

def cleared(+n: Nat,+ends: {n == 65n : Nat},+tail: W.Code,+ls: W.Locals,+m: Nat,
            +base:{W.get(ls,21n) == W.Frame{0n} : W.Slot},
            x:{W.get(ls,23n) == W.Frame{0n} : W.Slot},
            y0:{W.get(ls,24n) == W.Frame{520n} : W.Slot},
            z0:{W.get(ls,25n) == W.Frame{1040n} : W.Slot}) ->
  {go(region(Q.clear_a(),region(Q.clear_b(),region(Q.clear_c(),tail))),initial(ls),m) ==
   go(tail,after_c(n,ls),m) : W.Flow}:
  +z = region(Q.clear_c(),tail)
  +y = region(Q.clear_b(),z)
  %Equal.sym(W.Flow,go(region(Q.clear_a(),y),initial(ls),m),go(y,after_a(n,ls),m),a(n,ends,y,ls,m,x,base)) :
    {_ == go(tail,after_c(n,ls),m) : W.Flow}
  %Equal.sym(W.Flow,go(y,after_a(n,ls),m),go(z,after_b(n,ls),m),b(n,ends,z,ls,m,y0,base)) :
    {_ == go(tail,after_c(n,ls),m) : W.Flow}
  c(n,ends,tail,ls,m,z0,base)

# Quantify over the continuation so the kernel need not unfold the
# nested distance loops while checking this reduction.
def complete(+tail: W.Code,+ls: W.Locals,+m: Nat,
            +base:{W.get(ls,21n) == W.Frame{0n} : W.Slot},
            x:{W.get(ls,23n) == W.Frame{0n} : W.Slot},
            y0:{W.get(ls,24n) == W.Frame{520n} : W.Slot},
            z0:{W.get(ls,25n) == W.Frame{1040n} : W.Slot}) ->
  {go(region(Q.clear_a(),region(Q.clear_b(),region(Q.clear_c(),tail))),initial(ls),m) ==
   go(tail,after_c(65n,ls),m) : W.Flow}:
  cleared(65n,{==},tail,ls,m,base,x,y0,z0)

# Connect the symbolic split to the execution theorem, including the
# last unsuccessful test of each initializer, for any continuation.
def shape(+tail:W.Code) ->
  {stages(Nat.add(65n,1n),tail) ==
   region(Q.clear_a(),region(Q.clear_b(),region(Q.clear_c(),tail))) : W.Code}:
  {==}

def initialized(+tail:W.Code,+ls:W.Locals,+m:Nat,
                base:{W.get(ls,21n) == W.Frame{0n} : W.Slot},
                x:{W.get(ls,23n) == W.Frame{0n} : W.Slot},
                y:{W.get(ls,24n) == W.Frame{520n} : W.Slot},
                z:{W.get(ls,25n) == W.Frame{1040n} : W.Slot}) ->
  {go(stages(Nat.add(65n,1n),tail),initial(ls),m) == go(tail,after_c(65n,ls),m) : W.Flow}:
  +body = region(Q.clear_a(),region(Q.clear_b(),region(Q.clear_c(),tail)))
  %Equal.sym(W.Code,stages(Nat.add(65n,1n),tail),body,shape(tail)) :
    {go(_,initial(ls),m) == go(tail,after_c(65n,ls),m) : W.Flow}
  complete(tail,ls,m,base,x,y,z)
