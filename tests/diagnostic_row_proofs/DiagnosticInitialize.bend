import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticRows.bend as R
import ./DiagnosticRepeat.bend as D

# Compose the actual fill, loop and copy with the following code.
# The same m, loop limit and scratch budget apply throughout.
def go(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(W.limited_in(code,f,m,10n,3120n))

def through(+p: J.Prefix,+tail: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,
             first: {go(J.emit(p,W.End{}),f,m) == g : W.Flow}) ->
  {go(J.emit(p,tail),f,m) == go(tail,g,m) : W.Flow}:
  +raw = W.limited_in(J.emit(p,W.End{}),f,m,10n,3120n)
  %Equal.sym(W.Flow,W.limited_in(J.emit(p,tail),f,m,10n,3120n),
    W.limited_in(tail,raw,m,10n,3120n),J.compose_in(p,tail,f,m,10n,3120n)) :
    {F.path(_) == go(tail,g,m) : W.Flow}
  F.exec_in(tail,raw,m,g,3120n,first)

def last(k: Nat,dst: Nat,ls: W.Locals) -> W.Locals:
  D.ready(65n,k,dst,ls)

def filled(+k: Nat,dst: Nat,ls: W.Locals,rest: W.WordSpans) -> W.Flow:
  R.initialized(last(k,dst,ls),D.rows(65n,k,rest))

def leave(+tail: W.Code,+k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
          size: {I.top(k,spare) == 3120n : Nat}) ->
  {go(W.Block{D.loop_code(),tail},D.start(k,dst,ls,rest),m) == go(tail,filled(k,dst,ls,rest),m) : W.Flow}:
  +raw = W.limited_in(D.loop_code(),D.start(k,dst,ls,rest),m,10n,3120n)
  F.exec_in(tail,W.leave(raw),m,filled(k,dst,ls,rest),3120n,
    F.leave(raw,D.done(k,dst,ls,rest),D.finished(k,spare,dst,ls,rest,m,size)))

def copy(src: Nat,dst: Nat,ls: W.Locals,rows: W.WordSpans,+m: Nat) -> W.Flow:
  +stack : W.Stack = W.Push{W.Large{520n},W.Push{W.Frame{src},W.Push{W.Frame{dst},W.EmptyStack{}}}}
  go(W.End{},W.step_with(W.Copy{},stack,ls,R.live(rows),m,3120n),m)

def copied(+k: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat) ->
  {go(Q.snapshot(),filled(k,dst,ls,rest),m) ==
   copy(Nat.mul(k,8n),dst,last(k,dst,ls),D.rows(65n,k,rest),m) : W.Flow}:
  +locals = last(k,dst,ls)
  +rows = D.rows(65n,k,rest)
  +src = Nat.mul(k,8n)
  +done = copy(src,dst,locals,rows,m)
  %Equal.sym(W.Slot,W.get(locals,26n),W.Frame{dst},D.target(65n,k,dst,ls)) :
    {go(Q.select(Q.snapshot(),1n,7n),W.push(_,locals,W.EmptyStack{},R.live(rows)),m) == done : W.Flow}
  %Equal.sym(W.Slot,W.get(locals,27n),W.Frame{src},D.place(65n,k,dst,ls)) :
    {go(Q.select(Q.snapshot(),4n,4n),W.push(_,locals,W.Push{W.Frame{dst},W.EmptyStack{}},R.live(rows)),m) == done : W.Flow}
  {==}

def region(+clear: W.Code,+tail: W.Code,+f: W.Flow,+g: W.Flow,+k: Nat,+spare: Nat,+dst: Nat,
           +ls: W.Locals,+rest: W.WordSpans,+m: Nat,size: {I.top(k,spare) == 3120n : Nat},
           admitted: {go(R.before(clear,W.End{}),f,m) == D.start(k,dst,ls,rest) : W.Flow},
           installed: {copy(Nat.mul(k,8n),dst,last(k,dst,ls),D.rows(65n,k,rest),m) == g : W.Flow}) ->
  {go(R.region(clear,tail),f,m) == go(tail,g,m) : W.Flow}:
  +after = R.before(Q.snapshot(),tail)
  +middle : W.Code = W.Block{D.loop_code(),after}
  +head = D.start(k,dst,ls,rest)
  +end = filled(k,dst,ls,rest)
  %Equal.sym(W.Flow,go(R.region(clear,tail),f,m),go(middle,head,m),
    through(J.prefix(clear),middle,f,head,m,admitted)) : {_ == go(tail,g,m) : W.Flow}
  %Equal.sym(W.Flow,go(middle,head,m),go(after,end,m),leave(after,k,spare,dst,ls,rest,m,size)) :
    {_ == go(tail,g,m) : W.Flow}
  through(J.prefix(Q.snapshot()),tail,end,g,m,
    Equal.trans(W.Flow,go(Q.snapshot(),end,m),copy(Nat.mul(k,8n),dst,last(k,dst,ls),D.rows(65n,k,rest),m),
      g,copied(k,dst,ls,rest,m),installed))

# Keep the size symbolic while composing the three applications.
# The equality pins it to the iteration count in the quoted program.
def sized(+n: Nat,ends: {n == 65n : Nat},+clear: W.Code,+tail: W.Code,+f: W.Flow,+g: W.Flow,
          +k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
          size: {I.top(k,spare) == 3120n : Nat},
          admitted: {go(R.before(clear,W.End{}),f,m) == D.start(k,dst,ls,rest) : W.Flow},
          installed: {copy(Nat.mul(k,8n),dst,D.ready(n,k,dst,ls),D.rows(n,k,rest),m) == g : W.Flow}) ->
  {go(R.region(clear,tail),f,m) == go(tail,g,m) : W.Flow}:
  region(clear,tail,f,g,k,spare,dst,ls,rest,m,size,admitted,
    %ends : {copy(Nat.mul(k,8n),dst,D.ready(_,k,dst,ls),D.rows(_,k,rest),m) == g : W.Flow}
    installed)

def zeros(+n: Nat) -> W.WordWrites: D.zeroes(n)
def one(+n: Nat) -> W.WordSpans: R.first(zeros(n))
def two(+n: Nat) -> W.WordSpans: R.second(zeros(n),zeros(n))
def three(+n: Nat) -> W.WordSpans: R.third(zeros(n),zeros(n),zeros(n))

def first(+n: Nat,ls: W.Locals) -> W.Locals: D.ready(n,195n,0n,R.bases(ls))
def second(+n: Nat,ls: W.Locals) -> W.Locals: D.ready(n,260n,520n,first(n,ls))
def third(+n: Nat,ls: W.Locals) -> W.Locals: D.ready(n,325n,1040n,second(n,ls))

def initial(ls: W.Locals) -> W.Flow: W.Run{R.bases(ls),W.EmptyStack{},R.start()}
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

def base_next(+n: Nat,+ls: W.Locals) ->
  {W.get(second(n,ls),21n) == W.Frame{0n} : W.Slot}:
  Equal.trans(W.Slot,W.get(second(n,ls),21n),W.get(first(n,ls),21n),W.Frame{0n},
    origin(n,260n,520n,first(n,ls)),origin(n,195n,0n,R.bases(ls)))

def curr_next(+n: Nat,+ls: W.Locals) ->
  {W.get(second(n,ls),25n) == W.Frame{1040n} : W.Slot}:
  Equal.trans(W.Slot,W.get(second(n,ls),25n),W.get(first(n,ls),25n),W.Frame{1040n},
    curr(n,260n,520n,first(n,ls)),curr(n,195n,0n,R.bases(ls)))

def clear_b(+n: Nat,+ls: W.Locals,+m: Nat,
            dest: {W.get(ls,24n) == W.Frame{520n} : W.Slot},
            base: {W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {go(R.before(Q.clear_b(),W.End{}),R.initialized(ls,one(n)),m) ==
   D.start(260n,520n,ls,one(n)) : W.Flow}:
  +st = R.live(one(n))
  +done = D.start(260n,520n,ls,one(n))
  +initial : W.Locals = W.SetAt{26n,W.Frame{520n},ls}
  %Equal.sym(W.Slot,W.get(ls,24n),W.Frame{520n},dest) :
    {go(Q.select(Q.clear_b(),1n,24n),W.push(_,ls,W.EmptyStack{},st),m) == done : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,21n),W.Frame{0n},base) :
    {go(Q.select(Q.clear_b(),3n,22n),W.push(_,initial,W.EmptyStack{},st),m) == done : W.Flow}
  {==}

def clear_c(+n: Nat,+ls: W.Locals,+m: Nat,
            dest: {W.get(ls,25n) == W.Frame{1040n} : W.Slot},
            base: {W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {go(R.before(Q.clear_c(),W.End{}),R.initialized(ls,two(n)),m) ==
   D.start(325n,1040n,ls,two(n)) : W.Flow}:
  +st = R.live(two(n))
  +done = D.start(325n,1040n,ls,two(n))
  +initial : W.Locals = W.SetAt{26n,W.Frame{1040n},ls}
  %Equal.sym(W.Slot,W.get(ls,25n),W.Frame{1040n},dest) :
    {go(Q.select(Q.clear_c(),1n,24n),W.push(_,ls,W.EmptyStack{},st),m) == done : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,21n),W.Frame{0n},base) :
    {go(Q.select(Q.clear_c(),3n,22n),W.push(_,initial,W.EmptyStack{},st),m) == done : W.Flow}
  {==}

def snapshot_a(+ls: W.Locals,+a: W.WordWrites,m: Nat) ->
  {copy(1560n,0n,ls,R.first_temp(a),m) == R.initialized(ls,R.first(a)) : W.Flow}: {==}

def snapshot_b(+ls: W.Locals,+a: W.WordWrites,+b: W.WordWrites,m: Nat) ->
  {copy(2080n,520n,ls,R.second_temp(a,b),m) == R.initialized(ls,R.second(a,b)) : W.Flow}: {==}

def snapshot_c(+ls: W.Locals,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,m: Nat) ->
  {copy(2600n,1040n,ls,R.third_temp(a,b,c),m) == R.initialized(ls,R.third(a,b,c)) : W.Flow}: {==}

def a(+n: Nat,+ends: {n == 65n : Nat},+tail: W.Code,+ls: W.Locals,+m: Nat) ->
  {go(R.region(Q.clear_a(),tail),initial(ls),m) == go(tail,after_a(n,ls),m) : W.Flow}:
  sized(n,ends,Q.clear_a(),tail,initial(ls),after_a(n,ls),195n,1040n,0n,R.bases(ls),W.NoSpans{},m,
    {==},R.clear_a(ls,m),snapshot_a(first(n,ls),zeros(n),m))

def b(+n: Nat,+ends: {n == 65n : Nat},+tail: W.Code,+ls: W.Locals,+m: Nat) ->
  {go(R.region(Q.clear_b(),tail),after_a(n,ls),m) == go(tail,after_b(n,ls),m) : W.Flow}:
  sized(n,ends,Q.clear_b(),tail,after_a(n,ls),after_b(n,ls),260n,520n,520n,first(n,ls),one(n),m,
    {==},clear_b(n,first(n,ls),m,prev(n,195n,0n,R.bases(ls)),origin(n,195n,0n,R.bases(ls))),
    snapshot_b(second(n,ls),zeros(n),zeros(n),m))

def c(+n: Nat,+ends: {n == 65n : Nat},+tail: W.Code,+ls: W.Locals,+m: Nat) ->
  {go(R.region(Q.clear_c(),tail),after_b(n,ls),m) == go(tail,after_c(n,ls),m) : W.Flow}:
  sized(n,ends,Q.clear_c(),tail,after_b(n,ls),after_c(n,ls),325n,0n,1040n,second(n,ls),two(n),m,
    {==},clear_c(n,second(n,ls),m,curr_next(n,ls),base_next(n,ls)),
    snapshot_c(third(n,ls),zeros(n),zeros(n),zeros(n),m))

def cleared(+n: Nat,+ends: {n == 65n : Nat},+tail: W.Code,+ls: W.Locals,+m: Nat) ->
  {go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),tail))),initial(ls),m) ==
   go(tail,after_c(n,ls),m) : W.Flow}:
  +z = R.region(Q.clear_c(),tail)
  +y = R.region(Q.clear_b(),z)
  %Equal.sym(W.Flow,go(R.region(Q.clear_a(),y),initial(ls),m),go(y,after_a(n,ls),m),a(n,ends,y,ls,m)) :
    {_ == go(tail,after_c(n,ls),m) : W.Flow}
  %Equal.sym(W.Flow,go(y,after_a(n,ls),m),go(z,after_b(n,ls),m),b(n,ends,z,ls,m)) :
    {_ == go(tail,after_c(n,ls),m) : W.Flow}
  c(n,ends,tail,ls,m)

# Quantify over the continuation so the kernel need not unfold the
# nested distance loops while checking this reduction.
def complete(+tail: W.Code,+ls: W.Locals,+m: Nat) ->
  {go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),tail))),initial(ls),m) ==
   go(tail,after_c(65n,ls),m) : W.Flow}:
  cleared(65n,{==},tail,ls,m)
