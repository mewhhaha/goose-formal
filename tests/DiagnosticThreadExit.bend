import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./DiagnosticParser.bend as P
import ./DiagnosticAccept.bend as E
import ./DiagnosticSites.bend as N
import ./DiagnosticFailure.bend as A
import ./DiagnosticThread.bend as H
import ./ThreadSource.bend as Q
import ./CallerTarget.bend as C
import ./Target.bend as T

# A bare return in the source projection produces true. The same
# return in Wasm leaves the stack empty, with no pending writes.
type Exit is Data:
  Back{locals: W.Locals}
  Missing{}

def value(e: Exit) -> S.Value:
  match e:
    case Back{ls}: S.bit(True{})
    case Missing{}: S.Fault{}

def exit(e: Exit,d: Nat) -> W.Flow:
  match e:
    case Back{ls}: H.jump(ls,d)
    case Missing{}: W.Trap{}

def final(e: Exit) -> W.Flow:
  W.leave(exit(e,0n))

def args() -> W.Code:
  J.emit(J.prefix(T.thread_args()),W.Call{T.diagnose(),3n,C.code(),W.End{}})

def inner() -> W.Code:
  J.emit(J.prefix(T.thread_check()),args())

def more() -> W.Code:
  J.emit(J.prefix(T.thread_target()),W.Block{inner(),T.thread_return()})

def clean(+e: Exit,d: Nat) -> {F.path(W.leave(exit(e,d))) == W.leave(exit(e,d)) : W.Flow}:
  match e d:
    case Back{ls} 0n: {==}
    case Back{ls} 1n+n: {==}
    case Missing{} _: {==}

def done(+e: Exit,+m: Nat) -> {A.run(W.End{},final(e),m) == final(e) : W.Flow}:
  match e:
    case Back{ls}: {==}
    case Missing{}: {==}

def full(+ls: W.Locals,+m: Nat,+e: Exit,+g: W.Flow,
         guard: {A.run(T.thread_guard(),A.begin(ls),m) == g : W.Flow},
         normal: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
         next: {A.run(more(),W.leave(g),m) == exit(e,0n) : W.Flow}) ->
  {A.run(T.thread_code(),A.begin(ls),m) == final(e) : W.Flow}:
  +s : W.State = W.Plain{W.Saved{}}
  %H.split() : {A.run(_,A.begin(ls),m) == final(e) : W.Flow}
  E.block(W.Block{T.thread_guard(),more()},W.End{},ls,s,exit(e,0n),final(e),m,
    E.block(T.thread_guard(),more(),ls,s,g,exit(e,0n),m,guard,normal,next),clean(e,0n),done(e,m))

def skip(+e: Exit,+m: Nat) -> {A.run(more(),W.leave(exit(e,1n)),m) == exit(e,0n) : W.Flow}:
  match e:
    case Back{ls}: {==}
    case Missing{}: {==}

def early(+ls: W.Locals,+m: Nat,+e: Exit,
          guard: {A.run(T.thread_guard(),A.begin(ls),m) == exit(e,1n) : W.Flow}) ->
  {A.run(T.thread_code(),A.begin(ls),m) == final(e) : W.Flow}:
  full(ls,m,e,exit(e,1n),guard,clean(e,1n),skip(e,m))

def leave(+e: Exit,+m: Nat) -> {A.run(T.thread_return(),final(e),m) == exit(e,0n) : W.Flow}:
  match e:
    case Back{ls}: {==}
    case Missing{}: {==}

def short(+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,bad: {H.inside(xs,i) == False{} : Bool}) ->
  {H.bounded(xs,i,f) == W.Trap{} : W.Flow}:
  %Equal.sym(Bool,H.inside(xs,i),False{},bad) :
    {Bool.pick(W.Flow,Nat.is_ge(i,S.rows(xs)),W.Trap{},Bool.pick(W.Flow,_,f,W.Trap{})) == W.Trap{} : W.Flow}
  P.trapped(Nat.is_ge(i,S.rows(xs)),f)

def agrees(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,j: Nat,ls: W.Locals,m: Nat,+e: Exit) -> Type:
  {G.eval(Q.tree(),Q.inputs(xs,ys,i,j),S.Exact{}) == value(e) : S.Value} &
  {A.run(T.thread_code(),A.begin(ls),m) == final(e) : W.Flow}

def both(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat,+e: Exit,
         source: {H.result(xs,ys,i,j) == value(e) : S.Value},
         machine: {A.run(T.thread_code(),A.begin(ls),m) == final(e) : W.Flow}) ->
  agrees(xs,ys,i,j,ls,m,e):
  (Equal.trans(S.Value,G.eval(Q.tree(),Q.inputs(xs,ys,i,j),S.Exact{}),H.result(xs,ys,i,j),value(e),
     H.projected(xs,ys,i,j),source),machine)

# The sign check precedes the first table access.
def negative(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
             +neg: {H.negative(j) == True{} : Bool}) ->
  agrees(H.rows(ns),H.rows(ss),i,j,H.inputs(c,ns,ss,i,j,q),m,Back{H.inputs(c,ns,ss,i,j,q)}):
  +xs = H.rows(ns)
  +ys = H.rows(ss)
  +ls = H.inputs(c,ns,ss,i,j,q)
  both(xs,ys,i,j,ls,m,Back{ls},
    %Equal.sym(Bool,H.negative(j),True{},neg) :
      {H.first(_,H.read(ys,j,5n),H.forward(xs,i,H.read(ys,j,2n))) == S.bit(True{}) : S.Value}
    {==},
    early(ls,m,Back{ls},
      %neg : {A.run(T.thread_guard(),A.begin(ls),m) == H.gate(ls,ss,j,_,H.clear(ys,j)) : W.Flow}
      H.guarded(c,ns,ss,i,j,q,m)))

def missing_symbol(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
                   +pos: {H.negative(j) == False{} : Bool},+bad: {H.inside(H.rows(ss),j) == False{} : Bool}) ->
  agrees(H.rows(ns),H.rows(ss),i,j,H.inputs(c,ns,ss,i,j,q),m,Missing{}):
  +xs = H.rows(ns)
  +ys = H.rows(ss)
  +ls = H.inputs(c,ns,ss,i,j,q)
  +test = H.clear(ys,j)
  +read = H.loaded(ss,ls)
  +f = Bool.pick(W.Flow,Bool.not(test),H.jump(read,0n),H.jump(read,1n))
  +rest = H.forward(xs,i,H.read(ys,j,2n))
  both(xs,ys,i,j,ls,m,Missing{},
    %Equal.sym(Bool,H.negative(j),False{},pos) : {H.first(_,H.read(ys,j,5n),rest) == S.Fault{} : S.Value}
    %Equal.sym(Bool,H.inside(ys,j),False{},bad) :
      {H.first(False{},S.within(_,S.word(H.field(ys,j,5n))),rest) == S.Fault{} : S.Value}
    {==},
    early(ls,m,Missing{},
      %short(ys,j,f,bad) : {A.run(T.thread_guard(),A.begin(ls),m) == _ : W.Flow}
      %pos : {A.run(T.thread_guard(),A.begin(ls),m) == H.gate(ls,ss,j,_,test) : W.Flow}
      H.guarded(c,ns,ss,i,j,q,m)))

# With an in-range symbol both reads of its row are available.
def decide(xs: List<&2,List<&2,Nat>>,i: Nat,n: Nat,clear: Bool) -> S.Value:
  S.choose(S.bit(clear),S.bit(True{}),H.selected(xs,i,S.word(n)))

def symbol(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
           pos: {H.negative(j) == False{} : Bool},+ok: {H.inside(ys,j) == True{} : Bool}) ->
  {H.result(xs,ys,i,j) == decide(xs,i,H.target(ys,j),H.clear(ys,j)) : S.Value}:
  +dest = H.target(ys,j)
  +result = decide(xs,i,dest,H.clear(ys,j))
  +rest = H.forward(xs,i,H.read(ys,j,2n))
  %Equal.sym(Bool,H.negative(j),False{},pos) : {H.first(_,H.read(ys,j,5n),rest) == result : S.Value}
  %Equal.sym(Bool,H.inside(ys,j),True{},ok) :
    {H.first(False{},S.within(_,S.word(H.field(ys,j,5n))),rest) == result : S.Value}
  %Equal.sym(Bool,H.inside(ys,j),True{},ok) :
    {S.choose(S.bit(H.clear(ys,j)),S.bit(True{}),H.forward(xs,i,S.within(_,S.word(dest)))) == result : S.Value}
  {==}

def loaded(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
           pos: {H.negative(j) == False{} : Bool},ok: {H.inside(H.rows(ss),j) == True{} : Bool}) ->
  {A.run(T.thread_guard(),A.begin(H.inputs(c,ns,ss,i,j,q)),m) ==
   Bool.pick(W.Flow,Bool.not(H.clear(H.rows(ss),j)),H.jump(H.loaded(ss,H.inputs(c,ns,ss,i,j,q)),0n),
     H.jump(H.loaded(ss,H.inputs(c,ns,ss,i,j,q)),1n)) : W.Flow}:
  +ls = H.inputs(c,ns,ss,i,j,q)
  +read = H.loaded(ss,ls)
  +ys = H.rows(ss)
  +test = H.clear(ys,j)
  +f = Bool.pick(W.Flow,Bool.not(test),H.jump(read,0n),H.jump(read,1n))
  %H.safe(ys,j,f,ok) : {A.run(T.thread_guard(),A.begin(ls),m) == _ : W.Flow}
  %pos : {A.run(T.thread_guard(),A.begin(ls),m) == H.gate(ls,ss,j,_,test) : W.Flow}
  H.guarded(c,ns,ss,i,j,q,m)

def ordinary(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
             +pos: {H.negative(j) == False{} : Bool},+ok: {H.inside(H.rows(ss),j) == True{} : Bool},
             +clear: {H.clear(H.rows(ss),j) == True{} : Bool}) ->
  agrees(H.rows(ns),H.rows(ss),i,j,H.inputs(c,ns,ss,i,j,q),m,Back{H.loaded(ss,H.inputs(c,ns,ss,i,j,q))}):
  +xs = H.rows(ns)
  +ys = H.rows(ss)
  +ls = H.inputs(c,ns,ss,i,j,q)
  +read = H.loaded(ss,ls)
  both(xs,ys,i,j,ls,m,Back{read},
    %clear : {H.result(xs,ys,i,j) == decide(xs,i,H.target(ys,j),_) : S.Value}
    symbol(xs,ys,i,j,pos,ok),
    early(ls,m,Back{read},
      %clear : {A.run(T.thread_guard(),A.begin(ls),m) == Bool.pick(W.Flow,Bool.not(_),H.jump(read,0n),H.jump(read,1n)) : W.Flow}
      loaded(c,ns,ss,i,j,q,m,pos,ok)))

def function(+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Data:
  +Sigma<{H.negative(j) == False{} : Bool}, _ =>
    +Sigma<{H.inside(ys,j) == True{} : Bool}, _ => {H.clear(ys,j) == False{} : Bool}>>

def saved(+ss: H.Table,j: Nat,ls: W.Locals) -> W.Locals:
  H.saved(ss,j,H.loaded(ss,ls))

def later(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,+e: Exit,
          f: function(H.rows(ss),j),
          source: {H.selected(H.rows(ns),i,S.word(H.target(H.rows(ss),j))) == value(e) : S.Value},
          selected: {A.run(inner(),A.begin(saved(ss,j,H.inputs(c,ns,ss,i,j,q))),m) == exit(e,0n) : W.Flow}) ->
  agrees(H.rows(ns),H.rows(ss),i,j,H.inputs(c,ns,ss,i,j,q),m,e):
  (+pos,+ok,+yes) = f
  +xs = H.rows(ns)
  +ys = H.rows(ss)
  +n = H.target(ys,j)
  +ls = H.inputs(c,ns,ss,i,j,q)
  +read = H.loaded(ss,ls)
  +s = saved(ss,j,ls)
  +out = exit(e,0n)
  both(xs,ys,i,j,ls,m,e,
    %Equal.sym(S.Value,H.result(xs,ys,i,j),decide(xs,i,n,H.clear(ys,j)),symbol(xs,ys,i,j,pos,ok)) :
      {_ == value(e) : S.Value}
    %Equal.sym(Bool,H.clear(ys,j),False{},yes) : {decide(xs,i,n,_) == value(e) : S.Value}
    source,
    full(ls,m,e,H.jump(read,0n),
      %yes : {A.run(T.thread_guard(),A.begin(ls),m) == Bool.pick(W.Flow,Bool.not(_),H.jump(read,0n),H.jump(read,1n)) : W.Flow}
      loaded(c,ns,ss,i,j,q,m,pos,ok),{==},
      E.sequence(J.prefix(T.thread_target()),W.Block{inner(),T.thread_return()},A.begin(read),A.begin(s),out,m,
        %H.safe(ys,j,A.begin(s),ok) : {A.run(T.thread_target(),A.begin(read),m) == _ : W.Flow}
        H.found(c,ns,ss,i,j,q,m),
        E.block(inner(),T.thread_return(),s,W.Plain{W.Saved{}},out,out,m,selected,clean(e,0n),leave(e,m)))))

# A negative symbol target or a missing F_THREAD flag skips both
# the call node load and the linked reporting code.
def ignored(+e: Exit,+m: Nat) -> {A.run(args(),exit(e,0n),m) == exit(e,0n) : W.Flow}:
  match e:
    case Back{ls}: {==}
    case Missing{}: {==}

def stop(+ls: W.Locals,+e: Exit,+m: Nat,checked: {A.run(T.thread_check(),A.begin(ls),m) == exit(e,0n) : W.Flow}) ->
  {A.run(inner(),A.begin(ls),m) == exit(e,0n) : W.Flow}:
  E.sequence(J.prefix(T.thread_check()),args(),A.begin(ls),exit(e,0n),exit(e,0n),m,checked,ignored(e,m))

def unresolved(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
               f: function(H.rows(ss),j),+neg: {H.present(H.target(H.rows(ss),j)) == False{} : Bool}) ->
  agrees(H.rows(ns),H.rows(ss),i,j,H.inputs(c,ns,ss,i,j,q),m,Back{saved(ss,j,H.inputs(c,ns,ss,i,j,q))}):
  +xs = H.rows(ns)
  +n = H.target(H.rows(ss),j)
  +ls = saved(ss,j,H.inputs(c,ns,ss,i,j,q))
  later(c,ns,ss,i,j,q,m,Back{ls},f,
    %Equal.sym(Bool,H.present(n),False{},neg) :
      {H.second(_,H.read(xs,n,1n),H.read(xs,i,3n)) == S.bit(True{}) : S.Value}
    {==},
    stop(ls,Back{ls},m,
      %neg : {A.run(T.thread_check(),A.begin(ls),m) == H.branch(ls,ns,n,_,H.thread(xs,n)) : W.Flow}
      H.verified(c,ns,ss,i,j,q,m)))

def missing_definition(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
                       f: function(H.rows(ss),j),+pos: {H.present(H.target(H.rows(ss),j)) == True{} : Bool},
                       +bad: {H.inside(H.rows(ns),H.target(H.rows(ss),j)) == False{} : Bool}) ->
  agrees(H.rows(ns),H.rows(ss),i,j,H.inputs(c,ns,ss,i,j,q),m,Missing{}):
  +xs = H.rows(ns)
  +n = H.target(H.rows(ss),j)
  +ls = saved(ss,j,H.inputs(c,ns,ss,i,j,q))
  +read = H.seen(ns,ls)
  +hit = H.thread(xs,n)
  +g = Bool.pick(W.Flow,Bool.not(hit),H.jump(read,0n),A.begin(read))
  later(c,ns,ss,i,j,q,m,Missing{},f,
    %Equal.sym(Bool,H.present(n),True{},pos) :
      {H.second(_,H.read(xs,n,1n),H.read(xs,i,3n)) == S.Fault{} : S.Value}
    %Equal.sym(Bool,H.inside(xs,n),False{},bad) :
      {H.second(True{},S.within(_,S.word(H.field(xs,n,1n))),H.read(xs,i,3n)) == S.Fault{} : S.Value}
    {==},
    stop(ls,Missing{},m,
      %short(xs,n,g,bad) : {A.run(T.thread_check(),A.begin(ls),m) == _ : W.Flow}
      %pos : {A.run(T.thread_check(),A.begin(ls),m) == H.branch(ls,ns,n,_,hit) : W.Flow}
      H.verified(c,ns,ss,i,j,q,m)))

def outcome(xs: List<&2,List<&2,Nat>>,i: Nat,thread: Bool) -> S.Value:
  S.choose(S.bit(thread),H.pack(H.read(xs,i,3n)),S.bit(True{}))

def flags(+xs: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,
          pos: {H.present(n) == True{} : Bool},ok: {H.inside(xs,n) == True{} : Bool}) ->
  {H.selected(xs,i,S.word(n)) == outcome(xs,i,H.thread(xs,n)) : S.Value}:
  +out = outcome(xs,i,H.thread(xs,n))
  %Equal.sym(Bool,H.present(n),True{},pos) : {H.second(_,H.read(xs,n,1n),H.read(xs,i,3n)) == out : S.Value}
  %Equal.sym(Bool,H.inside(xs,n),True{},ok) :
    {H.second(True{},S.within(_,S.word(H.field(xs,n,1n))),H.read(xs,i,3n)) == out : S.Value}
  {==}

def tested(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
           pos: {H.present(H.target(H.rows(ss),j)) == True{} : Bool},
           ok: {H.inside(H.rows(ns),H.target(H.rows(ss),j)) == True{} : Bool}) ->
  {A.run(T.thread_check(),A.begin(saved(ss,j,H.inputs(c,ns,ss,i,j,q))),m) ==
   Bool.pick(W.Flow,Bool.not(H.thread(H.rows(ns),H.target(H.rows(ss),j))),
     H.jump(H.seen(ns,saved(ss,j,H.inputs(c,ns,ss,i,j,q))),0n),A.begin(H.seen(ns,saved(ss,j,H.inputs(c,ns,ss,i,j,q))))) : W.Flow}:
  +xs = H.rows(ns)
  +n = H.target(H.rows(ss),j)
  +ls = saved(ss,j,H.inputs(c,ns,ss,i,j,q))
  +read = H.seen(ns,ls)
  +hit = H.thread(xs,n)
  +g = Bool.pick(W.Flow,Bool.not(hit),H.jump(read,0n),A.begin(read))
  %H.safe(xs,n,g,ok) : {A.run(T.thread_check(),A.begin(ls),m) == _ : W.Flow}
  %pos : {A.run(T.thread_check(),A.begin(ls),m) == H.branch(ls,ns,n,_,hit) : W.Flow}
  H.verified(c,ns,ss,i,j,q,m)

def unmarked(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
             f: function(H.rows(ss),j),+pos: {H.present(H.target(H.rows(ss),j)) == True{} : Bool},
             +ok: {H.inside(H.rows(ns),H.target(H.rows(ss),j)) == True{} : Bool},
             +clear: {H.thread(H.rows(ns),H.target(H.rows(ss),j)) == False{} : Bool}) ->
  agrees(H.rows(ns),H.rows(ss),i,j,H.inputs(c,ns,ss,i,j,q),m,Back{H.seen(ns,saved(ss,j,H.inputs(c,ns,ss,i,j,q)))}):
  +xs = H.rows(ns)
  +n = H.target(H.rows(ss),j)
  +ls = saved(ss,j,H.inputs(c,ns,ss,i,j,q))
  +read = H.seen(ns,ls)
  later(c,ns,ss,i,j,q,m,Back{read},f,
    %clear : {H.selected(xs,i,S.word(n)) == outcome(xs,i,_) : S.Value}
    flags(xs,i,n,pos,ok),
    stop(ls,Back{read},m,
      %clear : {A.run(T.thread_check(),A.begin(ls),m) == Bool.pick(W.Flow,Bool.not(_),H.jump(read,0n),A.begin(read)) : W.Flow}
      tested(c,ns,ss,i,j,q,m,pos,ok)))

# A thread definition was found, but the call node is missing.
# The failing token load must prevent entry into diagnose.
def missing_call(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
                 f: function(H.rows(ss),j),+pos: {H.present(H.target(H.rows(ss),j)) == True{} : Bool},
                 +ok: {H.inside(H.rows(ns),H.target(H.rows(ss),j)) == True{} : Bool},
                 +set: {H.thread(H.rows(ns),H.target(H.rows(ss),j)) == True{} : Bool},
                 +bad: {H.inside(H.rows(ns),i) == False{} : Bool}) ->
  agrees(H.rows(ns),H.rows(ss),i,j,H.inputs(c,ns,ss,i,j,q),m,Missing{}):
  +xs = H.rows(ns)
  +n = H.target(H.rows(ss),j)
  +ls = saved(ss,j,H.inputs(c,ns,ss,i,j,q))
  +read = H.seen(ns,ls)
  +send : W.Flow = W.Run{H.tested(ns,read),H.request(c,ns,ss,i,q),W.Plain{W.Saved{}}}
  later(c,ns,ss,i,j,q,m,Missing{},f,
    %Equal.sym(S.Value,H.selected(xs,i,S.word(n)),outcome(xs,i,H.thread(xs,n)),flags(xs,i,n,pos,ok)) :
      {_ == S.Fault{} : S.Value}
    %Equal.sym(Bool,H.thread(xs,n),True{},set) : {outcome(xs,i,_) == S.Fault{} : S.Value}
    %Equal.sym(Bool,H.inside(xs,i),False{},bad) :
      {H.pack(S.within(_,S.word(H.field(xs,i,3n)))) == S.Fault{} : S.Value}
    {==},
    E.sequence(J.prefix(T.thread_check()),args(),A.begin(ls),A.begin(read),W.Trap{},m,
      %set : {A.run(T.thread_check(),A.begin(ls),m) == Bool.pick(W.Flow,Bool.not(_),H.jump(read,0n),A.begin(read)) : W.Flow}
      tested(c,ns,ss,i,j,q,m,pos,ok),
      E.sequence(J.prefix(T.thread_args()),W.Call{T.diagnose(),3n,C.code(),W.End{}},A.begin(read),W.Trap{},W.Trap{},m,
        %short(xs,i,send,bad) : {A.run(T.thread_args(),A.begin(read),m) == _ : W.Flow}
        H.sent(c,ns,ss,i,j,q,m),{==})))
