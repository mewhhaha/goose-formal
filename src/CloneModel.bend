import Base
import ./CloneModelBranch.bend as A
import ./CloneModelVisit.bend as V
import ./CloneRule.bend as R
import ./CloneSourceQuery.bend as Q
import ./CloneStable.bend as F
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as I
import ./LayoutSchedule.bend as L
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as H

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.callee1(A.receiver(xs,ys),S.word(i)) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  I.raw_model(xs,ys,i,M.callee1(A.receiver(xs,ys),S.word(i)),{==})

def pass(v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r => S.bind(S.first(x),+a => S.apply(~S.pair,a,r))))

def passed(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) ->
  {pass(X.value(xs,r)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,ys}: {==}

def loop_at(s: S.Schedule,g: V.Group,r: S.Value,first: S.Value,d: Nat,k: Nat) -> S.Value:
  S.bind(first,+j => pass(M.query0(s,V.tag(g),r,j,S.word(d),S.bit(False{}),k,2n,1n)))

def loop(s: S.Schedule,g: V.Group,r: S.Value,first: S.Value,d: Nat) -> S.Value:
  loop_at(s,g,r,first,d,18n)

def branch_at(+sub: S.Schedule,+tail: S.Schedule,+i: Nat,+d: Nat,+k: Nat,+r: S.Value,+v: S.Value) -> S.Value:
  +s : S.Schedule = S.Visit{sub,tail}
  +head = A.column(r,4n,A.column(r,5n,v,3n),4n)
  +child = M.query0(sub,1n,r,A.column(r,5n,v,1n),V.increase(d),S.bit(False{}),k,2n,1n)
  A.branch(r,v,M.callee3(r,S.word(i)),child,loop_at(s,V.Structs{},r,head,d,k),
    loop_at(s,V.Enums{},r,head,d,k),loop_at(s,V.Tuples{},r,A.column(r,5n,v,4n),d,k))

def branch(sub: S.Schedule,tail: S.Schedule,i: Nat,d: Nat,r: S.Value,v: S.Value) -> S.Value:
  branch_at(sub,tail,i,d,18n,r,v)

def entered(+s: S.Schedule,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+d: Nat,ih: V.Walk(s,xs)) ->
  {loop(s,g,A.receiver(xs,ys),S.word(j),d) == X.value(xs,V.reply(s,g,xs,ys,j,d)) : S.Value}:
  +r = V.reply(s,g,xs,ys,j,d)
  %Equal.sym(S.Value,V.walk(s,g,xs,ys,j,d),X.value(xs,r),ih(g,ys,j,d)) :
    {pass(_) == X.value(xs,r) : S.Value}
  passed(xs,r)

def declared(+sub: S.Schedule,+tail: S.Schedule,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +ok: Bool,+j: Nat,+d: Nat,ih: V.Walk(S.Visit{sub,tail},xs)) ->
  {loop(S.Visit{sub,tail},g,A.receiver(xs,ys),S.within(ok,S.word(j)),d) ==
   X.value(xs,R.run(S.Visit{sub,tail},S.Exact{},V.tag(g),xs,ys,
     Bool.pick(D.Cursor,ok,D.At{V.index(g,j)},D.Outside{}),d)) : S.Value}:
  match ok:
    case True{}: entered(S.Visit{sub,tail},g,xs,ys,j,d,ih)
    case False{}: {==}

def selected(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +i: Nat,+d: Nat,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             outside: {X.outside(i,ys) == False{} : Bool},
             valid: {L.valid(sub,True{}) == True{} : Bool},child: V.Call(sub,xs),
             structs: V.Walk(S.Visit{sub,tail},xs),enums: V.Walk(S.Visit{sub,tail},xs),
             tuples: V.Walk(S.Visit{sub,tail},xs)) ->
  {branch(sub,tail,i,d,A.receiver(xs,ys),S.word(i)) ==
   X.value(xs,A.choose(sub,tail,S.Exact{},xs,ys,i,d)) : S.Value}:
  +s : S.Schedule = S.Visit{sub,tail}
  +r = A.receiver(xs,ys)
  +row = S.row_at(ys,i)
  +key = S.cell(row,1n)
  +first = S.cell(row,4n)
  +decl = S.cell(row,3n)
  +head = A.column(r,4n,S.word(decl),4n)
  +a = loop(s,V.Structs{},r,head,d)
  +b = loop(s,V.Enums{},r,head,d)
  +c = loop(s,V.Tuples{},r,S.word(first),d)
  +ok = Nat.is_lt(decl,S.rows(xs))
  +j = S.cell(S.row_at(xs,decl),4n)
  +v = V.call(sub,xs,ys,S.word(key),V.increase(d))
  +own = M.callee3(r,S.word(i))
  +goal = X.value(xs,A.choose(sub,tail,S.Exact{},xs,ys,i,d))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {A.branch(r,S.word(i),own,V.call(sub,xs,ys,S.within(_,S.word(key)),V.increase(d)),
      loop(s,V.Structs{},r,A.column(r,4n,S.within(_,S.word(decl)),4n),d),
      loop(s,V.Enums{},r,A.column(r,4n,S.within(_,S.word(decl)),4n),d),
      loop(s,V.Tuples{},r,S.within(_,S.word(first)),d)) == goal : S.Value}
  A.agree(sub,tail,S.Exact{},xs,ys,i,d,own,v,a,b,c,inside,
    arr => A.owned(xs,ys,i,inside,outside,arr),
    arr => no => V.child(sub,xs,ys,key,d,valid,child),
    tag => yes => declared(sub,tail,V.Structs{},xs,ys,ok,j,d,structs),
    tag => yes => declared(sub,tail,V.Enums{},xs,ys,ok,j,d,enums),
    tag => entered(s,V.Tuples{},xs,ys,first,d,tuples))

def kept(+i: Nat,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         same: {S.rows(zs) == S.rows(ys) : Nat},outside: {X.outside(i,ys) == False{} : Bool}) ->
  {X.outside(i,zs) == False{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),same) :
    {Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))) == False{} : Bool}
  outside

def good(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+d: Nat,valid: {L.valid(sub,True{}) == True{} : Bool},child: V.Call(sub,xs),
         structs: V.Walk(S.Visit{sub,tail},xs),enums: V.Walk(S.Visit{sub,tail},xs),
         tuples: V.Walk(S.Visit{sub,tail},xs)) ->
  Q.Good(sub,tail,S.Exact{},xs,ys,i,d,+pair => +r => +at => branch(sub,tail,i,d,r,at)):
  +zs => outside => inside => reached => open =>
    +len = F.image(S.Exact{},xs,ys,i,zs,False{},reached,H.Count{},{==})
    selected(sub,tail,xs,zs,i,d,
      %Equal.sym(Nat,S.rows(zs),S.rows(ys),len) : {Nat.is_lt(i,_) == True{} : Bool} inside,
      kept(i,ys,zs,len,outside),valid,child,structs,enums,tuples)

# The extractor lifts the checked u32 call arguments before specializing
# this entry. Compare the two treatments of the memo shift symbolically.
def start(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,k: Nat) -> S.Value:
  M.query0(S.Query{S.Visit{sub,tail}},1n,A.receiver(xs,ys),S.word(i),S.word(d),S.bit(False{}),k,2n,1n)

def aligned(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,+k: Nat) ->
  {start(sub,tail,xs,ys,i,d,k) ==
   Q.run_at(False{},S.Exact{},xs,ys,i,d,k,M.callee1(A.receiver(xs,ys),S.word(i)),
     +pair => +r => +at => branch_at(sub,tail,i,d,k,r,at)) : S.Value}:
  {==}

# With an abstract shift, the comparison above never has to expand
# either implementation of a concrete memo mask. Transport its checked
# value only after the two entry paths have the same shape.
def transport(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
              +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+k: Nat,+v: S.Value,+goal: S.Value,
              shift: {k == 18n : Nat},
              done: {Q.run(check,p,xs,ys,i,d,v,+pair => +r => +at => branch(sub,tail,i,d,r,at)) == goal : S.Value}) ->
  {Q.run_at(check,p,xs,ys,i,d,k,v,+pair => +r => +at => branch_at(sub,tail,i,d,k,r,at)) == goal : S.Value}:
  %Equal.sym(Nat,k,18n,shift) :
    {Q.run_at(check,p,xs,ys,i,d,_,v,+pair => +r => +at => branch_at(sub,tail,i,d,_,r,at)) == goal : S.Value}
  done

def route(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+k: Nat,+v: S.Value,+out: S.Value,
          shift: {k == 18n : Nat},same: {v == X.result(p,xs,ys,i) : S.Value},
          aligned: {out == Q.run_at(False{},p,xs,ys,i,d,k,v,+pair => +r => +at => branch_at(sub,tail,i,d,k,r,at)) : S.Value},
          ok: Q.Good(sub,tail,p,xs,ys,i,d,+pair => +r => +at => branch(sub,tail,i,d,r,at))) ->
  {out == X.value(xs,R.run(S.Query{S.Visit{sub,tail}},p,1n,xs,ys,D.At{i},d)) : S.Value}:
  +goal = X.value(xs,R.run(S.Query{S.Visit{sub,tail}},p,1n,xs,ys,D.At{i},d))
  Equal.trans(S.Value,out,Q.run_at(False{},p,xs,ys,i,d,k,v,+pair => +r => +at => branch_at(sub,tail,i,d,k,r,at)),goal,
    aligned,transport(False{},sub,tail,p,xs,ys,i,d,k,v,goal,shift,
      Q.normal(sub,tail,p,xs,ys,i,d,v,+pair => +r => +at => branch(sub,tail,i,d,r,at),same,ok)))

def verify(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+k: Nat,shift: {k == 18n : Nat},valid: {L.valid(sub,True{}) == True{} : Bool},
           child: V.Call(sub,xs),structs: V.Walk(S.Visit{sub,tail},xs),enums: V.Walk(S.Visit{sub,tail},xs),
           tuples: V.Walk(S.Visit{sub,tail},xs)) ->
  {start(sub,tail,xs,ys,i,d,k) == X.value(xs,V.answer(S.Query{S.Visit{sub,tail}},xs,ys,i,d)) : S.Value}:
  +v = M.callee1(A.receiver(xs,ys),S.word(i))
  route(sub,tail,S.Exact{},xs,ys,i,d,k,v,start(sub,tail,xs,ys,i,d,k),
    shift,image(xs,ys,i),aligned(sub,tail,xs,ys,i,d,k),
    good(sub,tail,xs,ys,i,d,valid,child,structs,enums,tuples))

def mapped(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+k: Nat,+s: S.Schedule,shift: {k == 18n : Nat},
           plan: {s == S.Query{S.Visit{sub,tail}} : S.Schedule},
           valid: {L.valid(sub,True{}) == True{} : Bool},child: V.Call(sub,xs),
           structs: V.Walk(S.Visit{sub,tail},xs),enums: V.Walk(S.Visit{sub,tail},xs),
           tuples: V.Walk(S.Visit{sub,tail},xs)) ->
  {M.query0(s,1n,A.receiver(xs,ys),S.word(i),S.word(d),S.bit(False{}),k,2n,1n) ==
   X.value(xs,V.answer(s,xs,ys,i,d)) : S.Value}:
  %Equal.sym(S.Schedule,s,S.Query{S.Visit{sub,tail}},plan) :
    {M.query0(_,1n,A.receiver(xs,ys),S.word(i),S.word(d),S.bit(False{}),k,2n,1n) ==
     X.value(xs,V.answer(_,xs,ys,i,d)) : S.Value}
  verify(sub,tail,xs,ys,i,d,k,shift,valid,child,structs,enums,tuples)

def simulate(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+s: S.Schedule,
             plan: {s == S.Query{S.Visit{sub,tail}} : S.Schedule},
             valid: {L.valid(sub,True{}) == True{} : Bool},child: V.Call(sub,xs),
             structs: V.Walk(S.Visit{sub,tail},xs),enums: V.Walk(S.Visit{sub,tail},xs),
             tuples: V.Walk(S.Visit{sub,tail},xs)) ->
  V.Goal(True{},s,xs):
  +ys => +i => +d =>
    mapped(sub,tail,xs,ys,i,d,18n,s,{==},plan,valid,child,structs,enums,tuples)

# Query and field schedules alternate. A direct child takes the same
# smaller query subtree as the first field. A sibling retains depth.
def induction(+s: S.Schedule,+query: Bool,+xs: List<&2,List<&2,Nat>>,
              +valid: {L.valid(s,query) == True{} : Bool}) -> V.Goal(query,s,xs):
  match s query:
    case S.NoChild{} True{}: +ys => +i => +d => {==}
    case S.Exhausted{} False{}: +g => +ys => +j => +d => {==}
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +child = L.head(a,b,L.both(a,b,valid))
      simulate(sub,tail,xs,S.Query{S.Visit{sub,tail}},{==},child,induction(sub,True{},xs,child),
        induction(S.Visit{sub,tail},False{},xs,valid),
        induction(S.Visit{sub,tail},False{},xs,valid),
        induction(S.Visit{sub,tail},False{},xs,valid))
    case S.Query{S.NoChild{}} True{}: +ys => +i => +d => {==}
    case S.Query{S.Exhausted{}} True{}: +ys => +i => +d => {==}
    case S.Query{S.Query{t}} True{}: +ys => +i => +d => {==}
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +child = L.head(a,b,L.both(a,b,valid))
      V.simulate(sub,tail,xs,child,induction(sub,True{},xs,child),induction(tail,False{},xs,L.tail(a,b,L.both(a,b,valid))))
    case S.NoChild{} False{}: L.absurd(V.Goal(False{},S.NoChild{},xs),L.impossible(valid))
    case S.Exhausted{} True{}: L.absurd(V.Goal(True{},S.Exhausted{},xs),L.impossible(valid))
    case S.Query{fields} False{}: L.absurd(V.Goal(False{},S.Query{fields},xs),L.impossible(valid))
    case S.Visit{sub,tail} True{}: L.absurd(V.Goal(True{},S.Visit{sub,tail},xs),L.impossible(valid))

# The generated table visit count includes its final test. Only the
# additional type rank in clone_budget uses the unadjusted table length.
def schedule(+n: Nat,+links: Nat) ->
  {S.schedule(S.clone_budget(Nat.sub(1n+n,1n)),links) == S.schedule(S.clone_budget(n),links) : S.Schedule}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def entry(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,same: {s == t : S.Schedule},valid: {L.valid(t,True{}) == True{} : Bool}) ->
  {V.call(s,xs,ys,S.word(i),S.word(d)) == X.value(xs,V.answer(t,xs,ys,i,d)) : S.Value}:
  %Equal.sym(S.Schedule,s,t,same) :
    {V.call(_,xs,ys,S.word(i),S.word(d)) == X.value(xs,V.answer(t,xs,ys,i,d)) : S.Value}
  induction(t,True{},xs,valid)(ys,i,d)

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat) ->
  {M.run(xs,ys,i,d) == R.result(S.Exact{},xs,ys,S.bits64(i),S.bits64(d)) : S.Value}:
  +n = S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  entry(S.schedule(S.clone_budget(Nat.sub(1n+n,1n)),links),R.plan(xs,ys),xs,ys,S.bits64(i),S.bits64(d),
    schedule(n,links),L.schedule(S.clone_budget(n),links))
