import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./EffectSpec.bend as E
import ./EffectTotal.bend as F
import ./IntervalTotal.bend as T
import ./DownBound.bend as B
import ./DeferSpec.bend as Q
import ./DeferModel.bend as V

# Each half of the entry condition is a walk that visits the same rows as
# one loop of the function. Under it every read and subtraction succeeds.
def part(t: G.Expr, k: Nat) -> G.Expr:
  match t:
    case G.Let{s,init,G.Walk{r,u,v,test,stop,found,step,finish}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def half(t: G.Expr, second: Bool) -> G.Expr:
  match t:
    case G.Binary{op,x,y}: Bool.pick(G.Expr,second,y,x)
    case _: G.Abort{}

def loop(second: Bool, n: Nat) -> G.Expr:
  +t = half(Requires.entry(),second)
  G.walk(n,2n,part(t,0n),part(t,1n),part(t,2n),part(t,3n),part(t,4n))

def read(t: S.Value, v: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,t,S.apply(~S.pair,v,S.word(k)))

# The first half, over the loop stack.
def lower(+v0: S.Value, +v1: S.Value, +v: S.Value, rest: S.Value) -> S.Value:
  +t = S.member(v1,54n)
  S.choose(S.invert(S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},v,S.length(t)),
    S.binary(S.Lt{},S.Exact{},read(t,v,0n),S.length(S.member(v0,4n))))),S.bit(False{}),S.seq(V.down(S.Exact{},v),rest))

def below(k: Nat, +v0: S.Value, +v1: S.Value, +v: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+j:
      S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),lower(v0,v1,v,below(j,v0,v1,V.down(S.Exact{},v))),S.bit(True{}))

# The second half, over the functions from the current one outwards.
def ends(+v0: S.Value, +v: S.Value) -> S.Value:
  +t = S.member(v0,4n)
  S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.widen32(read(t,v,2n)),S.word(43n)),S.binary(S.SignedLt32{},S.Exact{},read(t,v,11n),S.word(0n)))

def next(+v0: S.Value, +v: S.Value) -> S.Value:
  S.choose(ends(v0,v),S.boundary(True{},0n),read(S.member(v0,11n),S.widen32(read(S.member(v0,4n),v,11n)),7n))

def outward(+v0: S.Value, +v: S.Value, rest: S.Value) -> S.Value:
  +t = S.member(v0,4n)
  S.choose(S.invert(S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},v,S.length(t)),
    S.binary(S.Or{},S.Exact{},ends(v0,v),S.binary(S.Lt{},S.Exact{},S.widen32(read(t,v,11n)),S.length(S.member(v0,11n)))))),S.bit(False{}),S.seq(next(v0,v),rest))

def above(k: Nat, +v0: S.Value, +v: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+j: S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),outward(v0,v,above(j,v0,next(v0,v))),S.bit(True{}))

def first(k: Nat, +env: G.Env) -> {G.execute(loop(False{},k),env,S.Exact{}) == below(k,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +v = G.lookup(env,2n)
      %first(j,G.Bind{2n,V.down(S.Exact{},v),env}) : {G.execute(loop(False{},1n+j),env,S.Exact{}) ==
        S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),lower(G.lookup(env,0n),G.lookup(env,1n),v,_),S.bit(True{})) : S.Value}
      {==}

def second(k: Nat, +env: G.Env) -> {G.execute(loop(True{},k),env,S.Exact{}) == above(k,G.lookup(env,0n),G.lookup(env,2n)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +v0 = G.lookup(env,0n)
      +v = G.lookup(env,2n)
      %second(j,G.Bind{2n,next(v0,v),env}) : {G.execute(loop(True{},1n+j),env,S.Exact{}) ==
        S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),outward(v0,v,_),S.bit(True{})) : S.Value}
      {==}

def fault(ok: {S.Fault{} == S.bit(True{}) : S.Value}) -> {False{} == True{} : Bool}:
  %ok : {False{} == F.works(_) : Bool} {==}

def refused(ok: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> {False{} == True{} : Bool}:
  T.truth(False{},ok)

# The step outwards.
def climbed(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +other: Bool, +none: Bool, +there: Bool, +to: Nat, +q: E.Answer(),
            ok: {S.choose(S.invert(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(other),S.bit(none)),S.bit(there))),S.bit(False{}),
              S.seq(S.choose(S.binary(S.Or{},S.Exact{},S.bit(other),S.bit(none)),S.boundary(True{},0n),S.within(there,S.word(to))),
                above(k,V.nodes_of(nodes,symbols),S.choose(S.binary(S.Or{},S.Exact{},S.bit(other),S.bit(none)),S.boundary(True{},0n),S.within(there,S.word(to)))))) == S.bit(True{}) : S.Value},
            go: @h: {above(k,V.nodes_of(nodes,symbols),S.word(to)) == S.bit(True{}) : S.Value} -> F.Settled(q)) ->
  F.Settled(Bool.pick(E.Answer(),Bool.or(other,none),Some{False{}},E.need(there,q))):
  match other none there:
    case True{} _ _: (False{},{==})
    case False{} True{} _: (False{},{==})
    case False{} False{} True{}: go(ok)
    case False{} False{} False{}: T.impossible(F.Settled(None{}),refused(ok))

def reached(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +more: Bool, +here: Bool, +inside: Bool, +kind: Nat, +name: Nat, +q: E.Answer(),
            ok: {S.choose(S.bit(more),S.choose(S.invert(S.binary(S.And{},S.Exact{},S.bit(inside),
                S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(43n)),S.binary(S.SignedLt32{},S.Exact{},S.within(inside,S.word(name)),S.word(0n))),
                  S.binary(S.Lt{},S.Exact{},S.widen32(S.within(inside,S.word(name))),S.word(S.rows(symbols)))))),S.bit(False{}),
              S.seq(S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(43n)),S.binary(S.SignedLt32{},S.Exact{},S.within(inside,S.word(name)),S.word(0n))),
                  S.boundary(True{},0n),read(S.table(symbols),S.widen32(S.within(inside,S.word(name))),7n)),
                above(k,V.nodes_of(nodes,symbols),S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(43n)),S.binary(S.SignedLt32{},S.Exact{},S.within(inside,S.word(name)),S.word(0n))),
                  S.boundary(True{},0n),read(S.table(symbols),S.widen32(S.within(inside,S.word(name))),7n))))),S.bit(True{})) == S.bit(True{}) : S.Value},
            go: @h: {above(k,V.nodes_of(nodes,symbols),S.word(S.cell(S.row_at(symbols,D.wide(name)),7n))) == S.bit(True{}) : S.Value} -> F.Settled(q)) ->
  F.Settled(Bool.pick(E.Answer(),more,Bool.pick(E.Answer(),here,Some{True{}},E.need(inside,Bool.pick(E.Answer(),
    Bool.or(Nat.is_ne(D.wide(kind),43n),Cmp.is_lt(Z.compare32(name,0n))),Some{False{}},E.need(Nat.is_lt(D.wide(name),S.rows(symbols)),q)))),Some{False{}})):
  match more here inside:
    case False{} _ _: (False{},{==})
    case True{} True{} _: (True{},{==})
    case True{} False{} False{}: T.impossible(F.Settled(None{}),refused(ok))
    case True{} False{} True{}:
      climbed(k,nodes,symbols,Nat.is_ne(D.wide(kind),43n),Cmp.is_lt(Z.compare32(name,0n)),Nat.is_lt(D.wide(name),S.rows(symbols)),S.cell(S.row_at(symbols,D.wide(name)),7n),q,ok,go)

def owners(k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +wanted: Nat, +at: Nat,
           ok: {above(k,V.nodes_of(nodes,symbols),S.word(at)) == S.bit(True{}) : S.Value}) -> F.Settled(Q.owners(k,nodes,symbols,wanted,at)):
  match k:
    case 0n: T.impossible(F.Settled(None{}),fault(ok))
    case 1n+ +j:
      +node = S.row_at(nodes,at)
      +name = S.cell(node,11n)
      +to = S.cell(S.row_at(symbols,D.wide(name)),7n)
      reached(j,nodes,symbols,Cmp.is_ge(Z.compare(at,0n)),Nat.is_eq(wanted,at),Nat.is_lt(at,S.rows(nodes)),S.cell(node,2n),name,
        Q.owners(j,nodes,symbols,wanted,to),ok,+h => owners(j,nodes,symbols,wanted,to,h))

# One entry of the loop stack, with the walk outwards settled.
def known(+other: Bool, +a: E.Answer(), +r: E.Answer(), x: F.Settled(a), +b: Bool, +eq: {r == Some{b} : E.Answer()}) ->
  F.Settled(Bool.pick(E.Answer(),other,r,E.either(a,r))):
  F.picked(other,r,E.either(a,r),F.again(r,b,eq),F.joined(a,r,x,F.again(r,b,eq)))

def decided(+other: Bool, +a: E.Answer(), +r: E.Answer(), x: F.Settled(a), y: F.Settled(r)) -> F.Settled(Bool.pick(E.Answer(),other,r,E.either(a,r))):
  (b,eq) = y
  known(other,a,r,x,b,eq)

def lowered(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +there: Bool, +fit: Bool, +prev: Nat, +q: E.Answer(),
            ok: {S.choose(S.invert(S.bit(there)),S.bit(False{}),S.seq(S.within(fit,S.word(prev)),
              below(k,V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),S.within(fit,S.word(prev))))) == S.bit(True{}) : S.Value},
            go: @h: {below(k,V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),S.word(prev)) == S.bit(True{}) : S.Value} -> F.Settled(q)) ->
  F.Settled(E.need(fit,E.need(there,q))):
  match there fit:
    case True{} True{}: go(ok)
    case True{} False{}: T.impossible(F.Settled(None{}),fault(ok))
    case False{} _: T.impossible(F.Settled(E.need(fit,None{})),refused(ok))

def passed(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +more: Bool, +inside: Bool, +node: Nat, +fit: Bool, +prev: Nat, +q: E.Answer(),
           ok: {S.choose(S.bit(more),S.choose(S.invert(S.binary(S.And{},S.Exact{},S.bit(inside),S.binary(S.Lt{},S.Exact{},S.within(inside,S.word(node)),S.word(S.rows(nodes))))),S.bit(False{}),
             S.seq(S.within(fit,S.word(prev)),below(k,V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),S.within(fit,S.word(prev))))),S.bit(True{})) == S.bit(True{}) : S.Value},
           go: @h: {below(k,V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),S.word(prev)) == S.bit(True{}) : S.Value} -> F.Settled(q)) ->
  F.Settled(Bool.pick(E.Answer(),more,E.need(inside,E.need(fit,E.need(Nat.is_lt(node,S.rows(nodes)),q))),Some{False{}})):
  match more inside:
    case False{} _: (False{},{==})
    case True{} False{}: T.impossible(F.Settled(None{}),refused(ok))
    case True{} True{}: lowered(k,nodes,symbols,stack,start,count,Nat.is_lt(node,S.rows(nodes)),fit,prev,q,ok,go)

def tested(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +i: Nat, +to: S.Value) -> S.Value:
  +inside = Nat.is_lt(i,S.rows(stack))
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),S.choose(S.invert(S.binary(S.And{},S.Exact{},S.bit(inside),
    S.binary(S.Lt{},S.Exact{},S.within(inside,S.word(S.cell(S.row_at(stack,i),0n))),S.word(S.rows(nodes))))),S.bit(False{}),
    S.seq(to,below(k,V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),to))),S.bit(True{}))

def entries(k: Nat, +m: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +i: Nat,
            ok: {below(k,V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),S.word(i)) == S.bit(True{}) : S.Value},
            +out: {above(m,V.nodes_of(nodes,symbols),S.word(start)) == S.bit(True{}) : S.Value}) -> F.Settled(Q.entries(k,m,S.Exact{},nodes,symbols,stack,start,i)):
  match k:
    case 0n: T.impossible(F.Settled(None{}),fault(ok))
    case 1n+ +j:
      +row = S.row_at(stack,i)
      +node = S.cell(row,0n)
      +prev = Q.previous(i)
      +own = Q.owners(m,nodes,symbols,S.cell(row,2n),start)
      +rest = Q.entries(j,m,S.Exact{},nodes,symbols,stack,start,prev)
      +other = Nat.is_ne(D.wide(S.cell(S.row_at(nodes,node),2n)),59n)
      opened : {tested(j,nodes,symbols,stack,start,count,i,S.within(Q.steps(S.Exact{},i),S.word(prev))) == S.bit(True{}) : S.Value} =
        %V.lowered(S.Exact{},i) : {tested(j,nodes,symbols,stack,start,count,i,_) == S.bit(True{}) : S.Value} ok
      passed(j,nodes,symbols,stack,start,count,Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(stack)),node,Q.steps(S.Exact{},i),prev,
        Bool.pick(E.Answer(),other,rest,E.either(own,rest)),opened,
        +h => decided(other,own,rest,owners(m,nodes,symbols,S.cell(row,2n),start,out),entries(j,m,nodes,symbols,stack,start,count,prev,h,out)))

# The entry condition as the two walks, each from its own start.
def guard(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat) -> S.Value:
  +v0 = V.nodes_of(nodes,symbols)
  +i = V.down(S.Exact{},S.word(count))
  S.binary(S.And{},S.Exact{},S.seq(i,below(1n+S.rows(stack),v0,V.stack_of(stack,start,count),i)),above(1n+S.rows(nodes),v0,S.word(start)))

def entry(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat) ->
  {G.eval(Requires.entry(),C.inputs(nodes,symbols,stack,start,count),S.Exact{}) == guard(nodes,symbols,stack,start,count) : S.Value}:
  +env = C.inputs(nodes,symbols,stack,start,count)
  +i = V.down(S.Exact{},S.word(count))
  +whole = G.eval(Requires.entry(),env,S.Exact{})
  %first(1n+S.rows(stack),G.Bind{2n,i,env}) : {whole == S.binary(S.And{},S.Exact{},S.seq(i,_),above(1n+S.rows(nodes),V.nodes_of(nodes,symbols),S.word(start))) : S.Value}
  %second(1n+S.rows(nodes),G.Bind{2n,S.word(start),env}) : {whole == S.binary(S.And{},S.Exact{},S.seq(i,G.execute(loop(False{},1n+S.rows(stack)),G.Bind{2n,i,env},S.Exact{})),_) : S.Value}
  {==}

# A walk of the condition is a failed step or a Boolean, so a true
# conjunction has two true halves.
def Settles(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Bit{b}}: Unit
    case _: Empty

def chosen(c: S.Value, +a: S.Value, +b: S.Value, x: Settles(a), y: Settles(b)) -> Settles(S.choose(c,a,b)):
  match c:
    case S.Good{S.Bit{True{}}}: x
    case S.Good{S.Bit{False{}}}: y
    case S.Fault{}: Unit{}
    case S.Good{S.Word{n}}: Unit{}
    case S.Good{S.Limit{s,n}}: Unit{}
    case S.Good{S.Power{n}}: Unit{}
    case S.Good{S.Flags{xs}}: Unit{}
    case S.Good{S.Int{w,n}}: Unit{}
    case S.Good{S.Float{w,n}}: Unit{}
    case S.Good{S.View{o,n,xs}}: Unit{}
    case S.Good{S.Pair{l,r}}: Unit{}
    case S.Good{S.Buffer{xs,ys}}: Unit{}
    case S.Good{S.Table{xs}}: Unit{}
    case S.Good{S.Row{xs}}: Unit{}
    case S.Good{S.PendingRow{xs}}: Unit{}
    case S.Good{S.EmptyRecord{}}: Unit{}
    case S.Good{S.Field{k,v,r}}: Unit{}

def started(v: S.Value, +a: S.Value, x: Settles(a)) -> Settles(S.seq(v,a)):
  match v:
    case S.Fault{}: Unit{}
    case S.Good{b}: x

def shape(k: Nat, +v0: S.Value, +v1: S.Value, +v: S.Value) -> Settles(below(k,v0,v1,v)):
  match k:
    case 0n: Unit{}
    case 1n+ +j:
      +t = S.member(v1,54n)
      +to = V.down(S.Exact{},v)
      +rest = S.seq(to,below(j,v0,v1,to))
      +bad = S.invert(S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},v,S.length(t)),S.binary(S.Lt{},S.Exact{},read(t,v,0n),S.length(S.member(v0,4n)))))
      chosen(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.choose(bad,S.bit(False{}),rest),S.bit(True{}),
        chosen(bad,S.bit(False{}),rest,Unit{},started(to,below(j,v0,v1,to),shape(j,v0,v1,to))),Unit{})

def both(a: S.Value, +b: S.Value, x: Settles(a), ok: {S.binary(S.And{},S.Exact{},a,b) == S.bit(True{}) : S.Value}) ->
  {a == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value}:
  match a:
    case S.Fault{}: T.impossible({S.Fault{} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},fault(ok))
    case S.Good{S.Bit{True{}}}: ({==},ok)
    case S.Good{S.Bit{False{}}}: T.impossible({S.bit(False{}) == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},refused(ok))
    case S.Good{S.Word{n}}: Empty.absurd({S.Good{S.Word{n}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Limit{s,n}}: Empty.absurd({S.Good{S.Limit{s,n}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Power{n}}: Empty.absurd({S.Good{S.Power{n}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Flags{xs}}: Empty.absurd({S.Good{S.Flags{xs}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Int{w,n}}: Empty.absurd({S.Good{S.Int{w,n}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Float{w,n}}: Empty.absurd({S.Good{S.Float{w,n}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.View{o,n,xs}}: Empty.absurd({S.Good{S.View{o,n,xs}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Pair{l,r}}: Empty.absurd({S.Good{S.Pair{l,r}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Buffer{xs,ys}}: Empty.absurd({S.Good{S.Buffer{xs,ys}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Table{xs}}: Empty.absurd({S.Good{S.Table{xs}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Row{xs}}: Empty.absurd({S.Good{S.Row{xs}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.PendingRow{xs}}: Empty.absurd({S.Good{S.PendingRow{xs}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.EmptyRecord{}}: Empty.absurd({S.Good{S.EmptyRecord{}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)
    case S.Good{S.Field{k,v,r}}: Empty.absurd({S.Good{S.Field{k,v,r}} == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},x)

# The start of the first walk is one below the number of open entries.
def begun(+fit: Bool, +k: Nat, +m: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +i: Nat,
          ok: {S.seq(S.within(fit,S.word(i)),below(k,V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),S.within(fit,S.word(i)))) == S.bit(True{}) : S.Value},
          out: {above(m,V.nodes_of(nodes,symbols),S.word(start)) == S.bit(True{}) : S.Value}) -> F.Settled(E.need(fit,Q.entries(k,m,S.Exact{},nodes,symbols,stack,start,i))):
  match fit:
    case True{}: entries(k,m,nodes,symbols,stack,start,count,i,ok,out)
    case False{}: T.impossible(F.Settled(None{}),fault(ok))

def halves(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat,
           both: {S.seq(V.down(S.Exact{},S.word(count)),below(1n+S.rows(stack),V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),V.down(S.Exact{},S.word(count)))) == S.bit(True{}) : S.Value} &
             {above(1n+S.rows(nodes),V.nodes_of(nodes,symbols),S.word(start)) == S.bit(True{}) : S.Value}) -> F.Settled(Q.result(S.Exact{},nodes,symbols,stack,start,count)):
  (x,y) = both
  +k : Nat = 1n+S.rows(stack)
  begun(Q.steps(S.Exact{},count),k,1n+S.rows(nodes),nodes,symbols,stack,start,count,Q.previous(count),
    (%V.lowered(S.Exact{},count) : {S.seq(_,below(k,V.nodes_of(nodes,symbols),V.stack_of(stack,start,count),_)) == S.bit(True{}) : S.Value} x),y)

def total(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat,
          ok: {G.eval(Requires.entry(),C.inputs(nodes,symbols,stack,start,count),S.Exact{}) == S.bit(True{}) : S.Value}) -> F.Settled(Q.result(S.Exact{},nodes,symbols,stack,start,count)):
  +v0 = V.nodes_of(nodes,symbols)
  +v1 = V.stack_of(stack,start,count)
  +k : Nat = 1n+S.rows(stack)
  +i = V.down(S.Exact{},S.word(count))
  halves(nodes,symbols,stack,start,count,both(S.seq(i,below(k,v0,v1,i)),above(1n+S.rows(nodes),v0,S.word(start)),started(i,below(k,v0,v1,i),shape(k,v0,v1,i)),
    (%entry(nodes,symbols,stack,start,count) : {_ == S.bit(True{}) : S.Value} ok)))

# With no open entry and no current function both walks end at once.
def idle(+i: Nat, +body: S.Value, sign: {Z.high(63n,i) == True{} : Bool}) ->
  {S.choose(S.binary(S.SignedGe{},S.Exact{},S.word(i),S.word(0n)),body,S.bit(True{})) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Z.high(63n,i),True{},sign) : {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},i,0n))),body,S.bit(True{})) == S.bit(True{}) : S.Value}
  {==}

def ended(+i: Nat, sign: {Z.high(63n,i) == True{} : Bool}) -> {above(1n,V.nodes_of([],[]),S.word(i)) == S.bit(True{}) : S.Value}:
  idle(i,outward(V.nodes_of([],[]),S.word(i),S.Fault{}),sign)

def stopped(+i: Nat, +start: Nat, +count: Nat, sign: {Z.high(63n,i) == True{} : Bool}) -> {below(1n,V.nodes_of([],[]),V.stack_of([],start,count),S.word(i)) == S.bit(True{}) : S.Value}:
  idle(i,lower(V.nodes_of([],[]),V.stack_of([],start,count),S.word(i),S.Fault{}),sign)

def outside(+i: Nat, +count: Nat, +same: {V.down(S.Exact{},S.word(count)) == S.word(i) : S.Value}, +sign: {Z.high(63n,i) == True{} : Bool}) -> {guard([],[],[],i,count) == S.bit(True{}) : S.Value}:
  +v0 = V.nodes_of([],[])
  +v1 = V.stack_of([],i,count)
  %Equal.sym(S.Value,V.down(S.Exact{},S.word(count)),S.word(i),same) : {S.binary(S.And{},S.Exact{},S.seq(_,below(1n,v0,v1,_)),above(1n,v0,S.word(i))) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,below(1n,v0,v1,S.word(i)),S.bit(True{}),stopped(i,i,count,sign)) : {S.binary(S.And{},S.Exact{},_,above(1n,v0,S.word(i))) == S.bit(True{}) : S.Value}
  ended(i,sign)

def satisfied(+i: Nat, +count: Nat, same: {V.down(S.Exact{},S.word(count)) == S.word(i) : S.Value}, sign: {Z.high(63n,i) == True{} : Bool}) ->
  (&p0:List<&2,List<&2,Nat>> -> (&p1:List<&2,List<&2,Nat>> -> (&p2:List<&2,List<&2,Nat>> -> (&p3:Nat -> (&p4:Nat ->
    {G.eval(Requires.entry(),C.inputs(p0,p1,p2,p3,p4),S.Exact{}) == S.bit(True{}) : S.Value}))))):
  ([],([],([],(i,(count,Equal.trans(S.Value,G.eval(Requires.entry(),C.inputs([],[],[],i,count),S.Exact{}),guard([],[],[],i,count),S.bit(True{}),
    entry([],[],[],i,count),outside(i,count,same,sign)))))))

# The count is a name for zero, since its predecessor is a large literal.
def none_open(+count: Nat, +zero: {count == 0n : Nat}) ->
  (&p0:List<&2,List<&2,Nat>> -> (&p1:List<&2,List<&2,Nat>> -> (&p2:List<&2,List<&2,Nat>> -> (&p3:Nat -> (&p4:Nat ->
    {G.eval(Requires.entry(),C.inputs(p0,p1,p2,p3,p4),S.Exact{}) == S.bit(True{}) : S.Value}))))):
  satisfied(Q.previous(count),count,B.subtract(count,(%Equal.sym(Nat,count,0n,zero) : {S.safe(S.Minus{},63n,_,1n) == True{} : Bool} {==})),B.wrapped(63n,count,zero))
