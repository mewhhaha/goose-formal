import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q

# The extracted model gives the specified answer.
def nodes_of(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(nodes),S.put(11n,S.table(symbols),S.blank()))

def stack_of(+stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat) -> S.Value:
  S.put(54n,S.table(stack),S.put(70n,S.word(start),S.put(106n,S.word(count),S.blank())))

# One step outwards. The row is read once the cursor is not negative, and
# the symbol only for a function value with a name.
def next(+inside: Bool, +symbols: List<&2,List<&2,Nat>>, +name: Nat) -> S.Value:
  S.apply(~S.column,S.table(symbols),S.apply(~S.pair,S.widen32(S.within(inside,S.word(name))),S.word(7n)))

def step(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +v1: S.Value, +v2: S.Value, +row: List<&2,Nat>, +v4: S.Value,
         +more: Bool, +here: Bool, +inside: Bool, +kind: Nat, +name: Nat) -> S.Value:
  +to = next(inside,symbols,name)
  S.choose(S.bit(more),S.choose(S.bit(here),S.bit(True{}),S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(43n)),
    S.binary(S.SignedLt32{},S.Exact{},S.within(inside,S.word(name)),S.word(0n))),S.bit(False{}),
    S.seq(to,M.inner(k,nodes_of(nodes,symbols),v1,v2,S.Good{S.Row{row}},v4,to)))),S.bit(False{}))

def went(+there: Bool, +to: Nat, +k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +v1: S.Value, +v2: S.Value, +row: List<&2,Nat>, +v4: S.Value,
         +q: E.Answer(), ok: {M.inner(k,nodes_of(nodes,symbols),v1,v2,S.Good{S.Row{row}},v4,S.word(to)) == E.value(q) : S.Value}) ->
  {S.seq(S.within(there,S.word(to)),M.inner(k,nodes_of(nodes,symbols),v1,v2,S.Good{S.Row{row}},v4,S.within(there,S.word(to)))) == E.value(E.need(there,q)) : S.Value}:
  match there:
    case True{}: ok
    case False{}: {==}

def judged(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +v1: S.Value, +v2: S.Value, +row: List<&2,Nat>, +v4: S.Value,
           +other: Bool, +none: Bool, +name: Nat, +q: E.Answer(),
           ok: {M.inner(k,nodes_of(nodes,symbols),v1,v2,S.Good{S.Row{row}},v4,S.word(S.cell(S.row_at(symbols,D.wide(name)),7n))) == E.value(q) : S.Value}) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(other),S.bit(none)),S.bit(False{}),S.seq(next(True{},symbols,name),M.inner(k,nodes_of(nodes,symbols),v1,v2,S.Good{S.Row{row}},v4,next(True{},symbols,name)))) ==
   E.value(Bool.pick(E.Answer(),Bool.or(other,none),Some{False{}},E.need(Nat.is_lt(D.wide(name),S.rows(symbols)),q))) : S.Value}:
  match other none:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}:
      went(Nat.is_lt(D.wide(name),S.rows(symbols)),S.cell(S.row_at(symbols,D.wide(name)),7n),k,nodes,symbols,v1,v2,row,v4,q,ok)

def stepped(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +v1: S.Value, +v2: S.Value, +row: List<&2,Nat>, +v4: S.Value,
            +more: Bool, +here: Bool, +inside: Bool, +kind: Nat, +name: Nat, +q: E.Answer(),
            ok: {M.inner(k,nodes_of(nodes,symbols),v1,v2,S.Good{S.Row{row}},v4,S.word(S.cell(S.row_at(symbols,D.wide(name)),7n))) == E.value(q) : S.Value}) ->
  {step(k,nodes,symbols,v1,v2,row,v4,more,here,inside,kind,name) ==
   E.value(Bool.pick(E.Answer(),more,Bool.pick(E.Answer(),here,Some{True{}},E.need(inside,Bool.pick(E.Answer(),
     Bool.or(Nat.is_ne(D.wide(kind),43n),Cmp.is_lt(Z.compare32(name,0n))),Some{False{}},E.need(Nat.is_lt(D.wide(name),S.rows(symbols)),q)))),Some{False{}})) : S.Value}:
  match more here inside:
    case False{} _ _: {==}
    case True{} True{} _: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: judged(k,nodes,symbols,v1,v2,row,v4,Nat.is_ne(D.wide(kind),43n),Cmp.is_lt(Z.compare32(name,0n)),name,q,ok)

def owners(k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +v1: S.Value, +v2: S.Value, +row: List<&2,Nat>, +v4: S.Value, +at: Nat) ->
  {M.inner(k,nodes_of(nodes,symbols),v1,v2,S.Good{S.Row{row}},v4,S.word(at)) == E.value(Q.owners(k,nodes,symbols,S.cell(row,2n),at)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +node = S.row_at(nodes,at)
      +name = S.cell(node,11n)
      +to = S.cell(S.row_at(symbols,D.wide(name)),7n)
      stepped(j,nodes,symbols,v1,v2,row,v4,Cmp.is_ge(Z.compare(at,0n)),Nat.is_eq(S.cell(row,2n),at),Nat.is_lt(at,S.rows(nodes)),
        S.cell(node,2n),name,Q.owners(j,nodes,symbols,S.cell(row,2n),to),owners(j,nodes,symbols,v1,v2,row,v4,to))

# The walk over the loop stack, under either arithmetic policy. The model
# is the exact one. The source names the first owner before its walk.
def down(p: S.Policy, i: S.Value) -> S.Value:
  S.calculate(S.Minus{},False{},p,i,S.word(1n))

def outer(k: Nat, +p: S.Policy, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+j:
      +row = S.apply(~S.index,S.member(v1,54n),v2)
      +to = down(p,v2)
      +rest = outer(j,p,v0,v1,to)
      +reply = S.seq(S.member(v1,70n),M.inner(S.visits(S.member(v0,4n)),v0,v1,v2,row,to,S.member(v1,70n)))
      S.choose(S.binary(S.SignedGe{},S.Exact{},v2,S.word(0n)),S.seq(row,S.seq(to,S.choose(S.binary(S.Ne{},S.Exact{},
        S.widen32(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.member(row,0n),S.word(2n)))),S.word(59n)),rest,
        S.seq(reply,S.choose(reply,S.bit(True{}),rest))))),S.bit(False{}))

def checked(+ok: Bool, +v: Nat) -> {S.checked(ok,v) == S.within(ok,S.word(v)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def lowered(+p: S.Policy, +i: Nat) -> {down(p,S.word(i)) == S.within(Q.steps(p,i),S.word(Q.previous(i))) : S.Value}:
  match p:
    case S.Exact{}: checked(S.safe(S.Minus{},63n,i,1n),Q.previous(i))
    case S.Modulo{m}: {==}

def asked(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +v1: S.Value, +v2: S.Value, +row: S.Value, +to: S.Value, +start: Nat) -> S.Value:
  M.inner(1n+S.rows(nodes),nodes_of(nodes,symbols),v1,v2,row,to,S.word(start))

# One entry, with its two table reads and the subtraction as conditions.
def turn(+j: Nat, +p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +i: Nat,
         +more: Bool, +inside: Bool, +fit: Bool, +r: List<&2,Nat>, +prev: Nat) -> S.Value:
  +row = S.within(inside,S.Good{S.Row{r}})
  +to = S.within(fit,S.word(prev))
  +v0 = nodes_of(nodes,symbols)
  +v1 = stack_of(stack,start,count)
  +rest = outer(j,p,v0,v1,to)
  +reply = asked(nodes,symbols,v1,S.word(i),row,to,start)
  S.choose(S.bit(more),S.seq(row,S.seq(to,S.choose(S.binary(S.Ne{},S.Exact{},
    S.widen32(S.apply(~S.column,S.table(nodes),S.apply(~S.pair,S.member(row,0n),S.word(2n)))),S.word(59n)),rest,
    S.seq(reply,S.choose(reply,S.bit(True{}),rest))))),S.bit(False{}))

def joined(+other: Bool, +a: E.Answer(), +b: E.Answer()) ->
  {S.choose(S.bit(other),E.value(b),S.seq(E.value(a),S.choose(E.value(a),S.bit(True{}),E.value(b)))) == E.value(Bool.pick(E.Answer(),other,b,E.either(a,b))) : S.Value}:
  match other a:
    case True{} _: {==}
    case False{} None{}: {==}
    case False{} Some{True{}}: {==}
    case False{} Some{False{}}: {==}

def met(+other: Bool, +reply: S.Value, +rest: S.Value, +a: E.Answer(), +b: E.Answer(), x: {reply == E.value(a) : S.Value}, y: {rest == E.value(b) : S.Value}) ->
  {S.choose(S.bit(other),rest,S.seq(reply,S.choose(reply,S.bit(True{}),rest))) == E.value(Bool.pick(E.Answer(),other,b,E.either(a,b))) : S.Value}:
  %Equal.sym(S.Value,reply,E.value(a),x) : {S.choose(S.bit(other),rest,S.seq(_,S.choose(_,S.bit(True{}),rest))) == E.value(Bool.pick(E.Answer(),other,b,E.either(a,b))) : S.Value}
  %Equal.sym(S.Value,rest,E.value(b),y) : {S.choose(S.bit(other),_,S.seq(E.value(a),S.choose(E.value(a),S.bit(True{}),_))) == E.value(Bool.pick(E.Answer(),other,b,E.either(a,b))) : S.Value}
  joined(other,a,b)

def seen(+there: Bool, +kind: Nat, +reply: S.Value, +rest: S.Value, +a: E.Answer(), +b: E.Answer(), x: {reply == E.value(a) : S.Value}, y: {rest == E.value(b) : S.Value}) ->
  {S.choose(S.binary(S.Ne{},S.Exact{},S.widen32(S.within(there,S.word(kind))),S.word(59n)),rest,S.seq(reply,S.choose(reply,S.bit(True{}),rest))) ==
   E.value(E.need(there,Bool.pick(E.Answer(),Nat.is_ne(D.wide(kind),59n),b,E.either(a,b)))) : S.Value}:
  match there:
    case True{}: met(Nat.is_ne(D.wide(kind),59n),reply,rest,a,b,x,y)
    case False{}: {==}

def turned(+j: Nat, +p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +i: Nat,
           +more: Bool, +inside: Bool, +fit: Bool, +r: List<&2,Nat>, +prev: Nat, +b: E.Answer(),
           ok: {outer(j,p,nodes_of(nodes,symbols),stack_of(stack,start,count),S.word(prev)) == E.value(b) : S.Value}) ->
  {turn(j,p,nodes,symbols,stack,start,count,i,more,inside,fit,r,prev) ==
   E.value(Bool.pick(E.Answer(),more,E.need(inside,E.need(fit,E.need(Nat.is_lt(S.cell(r,0n),S.rows(nodes)),
     Bool.pick(E.Answer(),Nat.is_ne(D.wide(S.cell(S.row_at(nodes,S.cell(r,0n)),2n)),59n),b,E.either(Q.owners(1n+S.rows(nodes),nodes,symbols,S.cell(r,2n),start),b))))),Some{False{}})) : S.Value}:
  match more inside fit:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}:
      +v0 = nodes_of(nodes,symbols)
      +v1 = stack_of(stack,start,count)
      seen(Nat.is_lt(S.cell(r,0n),S.rows(nodes)),S.cell(S.row_at(nodes,S.cell(r,0n)),2n),asked(nodes,symbols,v1,S.word(i),S.Good{S.Row{r}},S.word(prev),start),
        outer(j,p,v0,v1,S.word(prev)),Q.owners(1n+S.rows(nodes),nodes,symbols,S.cell(r,2n),start),b,owners(1n+S.rows(nodes),nodes,symbols,v1,S.word(i),r,S.word(prev),start),ok)

def shown(+j: Nat, +p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +i: Nat, +to: S.Value) -> S.Value:
  +row = S.within(Nat.is_lt(i,S.rows(stack)),S.Good{S.Row{S.row_at(stack,i)}})
  +v0 = nodes_of(nodes,symbols)
  +v1 = stack_of(stack,start,count)
  +rest = outer(j,p,v0,v1,to)
  +reply = asked(nodes,symbols,v1,S.word(i),row,to,start)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),S.seq(row,S.seq(to,S.choose(S.binary(S.Ne{},S.Exact{},
    S.widen32(S.apply(~S.column,S.table(nodes),S.apply(~S.pair,S.member(row,0n),S.word(2n)))),S.word(59n)),rest,
    S.seq(reply,S.choose(reply,S.bit(True{}),rest))))),S.bit(False{}))

def entries(k: Nat, +p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +i: Nat) ->
  {outer(k,p,nodes_of(nodes,symbols),stack_of(stack,start,count),S.word(i)) == E.value(Q.entries(k,1n+S.rows(nodes),p,nodes,symbols,stack,start,i)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +prev = Q.previous(i)
      +answer = E.value(Q.entries(1n+j,1n+S.rows(nodes),p,nodes,symbols,stack,start,i))
      +cut = S.within(Q.steps(p,i),S.word(prev))
      whole : {shown(j,p,nodes,symbols,stack,start,count,i,down(p,S.word(i))) == answer : S.Value} =
        %Equal.sym(S.Value,down(p,S.word(i)),cut,lowered(p,i)) : {shown(j,p,nodes,symbols,stack,start,count,i,_) == answer : S.Value}
        turned(j,p,nodes,symbols,stack,start,count,i,Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(stack)),Q.steps(p,i),S.row_at(stack,i),prev,
          Q.entries(j,1n+S.rows(nodes),p,nodes,symbols,stack,start,prev),entries(j,p,nodes,symbols,stack,start,count,prev))
      whole

# The whole function, from the entry the subtraction names.
def begun(+fit: Bool, +k: Nat, +p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +i: Nat) ->
  {S.seq(S.within(fit,S.word(i)),outer(k,p,nodes_of(nodes,symbols),stack_of(stack,start,count),S.within(fit,S.word(i)))) ==
   E.value(E.need(fit,Q.entries(k,1n+S.rows(nodes),p,nodes,symbols,stack,start,i))) : S.Value}:
  match fit:
    case True{}: entries(k,p,nodes,symbols,stack,start,count,i)
    case False{}: {==}

def function(+p: S.Policy, +v0: S.Value, +v1: S.Value) -> S.Value:
  +i = down(p,S.member(v1,106n))
  S.seq(i,outer(S.visits(S.member(v1,54n)),p,v0,v1,i))

def result(+p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat) ->
  {function(p,nodes_of(nodes,symbols),stack_of(stack,start,count)) == E.value(Q.result(p,nodes,symbols,stack,start,count)) : S.Value}:
  +k : Nat = 1n+S.rows(stack)
  %Equal.sym(S.Value,down(p,S.word(count)),S.within(Q.steps(p,count),S.word(Q.previous(count))),lowered(p,count)) :
    {S.seq(_,outer(k,p,nodes_of(nodes,symbols),stack_of(stack,start,count),_)) == E.value(Q.result(p,nodes,symbols,stack,start,count)) : S.Value}
  begun(Q.steps(p,count),k,p,nodes,symbols,stack,start,count,Q.previous(count))

# The model's own walk is the exact one.
def again(+reply: S.Value, +rest: S.Value) ->
  {S.seq(reply,S.choose(reply,S.bit(True{}),rest)) == S.choose(reply,S.bit(True{}),rest) : S.Value}:
  match reply:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def walked(k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +v2: S.Value) ->
  {outer(k,S.Exact{},nodes_of(nodes,symbols),stack_of(stack,start,count),v2) == M.walk(k,nodes_of(nodes,symbols),stack_of(stack,start,count),v2) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +v0 = nodes_of(nodes,symbols)
      +v1 = stack_of(stack,start,count)
      +row = S.apply(~S.index,S.table(stack),v2)
      +to = down(S.Exact{},v2)
      +rest = outer(j,S.Exact{},v0,v1,to)
      +reply = asked(nodes,symbols,v1,v2,row,to,start)
      +test = S.binary(S.Ne{},S.Exact{},S.widen32(S.apply(~S.column,S.table(nodes),S.apply(~S.pair,S.member(row,0n),S.word(2n)))),S.word(59n))
      +whole = outer(1n+j,S.Exact{},v0,v1,v2)
      +more = S.binary(S.SignedGe{},S.Exact{},v2,S.word(0n))
      %walked(j,nodes,symbols,stack,start,count,to) :
        {whole == S.choose(more,S.seq(row,S.seq(to,S.choose(test,_,S.choose(reply,S.bit(True{}),_)))),S.bit(False{})) : S.Value}
      %again(reply,rest) : {whole == S.choose(more,S.seq(row,S.seq(to,S.choose(test,rest,_))),S.bit(False{})) : S.Value}
      {==}

def observed(+r: E.Answer()) -> {S.predicate(E.value(r)) == r : E.Answer()}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def run(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat) ->
  {M.run(nodes,symbols,stack,start,count) == Q.result(S.Exact{},nodes,symbols,stack,start,count) : E.Answer()}:
  +v0 = nodes_of(nodes,symbols)
  +v1 = stack_of(stack,start,count)
  +i = down(S.Exact{},S.word(count))
  +r = Q.result(S.Exact{},nodes,symbols,stack,start,count)
  %observed(r) : {M.run(nodes,symbols,stack,start,count) == _ : E.Answer()}
  %result(S.Exact{},nodes,symbols,stack,start,count) : {M.run(nodes,symbols,stack,start,count) == S.predicate(_) : E.Answer()}
  %Equal.sym(S.Value,outer(1n+S.rows(stack),S.Exact{},v0,v1,i),M.walk(1n+S.rows(stack),v0,v1,i),walked(1n+S.rows(stack),nodes,symbols,stack,start,count,i)) :
    {M.run(nodes,symbols,stack,start,count) == S.predicate(S.seq(i,_)) : E.Answer()}
  {==}
