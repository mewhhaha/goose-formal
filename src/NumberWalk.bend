import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./NumberList.bend as N

# The walk of the source tree, reached through a void exit.
def walk(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{body}: walk(body)
    case G.Let{slot,value,rest}: walk(rest)
    case G.If{test,G.Name{slot},no}: walk(no)
    case G.If{test,yes,no}: walk(yes)
    case other: other

def gate(e: G.Expr) -> G.Expr:
  match e:
    case G.Relay{owner,source,field,cursor,tmp,test,step}: test
    case _: G.Abort{}

def step(e: G.Expr) -> G.Expr:
  match e:
    case G.Relay{owner,source,field,cursor,tmp,test,step}: step
    case _: G.Abort{}

def test() -> G.Expr: gate(walk(C.tree()))
def body() -> G.Expr: step(walk(C.tree()))

def record(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(rows),S.put(5n,S.table(types),S.blank()))

def tests(+env: G.Env, +mode: S.Policy) -> {G.execute(test(),env,mode) == G.execute(test(),N.seen(env),mode) : S.Value}:
  {==}

def reads(+env: G.Env, +mode: S.Policy) -> {G.execute(body(),env,mode) == G.execute(body(),N.seen(env),mode) : S.Value}:
  {==}

def opened(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +at: Nat, +mode: S.Policy) ->
  {G.execute(test(),N.frame(record(rows,types),N.numbers(out),S.word(at)),mode) == S.bit(Cmp.is_ge(Z.compare(at,0n))) : S.Value}:
  {==}

def field(+inside: Bool, +x: Nat) -> S.Value:
  S.widen32(S.within(inside,S.word(x)))

def passed(+out: List<&2,List<&2,Nat>>, +x: S.Value, +next: S.Value) -> S.Value:
  S.apply(~S.pair,S.update(S.apply(~S.push_row,S.table(out),S.apply(~S.row_cell,x,S.Good{S.PendingRow{Nil{}}})),N.numbers(out),0n),next)

def loaded(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +at: Nat, +mode: S.Policy) ->
  {G.execute(body(),N.frame(record(rows,types),N.numbers(out),S.word(at)),mode) ==
   passed(out,field(Cmp.is_lt(Nat.cmp(at,S.rows(rows))),S.cell(S.row_at(rows,at),10n)),field(Cmp.is_lt(Nat.cmp(at,S.rows(rows))),S.cell(S.row_at(rows,at),6n))) : S.Value}:
  {==}

def fetched(+out: List<&2,List<&2,Nat>>, +inside: Bool, +x: Nat, +next: Nat) ->
  {passed(out,field(inside,x),field(inside,next)) == N.visited(inside,out,N.extended(x),N.extended(next)) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def At(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +at: Nat) -> Data:
  {N.seen(env) == N.frame(record(rows,types),N.numbers(out),S.word(at)) : G.Env}

def value(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +at: Nat, +mode: S.Policy, known: At(env,rows,types,out,at)) ->
  {G.execute(body(),env,mode) == N.visited(Cmp.is_lt(Nat.cmp(at,S.rows(rows))),out,N.cell(rows,at,10n),N.cell(rows,at,6n)) : S.Value}:
  +inside = Cmp.is_lt(Nat.cmp(at,S.rows(rows)))
  +x = S.cell(S.row_at(rows,at),10n)
  +next = S.cell(S.row_at(rows,at),6n)
  +plain = N.frame(record(rows,types),N.numbers(out),S.word(at))
  +goal = N.visited(inside,out,N.extended(x),N.extended(next))
  N.joined(G.execute(body(),env,mode),G.execute(body(),N.seen(env),mode),goal,reads(env,mode),
    N.moved(body(),mode,N.seen(env),plain,goal,known,
      N.joined(G.execute(body(),plain,mode),passed(out,field(inside,x),field(inside,next)),goal,loaded(rows,types,out,at,mode),fetched(out,inside,x,next))))

def tested(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +at: Nat, +mode: S.Policy, known: At(env,rows,types,out,at)) ->
  {G.execute(test(),env,mode) == S.bit(Cmp.is_ge(Z.compare(at,0n))) : S.Value}:
  +goal = S.bit(Cmp.is_ge(Z.compare(at,0n)))
  N.joined(G.execute(test(),env,mode),G.execute(test(),N.seen(env),mode),goal,tests(env,mode),
    N.moved(test(),mode,N.seen(env),N.frame(record(rows,types),N.numbers(out),S.word(at)),goal,known,opened(rows,types,out,at,mode)))

def next(+env: G.Env, +mode: S.Policy) -> G.Env:
  +now = G.execute(body(),env,mode)
  G.Bind{2n,S.first(now),G.Bind{6n,S.second(now),G.Bind{7n,now,env}}}

def unrolled(+n: Nat, +env: G.Env, +mode: S.Policy) ->
  {G.execute(G.relay(1n+n,2n,6n,7n,test(),body()),env,mode) ==
   N.step(G.execute(test(),env,mode),G.execute(body(),env,mode),G.lookup(env,2n),G.execute(G.relay(n,2n,6n,7n,test(),body()),next(env,mode),mode)) : S.Value}:
  {==}

def arranged(+open: S.Value, +now: S.Value, +owner: S.Value, +later: S.Value, +open1: S.Value, +owner1: S.Value, +goal: S.Value,
             one: {open == open1 : S.Value}, two: {owner == owner1 : S.Value}, rest: {N.step(open1,now,owner1,later) == goal : S.Value}) ->
  {N.step(open,now,owner,later) == goal : S.Value}:
  %Equal.sym(S.Value,open,open1,one) : {N.step(_,now,owner,later) == goal : S.Value}
  %Equal.sym(S.Value,owner,owner1,two) : {N.step(open1,now,_,later) == goal : S.Value}
    rest

# The environment of the next visit.
def follows(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +at: Nat, +new: List<&2,List<&2,Nat>>, +link: Nat, +mode: S.Policy,
            known: At(env,rows,types,out,at), one: {S.first(G.execute(body(),env,mode)) == N.numbers(new) : S.Value}, two: {S.second(G.execute(body(),env,mode)) == S.word(link) : S.Value}) ->
  At(next(env,mode),rows,types,new,link):
  +now = G.execute(body(),env,mode)
  +plain = N.frame(record(rows,types),N.numbers(out),S.word(at))
  %N.slot(N.seen(env),plain,0n,known) : {N.frame(G.lookup(env,0n),S.first(now),S.second(now)) == N.frame(_,N.numbers(new),S.word(link)) : G.Env}
    N.framed(G.lookup(env,0n),S.first(now),S.second(now),N.numbers(new),S.word(link),one,two)

def collected(fuel: Nat, +env: G.Env, +rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +at: Nat, +mode: S.Policy,
              +known: At(env,rows,types,out,at)) ->
  {G.execute(G.relay(fuel,2n,6n,7n,test(),body()),env,mode) == N.collect(fuel,rows,10n,6n,at,out) : S.Value}:
  match fuel:
    case 0n: {==}
    case 1n+ +n:
      +plain = N.frame(record(rows,types),N.numbers(out),S.word(at))
      +open = S.bit(Cmp.is_ge(Z.compare(at,0n)))
      +now = G.execute(body(),env,mode)
      +later = G.execute(G.relay(n,2n,6n,7n,test(),body()),next(env,mode),mode)
      +x = N.cell(rows,at,10n)
      +link = N.cell(rows,at,6n)
      +full = N.collect(1n+n,rows,10n,6n,at,out)
      N.joined(G.execute(G.relay(1n+n,2n,6n,7n,test(),body()),env,mode),N.step(G.execute(test(),env,mode),now,G.lookup(env,2n),later),full,unrolled(n,env,mode),
        arranged(G.execute(test(),env,mode),now,G.lookup(env,2n),later,open,N.numbers(out),full,tested(env,rows,types,out,at,mode,known),N.slot(N.seen(env),plain,2n,known),
          N.turn(Z.compare(at,0n),Cmp.is_lt(Nat.cmp(at,S.rows(rows))),out,x,link,now,later,N.collect(n,rows,10n,6n,link,N.with(out,x)),
            value(env,rows,types,out,at,mode,known),
            one => two => collected(n,next(env,mode),rows,types,N.with(out,x),link,mode,follows(env,rows,types,out,at,N.with(out,x),link,mode,known,one,two)))))
