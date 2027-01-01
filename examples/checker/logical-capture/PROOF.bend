import Base
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LoopAgreement.bend as Agreement
import ./Model.bend as M
import ./Safety.bend as Safety
import ./ListLinks.bend as Link
import ./NodeLinks.bend as N
import ./Positive.bend as P
import ./Requires.bend as Req
import ./Residue.bend as R
import ./RowCursors.bend as D
import ./RowEdit.bend as Edit
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as T
import ./Token.bend as Token

def Rows() -> Data: List<&2,List<&2,Nat>>

def clear(high: Bool, +n: Nat, go: {Cmp.is_lt(Z.order(False{},high,0n,n)) == True{} : Bool}) ->
  {high == False{} : Bool}:
  match high:
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(go))
    case False{}: {==}

def active(+i: Nat, +n: Nat, small: {Z.high(63n,n) == False{} : Bool}, bound: Z.Below(i,1n+n),
           go: {Cmp.is_lt(Z.compare(i,n)) == True{} : Bool}) -> Z.Below(i,n):
  D.lt(i,n,%D.signed(i,n,small,bound) : {Cmp.is_lt(_) == True{} : Bool} go)

def Accepted(+inside: Bool, +valid: Bool, +safe: Bool, next: S.Value) -> Type:
  {inside == True{} : Bool} & ({valid == True{} : Bool} & ({safe == True{} : Bool} & P.Assert(next)))

def pass(valid: Bool, step: Bool, safe: Bool, next: S.Value,
         ok: P.Assert(S.choose(S.choose(S.bit(valid),S.choose(S.bit(step),S.bit(safe),S.bit(False{})),S.bit(False{})),
                           next,S.bit(False{})))) -> Accepted(True{},valid,safe,next):
  match valid step safe:
    case False{} _ _: match ok:
    case True{} False{} _: match ok:
    case True{} True{} False{}: match ok:
    case True{} True{} True{}: ({==},({==},({==},ok)))

def check(+inside: Bool, id: Nat, rows: Nat, step: Bool, safe: Bool, next: S.Value) -> S.Value:
  S.choose(
    S.choose(S.bit(inside),
      S.binary(S.And{},S.Exact{},
        S.binary(S.Lt{},S.Exact{},S.within(inside,S.word(id)),S.word(rows)),
        S.choose(S.bit(step),S.bit(safe),S.bit(False{}))),
      S.bit(False{})),
    next,S.bit(False{}))

def checked_step(+inside: Bool, +id: Nat, +rows: Nat, +step: Bool, +safe: Bool, +next: S.Value,
                 ok: P.Assert(check(inside,id,rows,step,safe,next))) -> Accepted(inside,Nat.is_lt(id,rows),safe,next):
  match inside:
    case False{}: match ok:
    case True{}: pass(Nat.is_lt(id,rows),step,safe,next,ok)

# Each prefix of retained rows needs that many safe increments of the
# output list length. A skipped row consumes only the read permission.
def Ready(fuel: Nat, +ids: Rows(), +size: Nat, +n: Nat, +i: Nat, +count: Nat) -> Type:
  match fuel:
    case 0n: Empty
    case 1n+rest:
        {Nat.is_lt(i,S.rows(ids)) == True{} : Bool} &
        ({Nat.is_lt(L.cell(ids,i,0n),size) == True{} : Bool} &
        ({S.safe(S.Plus{},63n,count,1n) == True{} : Bool} &
         ({Nat.is_lt(0n,rest) == True{} : Bool} &
          (@go:{Cmp.is_lt(Z.compare(1n+i,n)) == True{} : Bool} ->
           Ready(rest,ids,size,n,1n+i,L.next(count))))))

def Permit(fuel: Nat, ids: Rows(), size: Nat, +n: Nat, +i: Nat, count: Nat) -> Type:
  @go:{Cmp.is_lt(Z.compare(i,n)) == True{} : Bool} -> Ready(fuel,ids,size,n,i,count)

def test(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{op,x,y}: test(y)
    case G.If{c,y,n}: test(y)
    case G.Let{i,value,rest}: test(rest)
    case G.LimitedRows{owner,key,body}: body
    case other: other

def before(vs: Rows(), work: Rows(), ids: Rows(), clock: Nat, n: Nat, ls: S.Atom,
           i: Nat, count: Nat, e: G.Env) -> G.Env:
  G.Bind{3n,S.word(count),G.Bind{2n,S.word(i),G.Bind{1n,S.Good{ls},
    G.Bind{0n,S.Good{L.checker(vs,work,ids,clock,n)},e}}}}

def guard(fuel: Nat, e: G.Env) -> S.Value:
  G.execute(G.descend(fuel,0n,test(Req.entry())),e,S.Exact{})


def continue(fuel: Nat, checker: S.Atom, ls: S.Atom, old: G.Env, i: S.Value, count: S.Value) -> S.Value:
  S.bind(i,+x => S.bind(count,+y =>
    guard(fuel,G.Bind{3n,y,G.Bind{2n,x,G.Bind{1n,S.Good{ls},G.Bind{0n,S.Good{checker},old}}}})))

def selected(go: Bool, +needed: S.Value, now: {go == True{} : Bool},
             ok: P.Assert(S.choose(S.bit(go),needed,S.bit(True{})))) -> P.Assert(needed):
  match go:
    case True{}: ok
    case False{}: Empty.absurd(P.Assert(needed),E.conflict(now))

def supply(+inside: Bool, +valid: Bool, +safe: Bool, +next: S.Value, what: Type,
           facts: Accepted(inside,valid,safe,next),
           keep: @room:{safe == True{} : Bool} -> P.Assert(next) -> what) ->
  {inside == True{} : Bool} & ({valid == True{} : Bool} & ({safe == True{} : Bool} & what)):
  (here,both) = facts
  (there,cursor) = both
  (room,after) = cursor
  +room = room
  (here,(there,(room,keep(room,after))))

def continued(rest: Nat, env: G.Env, goal: Type, ok: P.Assert(guard(rest,env)),
              use: P.Assert(guard(rest,env)) -> goal) ->
  {Nat.is_lt(0n,rest) == True{} : Bool} & goal:
  match rest:
    case 0n: match ok:
    case 1n+k: ({==},use(ok))

def ready(fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat, +ls: S.Atom,
          +i: Nat, +count: Nat, +e: G.Env, +small: {Z.high(63n,n) == False{} : Bool},
          bound: Z.Below(i,1n+n), +go: {Cmp.is_lt(Z.compare(i,n)) == True{} : Bool},
          ok: P.Assert(guard(fuel,before(vs,work,ids,clock,n,ls,i,count,e)))) ->
  Ready(fuel,ids,S.rows(vs),n,i,count):
  match fuel:
    case 0n: ok
    case 1n+ +rest:
      +old = before(vs,work,ids,clock,n,ls,i,count,e)
      +owner = L.checker(vs,work,ids,clock,n)
      +inside = Nat.is_lt(i,S.rows(ids))
      +id = L.cell(ids,i,0n)
      +size = S.rows(vs)
      +step = S.safe(S.Plus{},63n,i,1n)
      +safe = S.safe(S.Plus{},63n,count,1n)
      +next = continue(rest,owner,ls,old,D.tick(i),D.tick(count))
      passed = selected(Cmp.is_lt(Z.compare(i,n)),check(inside,id,size,step,safe,next),go,ok)
      +less = R.smaller(i,n,active(i,n,small,bound,go))
      supply(inside,Nat.is_lt(id,size),safe,next,({Nat.is_lt(0n,rest) == True{} : Bool} &
        Permit(rest,ids,size,n,1n+i,L.next(count))),
        checked_step(inside,id,size,step,safe,next,passed),
        room => after => continued(rest,before(vs,work,ids,clock,n,ls,1n+i,L.next(count),old),
          Permit(rest,ids,size,n,1n+i,L.next(count)),
          %D.increment(63n,i,n,D.lt(i,n,less),small) : P.Assert(continue(rest,owner,ls,old,_,S.word(L.next(count))))
          %room : P.Assert(continue(rest,owner,ls,old,D.tick(i),S.checked(_,L.next(count))))
          after,
          valid => again => ready(rest,vs,work,ids,clock,n,ls,1n+i,L.next(count),old,small,D.lt(i,n,less),again,valid)))

# The write cursor never passes the read cursor. Editing its cell cannot
# change any of the rows the entry walk has yet to validate.
def Suffix(fuel: Nat, +original: Rows(), +ids: Rows(), +read: Nat) -> Type:
  match fuel:
    case 0n: Unit
    case 1n+rest:
      {L.cell(original,read,0n) == L.cell(ids,read,0n) : Nat} &
      Suffix(rest,original,ids,1n+read)

def untouched(fuel: Nat, +ids: Rows(), +read: Nat) -> Suffix(fuel,ids,ids,read):
  match fuel:
    case 0n: Unit{}
    case 1n+rest: ({==},untouched(rest,ids,1n+read))

def later(ids: Rows(), write: Nat, +v: Nat, read: Nat, before: Z.Below(write,read)) ->
  {L.cell(ids,read,0n) == L.cell(S.replaced(ids,write,0n,v),read,0n) : Nat}:
  match ids write read:
    case Nil{} _ _: {==}
    case h <> t _ 0n: match before:
    case h <> t 0n 1n+i: {==}
    case h <> t 1n+w 1n+i: later(t,w,v,i,before)

def preserved(fuel: Nat, +original: Rows(), +ids: Rows(), +read: Nat, +write: Nat, +id: Nat,
              +lt: {Nat.is_lt(write,read) == True{} : Bool}, same: Suffix(fuel,original,ids,read)) ->
  Suffix(fuel,original,S.replaced(ids,write,0n,id),read):
  match fuel:
    case 0n: Unit{}
    case 1n+rest:
      (here,tail) = same
      (%later(ids,write,id,read,D.lt(write,read,lt)) : {L.cell(original,read,0n) == _ : Nat} here,
       preserved(rest,original,ids,1n+read,write,id,R.smaller(write,1n+read,A.weaken(write,read,D.lt(write,read,lt))),tail))

def Tail(work: Rows(), last: Nat, fresh: Bool) -> Data:
  {S.choose(S.bit(fresh),S.bit(True{}),S.bit(Nat.is_lt(last,S.rows(work)))) == S.bit(True{}) : S.Value}

def tail(+work: Rows(), +last: Nat, fresh: Bool, inside: {Nat.is_lt(last,S.rows(work)) == True{} : Bool}) ->
  Tail(work,last,fresh):
  match fresh:
    case True{}: {==}
    case False{}: %inside : {S.bit(Nat.is_lt(last,S.rows(work))) == S.bit(_) : S.Value} {==}

def linked(+work: Rows(), +last: Nat, fresh: Bool) ->
  {S.rows(work) == S.rows(Bool.pick(Rows(),fresh,work,Link.replace(work,last,1n,S.rows(work)))) : Nat}:
  match fresh:
    case True{}: {==}
    case False{}: Edit.length(work,last,1n,S.rows(work))

def relinked(+work: Rows(), +last: Nat, +symbol: Nat, +fresh: Bool) ->
  Tail(L.append(work,last,symbol,fresh),S.rows(work),L.empty(S.rows(work))):
  +next = L.append(work,last,symbol,fresh)
  +prefix = Bool.pick(Rows(),fresh,work,Link.replace(work,last,1n,S.rows(work)))
  tail(next,S.rows(work),L.empty(S.rows(work)),
    %Equal.sym(Nat,S.rows(next),1n+S.rows(prefix),N.length(prefix,L.item(symbol))) :
      {Nat.is_lt(S.rows(work),_) == True{} : Bool}
    %linked(work,last,fresh) : {Nat.is_lt(S.rows(work),1n+_) == True{} : Bool}
    E.last(S.rows(work)))


# The two list updates share the same final writes to last and count.
def complete(+id: Nat, +pair: S.Value) -> S.Value:
  S.bind(S.first(pair),+record =>
    S.bind(S.second(pair),+ls =>
      S.chain(S.update(S.word(id),ls,1n),+tail =>
        S.chain(S.update(S.calculate(S.Plus{},False{},S.Exact{},S.member(tail,2n),S.word(1n)),tail,2n),
          +answer => S.apply(~S.pair,record,answer)))))

def push_body(+record: S.Atom, +first: Nat, +last: Nat, +count: Nat, +id: Nat, fresh: Bool, linked: S.Value) -> S.Value:
  S.chain(S.choose(S.bit(fresh),
    S.Good{S.Pair{record,L.list(id,last,count)}},
    S.chain(S.update(linked,S.Good{record},55n),+revised =>
      S.apply(~S.pair,revised,S.Good{L.list(first,last,count)}))),
    +pair => complete(id,pair))

def appended(vs: Rows(), +work: Rows(), ids: Rows(), tag: Nat, n: Nat, first: Nat, +last: Nat,
             count: Nat, symbol: Nat, fresh: Bool) -> S.Value:
  +added = S.extend_cells(work,L.item(symbol))
  push_body(L.checker(vs,added,ids,tag,n),first,last,count,S.rows(work),fresh,
    S.set_row(added,last,1n,S.rows(work)))

def send(checks: Bool, owner: S.Value, ls: S.Value, symbol: S.Value, old: G.Env) -> S.Value:
  S.bind(owner,+x => S.bind(ls,+y => S.bind(symbol,+value =>
    G.execute(Bool.pick(G.Expr,checks,K.guard(Req.rules(),1n,C.body1()),C.body1()),
      G.Bind{9n,value,G.Bind{8n,y,G.Bind{7n,x,old}}},S.Exact{}))))

def push(checks: Bool, owner: S.Atom, ls: S.Atom, symbol: S.Value, old: G.Env) -> S.Value:
  send(checks,S.Good{owner},S.Good{ls},symbol,old)

def conditional(checks: Bool, safe: Bool, available: S.Value, +answer: S.Value) -> S.Value:
  Bool.pick(S.Value,checks,S.choose(S.choose(S.bit(safe),available,S.bit(False{})),answer,S.Fault{}),answer)

def open_push(+checks: Bool, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat, +first: Nat, +last: Nat,
              +count: Nat, +symbol: Nat, +old: G.Env) ->
  {push(checks,L.checker(vs,work,ids,tag,n),L.list(first,last,count),S.word(symbol),old) ==
    conditional(checks,S.safe(S.Plus{},63n,count,1n),
      S.choose(S.bit(L.empty(last)),S.bit(True{}),S.bit(Nat.is_lt(last,S.rows(work)))),
      appended(vs,work,ids,tag,n,first,last,count,symbol,L.empty(last))) : S.Value}:
  match checks:
    case True{}: {==}
    case False{}: {==}

def counted(+record: S.Atom, +first: Nat, +last: Nat, +count: Nat, +id: Nat,
            room: {S.safe(S.Plus{},63n,count,1n) == True{} : Bool}) ->
  {complete(id,S.Good{S.Pair{record,L.list(first,last,count)}}) ==
    S.Good{S.Pair{record,L.list(first,id,L.next(count))}} : S.Value}:
  %Equal.sym(Bool,S.safe(S.Plus{},63n,count,1n),True{},room) :
    {S.chain(S.update(S.checked(_,L.next(count)),S.Good{L.list(first,id,count)},2n),
       +answer => S.apply(~S.pair,S.Good{record},answer)) ==
      S.Good{S.Pair{record,L.list(first,id,L.next(count))}} : S.Value}
  {==}


def pushed(vs: Rows(), +work: Rows(), ids: Rows(), tag: Nat, n: Nat, first: Nat, last: Nat,
           count: Nat, symbol: Nat, +fresh: Bool) -> S.Atom:
  S.Pair{L.checker(vs,L.append(work,last,symbol,fresh),ids,tag,n),
         L.list(Bool.pick(Nat,fresh,S.rows(work),first),S.rows(work),L.next(count))}

def appended_ok(+vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat, +first: Nat, +last: Nat,
                +count: Nat, +symbol: Nat, fresh: Bool, ok: Tail(work,last,fresh),
                room: {S.safe(S.Plus{},63n,count,1n) == True{} : Bool}) ->
  {appended(vs,work,ids,tag,n,first,last,count,symbol,fresh) ==
    S.Good{pushed(vs,work,ids,tag,n,first,last,count,symbol,fresh)} : S.Value}:
  match fresh:
    case True{}:
      counted(L.checker(vs,L.append(work,last,symbol,True{}),ids,tag,n),S.rows(work),last,count,S.rows(work),room)
    case False{}:
      +id = S.rows(work)
      +item = L.item(symbol)
      +added = S.extend_cells(work,item)
      +rest = L.append(work,last,symbol,False{})
      +record = L.checker(vs,added,ids,tag,n)
      valid : Token.Active(S.bit(Nat.is_lt(last,id))) =
        %Equal.sym(S.Value,S.bit(Nat.is_lt(last,id)),S.bit(True{}),ok) : Token.Active(_)
        Unit{}
      %Equal.sym(S.Value,S.set_row(added,last,1n,id),S.table(rest),Link.previous(work,last,1n,id,item,valid)) :
        {push_body(record,first,last,count,id,False{},_) ==
          S.Good{pushed(vs,work,ids,tag,n,first,last,count,symbol,False{})} : S.Value}
      counted(L.checker(vs,rest,ids,tag,n),first,last,count,id,room)

def unconditional(checks: Bool, +answer: S.Value) ->
  {conditional(checks,True{},S.bit(True{}),answer) == answer : S.Value}:
  match checks:
    case False{}: {==}
    case True{}: {==}

def allowed(+checks: Bool, +safe: Bool, +available: S.Value, +answer: S.Value,
            room: {safe == True{} : Bool}, ok: {available == S.bit(True{}) : S.Value}) ->
  {conditional(checks,safe,available,answer) == answer : S.Value}:
  %Equal.sym(Bool,safe,True{},room) : {conditional(checks,_,available,answer) == answer : S.Value}
  %Equal.sym(S.Value,available,S.bit(True{}),ok) : {conditional(checks,True{},_,answer) == answer : S.Value}
  unconditional(checks,answer)

def push_ok(+checks: Bool, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat, +first: Nat, +last: Nat,
            +count: Nat, +symbol: Nat, +old: G.Env, +ok: Tail(work,last,L.empty(last)),
            +room: {S.safe(S.Plus{},63n,count,1n) == True{} : Bool}) ->
  {push(checks,L.checker(vs,work,ids,tag,n),L.list(first,last,count),S.word(symbol),old) ==
    S.Good{pushed(vs,work,ids,tag,n,first,last,count,symbol,L.empty(last))} : S.Value}:
  +fresh = L.empty(last)
  +value = push(checks,L.checker(vs,work,ids,tag,n),L.list(first,last,count),S.word(symbol),old)
  +out : S.Value = S.Good{pushed(vs,work,ids,tag,n,first,last,count,symbol,fresh)}
  +next = appended(vs,work,ids,tag,n,first,last,count,symbol,fresh)
  +fits = S.safe(S.Plus{},63n,count,1n)
  +valid = S.choose(S.bit(fresh),S.bit(True{}),S.bit(Nat.is_lt(last,S.rows(work))))
  +both = conditional(checks,fits,valid,next)
  Equal.trans(S.Value,value,both,out,open_push(checks,vs,work,ids,tag,n,first,last,count,symbol,old),
    Equal.trans(S.Value,both,next,out,allowed(checks,fits,valid,next,room,ok),
      appended_ok(vs,work,ids,tag,n,first,last,count,symbol,fresh,ok,room)))


# Both executions use the same loop. Only the call of check_list_push
# contains a run-time assertion in the version with checked calls.
def tree(checks: Bool) -> G.Expr:
  Bool.pick(G.Expr,checks,K.enforce(C.tree(),Req.rules()),C.tree())

def inner(expr: G.Expr) -> G.Expr:
  match expr:
    case G.Block{x}: inner(x)
    case G.Let{14n,value,rest}: inner(value)
    case G.Let{13n,value,rest}: inner(value)
    case G.Let{i,value,rest}: inner(rest)
    case G.LimitedRows{owner,key,body}: body
    case other: other

def run(checks: Bool, fuel: Nat, env: G.Env) -> S.Value:
  G.execute(G.descend(fuel,0n,inner(tree(checks))),env,S.Exact{})

def frame(record: S.Value, ls: S.Value, tag: Nat, n: Nat, read: S.Value, write: S.Value, old: G.Env) -> G.Env:
  G.Bind{5n,S.word(n),G.Bind{4n,read,G.Bind{3n,write,G.Bind{2n,S.word(tag),
    G.Bind{1n,ls,G.Bind{0n,record,old}}}}}}

def step(checks: Bool, fuel: Nat, record: S.Value, ls: S.Value, tag: Nat, n: Nat,
         read: S.Value, write: S.Value, env: G.Env) -> S.Value:
  S.bind(record,+r => S.bind(ls,+l => S.bind(write,+w => S.bind(read,+i =>
    run(checks,fuel,frame(r,l,tag,n,i,w,env))))))

def back(checks: Bool, fuel: Nat, tag: Nat, n: Nat, read: Nat, write: S.Value,
         env: G.Env, pair: S.Value) -> S.Value:
  S.chain(pair,+both => S.chain(S.first(both),+r => S.chain(S.second(both),+l =>
    step(checks,fuel,r,l,tag,n,D.tick(read),write,G.Bind{1n,l,G.Bind{0n,r,G.Bind{12n,both,env}}}))))

def column(record: S.Value, key: Nat, i: S.Value, c: Nat) -> S.Value:
  S.apply(~S.column,S.member(record,key),S.apply(~S.pair,i,S.word(c)))

def change(+record: S.Value, +key: Nat, i: S.Value, c: Nat, v: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.member(record,key),S.apply(~S.pair,i,S.apply(~S.pair,S.word(c),v))),record,key)

def logged(+checks: Bool, fuel: Nat, +record: S.Value, ls: S.Atom, tag: Nat, n: Nat,
           read: Nat, write: S.Value, id: S.Value, +env: G.Env) -> S.Value:
  back(checks,fuel,tag,n,read,write,env,send(checks,record,S.Good{ls},column(record,8n,id,0n),env))

def written(checks: Bool, fuel: Nat, +record: S.Value, ls: S.Atom, tag: Nat, n: Nat,
            read: Nat, +write: Nat, +id: S.Value, env: G.Env) -> S.Value:
  S.chain(change(record,60n,S.word(write),0n,id),+r =>
    S.chain(D.tick(write),+w => logged(checks,fuel,r,ls,tag,n,read,w,id,G.Bind{3n,w,G.Bind{0n,r,env}})))

def keep(checks: Bool, fuel: Nat, record: S.Atom, ls: S.Atom, +tag: Nat, n: Nat,
         read: Nat, write: Nat, +id: S.Value, env: G.Env) -> S.Value:
  S.chain(change(S.Good{record},8n,id,12n,S.word(tag)),+r =>
    written(checks,fuel,r,ls,tag,n,read,write,id,G.Bind{0n,r,env}))

def skipped(+record: S.Atom, +id: S.Value, tag: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},
    S.binary(S.SignedLt{},S.Exact{},column(S.Good{record},8n,id,5n),S.word(0n)),
    S.binary(S.Eq{},S.Exact{},column(S.Good{record},8n,id,12n),S.word(tag)))

def inspect(+checks: Bool, +fuel: Nat, +record: S.Atom, +ls: S.Atom, +tag: Nat, +n: Nat,
            +read: Nat, +write: Nat, +id: S.Value, +env: G.Env) -> S.Value:
  S.choose(skipped(record,id,tag),
    step(checks,fuel,S.Good{record},S.Good{ls},tag,n,D.tick(read),S.word(write),env),
    keep(checks,fuel,record,ls,tag,n,read,write,id,env))

def branch(checks: Bool, fuel: Nat, record: S.Atom, ls: S.Atom, tag: Nat, n: Nat,
           read: Nat, write: Nat, env: G.Env, value: S.Value) -> S.Value:
  S.chain(value,+v => inspect(checks,fuel,record,ls,tag,n,read,write,v,G.Bind{6n,v,env}))

def opened(+checks: Bool, +fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +ls: S.Atom,
           +tag: Nat, +n: Nat, +read: Nat, +write: Nat, +env: G.Env, test: Bool) -> S.Value:
  +owner = L.checker(vs,work,ids,tag,n)
  S.choose(S.bit(test),
    branch(checks,fuel,owner,ls,tag,n,read,write,env,
      S.within(Nat.is_lt(read,S.rows(ids)),S.word(L.cell(ids,read,0n)))),
    S.Good{S.Pair{owner,S.Pair{ls,S.Word{write}}}})

def scope(vs: Rows(), work: Rows(), ids: Rows(), ls: S.Atom, +tag: Nat, +n: Nat, read: Nat, write: Nat, tail: G.Env) -> G.Env:
  frame(S.Good{L.checker(vs,work,ids,tag,n)},S.Good{ls},tag,n,S.word(read),S.word(write),tail)

def start(+checks: Bool, +fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +ls: S.Atom,
          +tag: Nat, +n: Nat, +read: Nat, +write: Nat, +e: G.Env) ->
  {run(checks,1n+fuel,scope(vs,work,ids,ls,tag,n,read,write,e)) ==
    opened(checks,fuel,vs,work,ids,ls,tag,n,read,write,scope(vs,work,ids,ls,tag,n,read,write,e),
      Cmp.is_lt(Z.compare(read,n))) : S.Value}:
  match checks:
    case False{}: {==}
    case True{}: {==}


def Step(checks: Bool, fuel: Nat, record: S.Atom, ls: S.Atom, tag: Nat, n: Nat,
         read: Nat, write: Nat, answer: S.Atom) -> Type:
  @+env:G.Env ->
    {step(checks,fuel,S.Good{record},S.Good{ls},tag,n,D.tick(read),S.word(write),env) == S.Good{answer} : S.Value}

def forward(+checks: Bool, +fuel: Nat, +record: S.Atom, +ls: S.Atom, +tag: Nat, +n: Nat,
            +read: Nat, +write: Nat, +answer: S.Atom, tick: {D.tick(read) == S.word(1n+read) : S.Value},
            next: @+env:G.Env -> {run(checks,fuel,frame(S.Good{record},S.Good{ls},tag,n,S.word(1n+read),
                                     S.word(write),env)) == S.Good{answer} : S.Value}, +env: G.Env) ->
  {step(checks,fuel,S.Good{record},S.Good{ls},tag,n,D.tick(read),S.word(write),env) == S.Good{answer} : S.Value}:
  %Equal.sym(S.Value,D.tick(read),S.word(1n+read),tick) :
    {step(checks,fuel,S.Good{record},S.Good{ls},tag,n,_,S.word(write),env) == S.Good{answer} : S.Value}
  next(env)

def returned(+checks: Bool, +fuel: Nat, +tag: Nat, +n: Nat, +read: Nat, +write: Nat,
             +env: G.Env, +pair: S.Value, +record: S.Atom, +ls: S.Atom, +answer: S.Atom,
             ok: {pair == S.Good{S.Pair{record,ls}} : S.Value},
             next: Step(checks,fuel,record,ls,tag,n,read,write,answer)) ->
  {back(checks,fuel,tag,n,read,S.word(write),env,pair) == S.Good{answer} : S.Value}:
  %Equal.sym(S.Value,pair,S.Good{S.Pair{record,ls}},ok) :
    {back(checks,fuel,tag,n,read,S.word(write),env,_) == S.Good{answer} : S.Value}
  next(G.Bind{1n,S.Good{ls},G.Bind{0n,S.Good{record},G.Bind{12n,S.Good{S.Pair{record,ls}},env}}})

def symbol_read(+checks: Bool, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat, +first: Nat,
                +last: Nat, +count: Nat, +id: Nat, +env: G.Env, inside: {Nat.is_lt(id,S.rows(vs)) == True{} : Bool},
                ok: Tail(work,last,L.empty(last)), room: {S.safe(S.Plus{},63n,count,1n) == True{} : Bool}) ->
  {push(checks,L.checker(vs,work,ids,tag,n),L.list(first,last,count),
        column(S.Good{L.checker(vs,work,ids,tag,n)},8n,S.word(id),0n),env) ==
    S.Good{pushed(vs,work,ids,tag,n,first,last,count,L.cell(vs,id,0n),L.empty(last))} : S.Value}:
  +symbol = L.cell(vs,id,0n)
  %Equal.sym(Bool,Nat.is_lt(id,S.rows(vs)),True{},inside) :
    {push(checks,L.checker(vs,work,ids,tag,n),L.list(first,last,count),S.within(_,S.word(symbol)),env) ==
      S.Good{pushed(vs,work,ids,tag,n,first,last,count,symbol,L.empty(last))} : S.Value}
  push_ok(checks,vs,work,ids,tag,n,first,last,count,symbol,env,ok,room)

def logged_ok(+checks: Bool, +fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat,
              +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat, +id: Nat, +env: G.Env,
              inside: {Nat.is_lt(id,S.rows(vs)) == True{} : Bool}, ok: Tail(work,last,L.empty(last)),
              room: {S.safe(S.Plus{},63n,count,1n) == True{} : Bool}, +answer: S.Atom,
              next: Step(checks,fuel,L.checker(vs,L.append(work,last,L.cell(vs,id,0n),L.empty(last)),ids,tag,n),
                L.list(Bool.pick(Nat,L.empty(last),S.rows(work),first),S.rows(work),L.next(count)),tag,n,read,write,answer)) ->
  {logged(checks,fuel,S.Good{L.checker(vs,work,ids,tag,n)},L.list(first,last,count),tag,n,read,S.word(write),
          S.word(id),env) == S.Good{answer} : S.Value}:
  +owner = L.checker(vs,work,ids,tag,n)
  +ls = L.list(first,last,count)
  +fresh = L.empty(last)
  +symbol = L.cell(vs,id,0n)
  +pair = push(checks,owner,ls,column(S.Good{owner},8n,S.word(id),0n),env)
  returned(checks,fuel,tag,n,read,write,env,pair,L.checker(vs,L.append(work,last,symbol,fresh),ids,tag,n),
    L.list(Bool.pick(Nat,fresh,S.rows(work),first),S.rows(work),L.next(count)),answer,
    symbol_read(checks,vs,work,ids,tag,n,first,last,count,id,env,inside,ok,room),next)

def saw(+vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat, +id: Nat,
        inside: {Nat.is_lt(id,S.rows(vs)) == True{} : Bool}) ->
  {change(S.Good{L.checker(vs,work,ids,tag,n)},8n,S.word(id),12n,S.word(tag)) ==
    S.Good{L.checker(S.replaced(vs,id,12n,tag),work,ids,tag,n)} : S.Value}:
  +changed = S.replaced(vs,id,12n,tag)
  %Equal.sym(S.Value,S.set_row(vs,id,12n,tag),S.table(changed),Link.allowed(vs,id,12n,tag,inside)) :
    {S.update(_,S.Good{L.checker(vs,work,ids,tag,n)},8n) == S.Good{L.checker(changed,work,ids,tag,n)} : S.Value}
  {==}

def copied(+vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat, +write: Nat, +id: Nat,
           inside: {Nat.is_lt(write,S.rows(ids)) == True{} : Bool}) ->
  {change(S.Good{L.checker(vs,work,ids,tag,n)},60n,S.word(write),0n,S.word(id)) ==
    S.Good{L.checker(vs,work,S.replaced(ids,write,0n,id),tag,n)} : S.Value}:
  +changed = S.replaced(ids,write,0n,id)
  %Equal.sym(S.Value,S.set_row(ids,write,0n,id),S.table(changed),Link.allowed(ids,write,0n,id,inside)) :
    {S.update(_,S.Good{L.checker(vs,work,ids,tag,n)},60n) == S.Good{L.checker(vs,work,changed,tag,n)} : S.Value}
  {==}


def Retained(checks: Bool, fuel: Nat, +vs: Rows(), +work: Rows(), ids: Rows(), +tag: Nat, +n: Nat, read: Nat,
             write: Nat, first: Nat, +last: Nat, count: Nat, id: Nat, answer: S.Atom) -> Type:
  +fresh = L.empty(last)
  Step(checks,fuel,L.checker(vs,L.append(work,last,L.cell(vs,id,0n),fresh),ids,tag,n),
    L.list(Bool.pick(Nat,fresh,S.rows(work),first),S.rows(work),L.next(count)),tag,n,read,1n+write,answer)

def written_ok(+checks: Bool, +fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat,
               +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat, +id: Nat, +env: G.Env,
               inside: {Nat.is_lt(id,S.rows(vs)) == True{} : Bool}, here: {Nat.is_lt(write,S.rows(ids)) == True{} : Bool},
               tick: {D.tick(write) == S.word(1n+write) : S.Value}, ok: Tail(work,last,L.empty(last)),
               room: {S.safe(S.Plus{},63n,count,1n) == True{} : Bool}, +answer: S.Atom,
               next: Retained(checks,fuel,vs,work,S.replaced(ids,write,0n,id),tag,n,read,write,first,last,count,id,answer)) ->
  {written(checks,fuel,S.Good{L.checker(vs,work,ids,tag,n)},L.list(first,last,count),tag,n,read,write,S.word(id),env) ==
   S.Good{answer} : S.Value}:
  +record = L.checker(vs,work,ids,tag,n)
  +ls = L.list(first,last,count)
  +changed = S.replaced(ids,write,0n,id)
  +new : S.Value = S.Good{L.checker(vs,work,changed,tag,n)}
  +old : G.Env = G.Bind{0n,new,env}
  %Equal.sym(S.Value,change(S.Good{record},60n,S.word(write),0n,S.word(id)),new,copied(vs,work,ids,tag,n,write,id,here)) :
    {S.chain(_, +r => S.chain(D.tick(write),+w => logged(checks,fuel,r,ls,tag,n,read,w,S.word(id),
      G.Bind{3n,w,G.Bind{0n,r,env}}))) == S.Good{answer} : S.Value}
  %Equal.sym(S.Value,D.tick(write),S.word(1n+write),tick) :
    {S.chain(_, +w => logged(checks,fuel,new,ls,tag,n,read,w,S.word(id),G.Bind{3n,w,old})) == S.Good{answer} : S.Value}
  logged_ok(checks,fuel,vs,work,changed,tag,n,read,1n+write,first,last,count,id,G.Bind{3n,S.word(1n+write),old},
    inside,ok,room,answer,next)

def keep_ok(+checks: Bool, +fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat,
            +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat, +id: Nat, +env: G.Env,
            +inside: {Nat.is_lt(id,S.rows(vs)) == True{} : Bool}, here: {Nat.is_lt(write,S.rows(ids)) == True{} : Bool},
            tick: {D.tick(write) == S.word(1n+write) : S.Value}, ok: Tail(work,last,L.empty(last)),
            room: {S.safe(S.Plus{},63n,count,1n) == True{} : Bool}, +answer: S.Atom,
            next: Retained(checks,fuel,S.replaced(vs,id,12n,tag),work,S.replaced(ids,write,0n,id),tag,n,
                           read,write,first,last,count,id,answer)) ->
  {keep(checks,fuel,L.checker(vs,work,ids,tag,n),L.list(first,last,count),tag,n,read,write,S.word(id),env) ==
   S.Good{answer} : S.Value}:
  +record = L.checker(vs,work,ids,tag,n)
  +ls = L.list(first,last,count)
  +changed = S.replaced(vs,id,12n,tag)
  +new : S.Value = S.Good{L.checker(changed,work,ids,tag,n)}
  remains : {Nat.is_lt(id,S.rows(changed)) == True{} : Bool} =
    %Edit.length(vs,id,12n,tag) : {Nat.is_lt(id,_) == True{} : Bool}
    inside
  %Equal.sym(S.Value,change(S.Good{record},8n,S.word(id),12n,S.word(tag)),new,saw(vs,work,ids,tag,n,id,inside)) :
    {S.chain(_, +r => written(checks,fuel,r,ls,tag,n,read,write,S.word(id),G.Bind{0n,r,env})) == S.Good{answer} : S.Value}
  written_ok(checks,fuel,changed,work,ids,tag,n,read,write,first,last,count,id,G.Bind{0n,new,env},remains,here,tick,
    ok,room,answer,next)

def either(inactive: Bool, seen: Bool) ->
  {S.choose(S.bit(inactive),S.bit(True{}),S.bit(seen)) == S.bit(Bool.or(inactive,seen)) : S.Value}:
  match inactive:
    case True{}: {==}
    case False{}: {==}

def skip_ok(+vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat, +id: Nat,
            inside: {Nat.is_lt(id,S.rows(vs)) == True{} : Bool}) ->
  {skipped(L.checker(vs,work,ids,tag,n),S.word(id),tag) == S.bit(L.skip(vs,id,tag)) : S.Value}:
  +x = L.cell(vs,id,5n)
  +y = L.cell(vs,id,12n)
  %Equal.sym(Bool,Nat.is_lt(id,S.rows(vs)),True{},inside) :
    {S.binary(S.Or{},S.Exact{},
       S.binary(S.SignedLt{},S.Exact{},S.within(_,S.word(x)),S.word(0n)),
       S.binary(S.Eq{},S.Exact{},S.within(_,S.word(y)),S.word(tag))) == S.bit(L.skip(vs,id,tag)) : S.Value}
  either(Cmp.is_lt(Z.compare(x,0n)),Nat.is_eq(y,tag))


def snapshot(+tag: Nat, +n: Nat, result: L.CaptureResult) -> S.Atom:
  match result:
    case L.CapturedRows{vs,work,ids,write,first,last,count}:
      S.Pair{L.checker(vs,work,ids,tag,n),S.Pair{L.list(first,last,count),S.Word{write}}}

def Walk(+checks: Bool, +fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat,
         +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat) -> Type:
  @+e:G.Env ->
    {run(checks,fuel,scope(vs,work,ids,L.list(first,last,count),tag,n,read,write,e)) ==
     S.Good{snapshot(tag,n,L.scan(fuel,vs,work,ids,tag,n,read,write,first,last,count))} : S.Value}

def Advance(+checks: Bool, +fuel: Nat, +original: Rows(), +size: Nat, +tag: Nat, +n: Nat) -> Type:
  @+vs:Rows() -> @+work:Rows() -> @+ids:Rows() -> @+read:Nat -> @+write:Nat ->
  @+first:Nat -> @+last:Nat -> @+count:Nat -> @+shadow:Nat -> @+budget:Nat ->
  {Nat.is_lt(0n,fuel) == True{} : Bool} ->
  {Nat.is_lt(read,1n+n) == True{} : Bool} ->
  {Nat.is_lt(write,1n+read) == True{} : Bool} ->
  {S.rows(original) == S.rows(ids) : Nat} -> {size == S.rows(vs) : Nat} ->
  Permit(fuel,original,size,n,read,shadow) -> Permit(budget,original,size,n,write,count) ->
  Suffix(fuel,original,ids,read) -> Tail(work,last,L.empty(last)) ->
  Walk(checks,fuel,vs,work,ids,tag,n,read,write,first,last,count)

def after(+fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat, +read: Nat,
          +write: Nat, +first: Nat, +last: Nat, +count: Nat, +id: Nat, skip: Bool) -> L.CaptureResult:
  +changed = S.replaced(vs,id,12n,tag)
  +fresh = L.empty(last)
  Bool.pick(L.CaptureResult,skip,
    L.scan(fuel,vs,work,ids,tag,n,1n+read,write,first,last,count),
    L.scan(fuel,changed,L.append(work,last,L.cell(changed,id,0n),fresh),S.replaced(ids,write,0n,id),
      tag,n,1n+read,1n+write,Bool.pick(Nat,fresh,S.rows(work),first),S.rows(work),L.next(count)))

def examine(+checks: Bool, +fuel: Nat, +record: S.Atom, +ls: S.Atom, +tag: Nat, +n: Nat,
            +read: Nat, +write: Nat, id: Nat, +env: G.Env, test: Bool) -> S.Value:
  S.choose(S.bit(test),
    step(checks,fuel,S.Good{record},S.Good{ls},tag,n,D.tick(read),S.word(write),env),
    keep(checks,fuel,record,ls,tag,n,read,write,S.word(id),env))

def observed(+checks: Bool, +fuel: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +ls: S.Atom,
             +tag: Nat, +n: Nat, +read: Nat, +write: Nat, +e: G.Env,
             here: {Nat.is_lt(read,S.rows(ids)) == True{} : Bool},
             inside: {Nat.is_lt(L.cell(ids,read,0n),S.rows(vs)) == True{} : Bool}) ->
  {branch(checks,fuel,L.checker(vs,work,ids,tag,n),ls,tag,n,read,write,e,
     S.within(Nat.is_lt(read,S.rows(ids)),S.word(L.cell(ids,read,0n)))) ==
   examine(checks,fuel,L.checker(vs,work,ids,tag,n),ls,tag,n,read,write,L.cell(ids,read,0n),
     G.Bind{6n,S.word(L.cell(ids,read,0n)),e},L.skip(vs,L.cell(ids,read,0n),tag)) : S.Value}:
  +record = L.checker(vs,work,ids,tag,n)
  +id = L.cell(ids,read,0n)
  +env : G.Env = G.Bind{6n,S.word(id),e}
  +test = L.skip(vs,id,tag)
  %Equal.sym(Bool,Nat.is_lt(read,S.rows(ids)),True{},here) :
    {branch(checks,fuel,record,ls,tag,n,read,write,e,S.within(_,S.word(id))) ==
      examine(checks,fuel,record,ls,tag,n,read,write,id,env,test) : S.Value}
  %Equal.sym(S.Value,skipped(record,S.word(id),tag),S.bit(test),skip_ok(vs,work,ids,tag,n,id,inside)) :
    {S.choose(_,
       step(checks,fuel,S.Good{record},S.Good{ls},tag,n,D.tick(read),S.word(write),env),
       keep(checks,fuel,record,ls,tag,n,read,write,S.word(id),env)) ==
     examine(checks,fuel,record,ls,tag,n,read,write,id,env,test) : S.Value}
  {==}

def choose(go: Bool, +tag: Nat, +n: Nat, +yes: S.Value, +take: L.CaptureResult, +done: L.CaptureResult,
           progress: @+now:{go == True{} : Bool} -> {yes == S.Good{snapshot(tag,n,take)} : S.Value}) ->
  {S.choose(S.bit(go),yes,S.Good{snapshot(tag,n,done)}) ==
    S.Good{snapshot(tag,n,Bool.pick(L.CaptureResult,go,take,done))} : S.Value}:
  match go:
    case True{}: progress({==})
    case False{}: {==}


def retain(budget: Nat, +checks: Bool, +fuel: Nat, +original: Rows(), +size: Nat, +vs: Rows(), +work: Rows(),
           +ids: Rows(), +tag: Nat, +n: Nat, +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat,
           +id: Nat, +shadow: Nat, +env: G.Env, +small: {Z.high(63n,n) == False{} : Bool},
           still: {Nat.is_lt(0n,fuel) == True{} : Bool}, +go: {Nat.is_lt(read,n) == True{} : Bool},
           +le: {Nat.is_lt(write,1n+read) == True{} : Bool}, +length: {S.rows(original) == S.rows(ids) : Nat},
           size_ok: {size == S.rows(vs) : Nat}, inside: {Nat.is_lt(id,S.rows(vs)) == True{} : Bool},
           readable: Permit(fuel,original,size,n,1n+read,shadow),
           writable: Ready(budget,original,size,n,write,count), same: Suffix(fuel,original,ids,1n+read),
           +ok: Tail(work,last,L.empty(last)), recur: Advance(checks,fuel,original,size,tag,n)) ->
  {keep(checks,fuel,L.checker(vs,work,ids,tag,n),L.list(first,last,count),tag,n,read,write,S.word(id),env) ==
   S.Good{snapshot(tag,n,after(fuel,vs,work,ids,tag,n,read,write,first,last,count,id,False{}))} : S.Value}:
  match budget:
    case 0n: match writable:
    case 1n+ +rest:
      (here,facts) = writable
      (valid,cursor) = facts
      (room,remaining) = cursor
      (more,next_write) = remaining
      +fresh = L.empty(last)
      +changed = S.replaced(vs,id,12n,tag)
      +kept = S.replaced(ids,write,0n,id)
      +symbol = L.cell(changed,id,0n)
      +jobs = L.append(work,last,symbol,fresh)
      +head = Bool.pick(Nat,fresh,S.rows(work),first)
      +ls = L.list(head,S.rows(work),L.next(count))
      +answer = snapshot(tag,n,after(fuel,vs,work,ids,tag,n,read,write,first,last,count,id,False{}))
      enough = T.grow(write,1n+read,n,D.lt(write,1n+read,le),D.lt(read,n,go))
      available : {Nat.is_lt(write,S.rows(ids)) == True{} : Bool} =
        %length : {Nat.is_lt(write,_) == True{} : Bool} here
      next = recur(changed,jobs,kept,1n+read,1n+write,head,S.rows(work),L.next(count),shadow,rest,still,go,le,
        Edit.still(ids,write,0n,id,S.rows(original),length),Edit.still(vs,id,12n,tag,size,size_ok),
        readable,next_write,preserved(fuel,original,ids,1n+read,write,id,le,same),relinked(work,last,symbol,fresh))
      keep_ok(checks,fuel,vs,work,ids,tag,n,read,write,first,last,count,id,env,inside,available,
        D.increment(63n,write,n,enough,small),ok,room,answer,
        +tail => forward(checks,fuel,L.checker(changed,jobs,kept,tag,n),ls,tag,n,read,1n+write,answer,
          D.increment(63n,read,n,D.lt(read,n,go),small),next,tail))

def process(skip: Bool, +checks: Bool, +fuel: Nat, +original: Rows(), +size: Nat, +vs: Rows(), +work: Rows(),
            +ids: Rows(), +tag: Nat, +n: Nat, +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat,
            +id: Nat, +shadow: Nat, +budget: Nat, +env: G.Env, +small: {Z.high(63n,n) == False{} : Bool},
            still: {Nat.is_lt(0n,fuel) == True{} : Bool}, +go: {Nat.is_lt(read,n) == True{} : Bool},
            +le: {Nat.is_lt(write,1n+read) == True{} : Bool}, length: {S.rows(original) == S.rows(ids) : Nat},
            size_ok: {size == S.rows(vs) : Nat}, inside: {Nat.is_lt(id,S.rows(vs)) == True{} : Bool},
            readable: Permit(fuel,original,size,n,1n+read,shadow),
            writable: Permit(budget,original,size,n,write,count), same: Suffix(fuel,original,ids,1n+read),
            ok: Tail(work,last,L.empty(last)), recur: Advance(checks,fuel,original,size,tag,n)) ->
  {examine(checks,fuel,L.checker(vs,work,ids,tag,n),L.list(first,last,count),tag,n,read,write,id,env,skip) ==
   S.Good{snapshot(tag,n,after(fuel,vs,work,ids,tag,n,read,write,first,last,count,id,skip))} : S.Value}:
  match skip:
    case True{}:
      +answer = snapshot(tag,n,after(fuel,vs,work,ids,tag,n,read,write,first,last,count,id,True{}))
      later = R.smaller(write,1n+1n+read,A.weaken(write,1n+read,D.lt(write,1n+read,le)))
      next = recur(vs,work,ids,1n+read,write,first,last,count,shadow,budget,still,go,later,length,size_ok,
        readable,writable,same,ok)
      forward(checks,fuel,L.checker(vs,work,ids,tag,n),L.list(first,last,count),tag,n,read,write,answer,
        D.increment(63n,read,n,D.lt(read,n,go),small),next,env)
    case False{}:
      enough = T.grow(write,1n+read,n,D.lt(write,1n+read,le),D.lt(read,n,go))
      retain(budget,checks,fuel,original,size,vs,work,ids,tag,n,read,write,first,last,count,id,shadow,env,
        small,still,go,le,length,size_ok,inside,readable,writable(D.first(write,n,small,R.smaller(write,n,enough))),
        same,ok,recur)


def proceed(+checks: Bool, +fuel: Nat, +original: Rows(), +size: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(),
            +tag: Nat, +n: Nat, +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat, +shadow: Nat,
            +budget: Nat, +e: G.Env, +small: {Z.high(63n,n) == False{} : Bool}, go: {Nat.is_lt(read,n) == True{} : Bool},
            le: {Nat.is_lt(write,1n+read) == True{} : Bool}, +length: {S.rows(original) == S.rows(ids) : Nat},
            +size_ok: {size == S.rows(vs) : Nat}, readable: Ready(1n+fuel,original,size,n,read,shadow),
            writable: Permit(budget,original,size,n,write,count), same: Suffix(1n+fuel,original,ids,read),
            ok: Tail(work,last,L.empty(last)), recur: Advance(checks,fuel,original,size,tag,n)) ->
  {branch(checks,fuel,L.checker(vs,work,ids,tag,n),L.list(first,last,count),tag,n,read,write,e,
     S.within(Nat.is_lt(read,S.rows(ids)),S.word(L.cell(ids,read,0n)))) ==
   S.Good{snapshot(tag,n,after(fuel,vs,work,ids,tag,n,read,write,first,last,count,L.cell(ids,read,0n),
                               L.skip(vs,L.cell(ids,read,0n),tag)))} : S.Value}:
  (index,facts) = readable
  (valid,cursor) = facts
  (room,remaining) = cursor
  (still,next_read) = remaining
  (item,suffix) = same
  +record = L.checker(vs,work,ids,tag,n)
  +ls = L.list(first,last,count)
  +id = L.cell(ids,read,0n)
  +skip = L.skip(vs,id,tag)
  +env : G.Env = G.Bind{6n,S.word(id),e}
  here : {Nat.is_lt(read,S.rows(ids)) == True{} : Bool} =
    %length : {Nat.is_lt(read,_) == True{} : Bool} index
  +inside : {Nat.is_lt(id,S.rows(vs)) == True{} : Bool} =
    %size_ok : {Nat.is_lt(id,_) == True{} : Bool}
    %item : {Nat.is_lt(_,size) == True{} : Bool}
    valid
  +before = branch(checks,fuel,record,ls,tag,n,read,write,e,S.within(Nat.is_lt(read,S.rows(ids)),S.word(id)))
  +middle = examine(checks,fuel,record,ls,tag,n,read,write,id,env,skip)
  +answer = snapshot(tag,n,after(fuel,vs,work,ids,tag,n,read,write,first,last,count,id,skip))
  Equal.trans(S.Value,before,middle,S.Good{answer},observed(checks,fuel,vs,work,ids,ls,tag,n,read,write,e,here,inside),
    process(skip,checks,fuel,original,size,vs,work,ids,tag,n,read,write,first,last,count,id,L.next(shadow),budget,env,
      small,still,go,le,length,size_ok,inside,next_read,writable,suffix,ok,recur))

def one(+checks: Bool, +fuel: Nat, +original: Rows(), +size: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(),
        +tag: Nat, +n: Nat, +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat, +shadow: Nat, +budget: Nat,
        +small: {Z.high(63n,n) == False{} : Bool}, within: {Nat.is_lt(read,1n+n) == True{} : Bool},
        le: {Nat.is_lt(write,1n+read) == True{} : Bool}, length: {S.rows(original) == S.rows(ids) : Nat},
        size_ok: {size == S.rows(vs) : Nat}, readable: Permit(1n+fuel,original,size,n,read,shadow),
        writable: Permit(budget,original,size,n,write,count), same: Suffix(1n+fuel,original,ids,read),
        ok: Tail(work,last,L.empty(last)), recur: Advance(checks,fuel,original,size,tag,n), +e: G.Env) ->
  {run(checks,1n+fuel,scope(vs,work,ids,L.list(first,last,count),tag,n,read,write,e)) ==
     S.Good{snapshot(tag,n,L.scan(1n+fuel,vs,work,ids,tag,n,read,write,first,last,count))} : S.Value}:
  +ls = L.list(first,last,count)
  +env = scope(vs,work,ids,ls,tag,n,read,write,e)
  +id = L.cell(ids,read,0n)
  +skip = L.skip(vs,id,tag)
  +record = L.checker(vs,work,ids,tag,n)
  +test = Cmp.is_lt(Z.compare(read,n))
  +yes = branch(checks,fuel,record,ls,tag,n,read,write,env,S.within(Nat.is_lt(read,S.rows(ids)),S.word(id)))
  +take = after(fuel,vs,work,ids,tag,n,read,write,first,last,count,id,skip)
  +done : L.CaptureResult = L.CapturedRows{vs,work,ids,write,first,last,count}
  +answer = snapshot(tag,n,L.scan(1n+fuel,vs,work,ids,tag,n,read,write,first,last,count))
  Equal.trans(S.Value,run(checks,1n+fuel,env),opened(checks,fuel,vs,work,ids,ls,tag,n,read,write,env,test),
    S.Good{answer},start(checks,fuel,vs,work,ids,ls,tag,n,read,write,e),choose(test,tag,n,yes,take,done,
      +go => proceed(checks,fuel,original,size,vs,work,ids,tag,n,read,write,first,last,count,shadow,budget,env,
        small,R.smaller(read,n,active(read,n,small,D.lt(read,1n+n,within),go)),le,length,size_ok,readable(go),
        writable,same,ok,recur)))

def advance(fuel: Nat, +checks: Bool, +original: Rows(), +size: Nat, +tag: Nat, +n: Nat,
            +small: {Z.high(63n,n) == False{} : Bool}, +vs: Rows(), +work: Rows(), +ids: Rows(), +read: Nat,
            +write: Nat, +first: Nat, +last: Nat, +count: Nat, +shadow: Nat, +budget: Nat,
            still: {Nat.is_lt(0n,fuel) == True{} : Bool}, within: {Nat.is_lt(read,1n+n) == True{} : Bool},
            le: {Nat.is_lt(write,1n+read) == True{} : Bool}, length: {S.rows(original) == S.rows(ids) : Nat},
            size_ok: {size == S.rows(vs) : Nat}, readable: Permit(fuel,original,size,n,read,shadow),
            writable: Permit(budget,original,size,n,write,count), same: Suffix(fuel,original,ids,read),
            ok: Tail(work,last,L.empty(last))) ->
  Walk(checks,fuel,vs,work,ids,tag,n,read,write,first,last,count):
  match fuel:
    case 0n:
      Empty.absurd(Walk(checks,0n,vs,work,ids,tag,n,read,write,first,last,count),E.conflict(still))
    case 1n+ +rest:
      +e => one(checks,rest,original,size,vs,work,ids,tag,n,read,write,first,last,count,shadow,budget,small,
        within,le,length,size_ok,readable,writable,same,ok,
        +v => +j => +xs => +i => +w => +a => +b => +c => +s => +k =>
        left => fits => order => len => rows => reads => writes => suffix => last_ok =>
          advance(rest,checks,original,size,tag,n,small,v,j,xs,i,w,a,b,c,s,k,left,fits,order,len,rows,reads,writes,suffix,last_ok),
        e)


# Unpack the loop result and install the final write cursor. The table
# itself keeps its original size, including any unused suffix.
def commit(value: S.Value) -> S.Value:
  S.bind(S.bind(value,+row => S.bind(S.first(row),+record =>
    S.bind(S.first(S.second(row)),+ls => S.bind(S.second(S.second(row)),+write =>
      S.apply(~S.pair,record,S.apply(~S.pair,ls,write)))))),
    +pair => S.bind(S.first(pair),+record => S.bind(S.first(S.second(pair)),+ls =>
      S.bind(S.second(S.second(pair)),+write =>
        S.chain(S.update(write,record,90n),+out => S.apply(~S.pair,out,ls))))))

def committed(+tag: Nat, +n: Nat, done: L.CaptureResult) ->
  {commit(S.Good{snapshot(tag,n,done)}) == S.Good{L.result(tag,done)} : S.Value}:
  match done:
    case L.CapturedRows{vs,work,ids,write,first,last,count}: {==}

def base(+owner: S.Value, +tag: S.Value, +old: G.Env) -> G.Env:
  G.Bind{3n,S.word(0n),G.Bind{2n,tag,G.Bind{0n,owner,old}}}

# Rebuild the entry path with an arbitrary loop body. The caller can
# establish preparation independently of evaluating the entry bindings.
def prefix(expr: G.Expr, +walk: G.Expr) -> G.Expr:
  match expr:
    case G.Block{x}: G.Block{prefix(x,walk)}
    case G.Let{14n,value,rest}: G.Let{14n,prefix(value,walk),rest}
    case G.Let{13n,value,rest}: G.Let{13n,prefix(value,walk),rest}
    case G.Let{i,value,rest}: G.Let{i,value,prefix(rest,walk)}
    case G.LimitedRows{owner,key,body}: G.Expanded{walk}
    case other: other

def entered(walk: G.Expr, +owner: S.Value, +ls: S.Atom, +tag: S.Value, old: G.Env) -> S.Value:
  +n = S.member(owner,90n)
  +env = base(owner,tag,old)
  S.seq(owner,S.seq(tag,S.seq(n,G.execute(walk,G.Bind{5n,n,G.Bind{4n,S.word(0n),G.Bind{3n,S.word(0n),
    G.Bind{2n,tag,G.Bind{1n,S.Good{ls},G.Bind{0n,owner,env}}}}}},S.Exact{}))))

def opening(walk: G.Expr, record: S.Atom, ls: S.Atom, old: G.Env, tick: S.Value) -> S.Value:
  S.chain(S.update(tick,S.Good{record},87n),+owner =>
    S.chain(S.member(owner,87n),+tag => commit(entered(walk,owner,ls,tag,old))))

def begin(checks: Bool, fuel: Nat, record: S.Atom, ls: S.Atom, old: G.Env, tick: S.Value) -> S.Value:
  opening(G.descend(fuel,0n,inner(tree(checks))),record,ls,old,tick)

def prepared(+checks: Bool, vs: Rows(), work: Rows(), +ids: Rows(), clock: Nat, n: Nat,
             first: Nat, last: Nat, count: Nat) ->
  {G.prepare(tree(checks),C.inputs(vs,work,ids,clock,n,first,last,count)) ==
    prefix(C.tree(),G.descend(1n+S.rows(ids),0n,inner(tree(checks)))) : G.Expr}:
  match checks:
    case True{}: {==}
    case False{}: {==}

def starts(+walk: G.Expr, +vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat,
           +first: Nat, +last: Nat, +count: Nat) ->
  {G.execute(prefix(C.tree(),walk),C.inputs(vs,work,ids,clock,n,first,last,count),S.Exact{}) ==
    opening(walk,L.checker(vs,work,ids,clock,n),L.list(first,last,count),
      C.inputs(vs,work,ids,clock,n,first,last,count),D.tick(clock)) : S.Value}:
  {==}

def begins(+checks: Bool, +vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat,
           +first: Nat, +last: Nat, +count: Nat) ->
  {G.eval(tree(checks),C.inputs(vs,work,ids,clock,n,first,last,count),S.Exact{}) ==
    begin(checks,1n+S.rows(ids),L.checker(vs,work,ids,clock,n),L.list(first,last,count),
      C.inputs(vs,work,ids,clock,n,first,last,count),D.tick(clock)) : S.Value}:
  +old = C.inputs(vs,work,ids,clock,n,first,last,count)
  +fuel : Nat = 1n+S.rows(ids)
  +walk = G.descend(fuel,0n,inner(tree(checks)))
  %Equal.sym(G.Expr,G.prepare(tree(checks),old),prefix(C.tree(),walk),
    prepared(checks,vs,work,ids,clock,n,first,last,count)) :
    {G.execute(_,old,S.Exact{}) == begin(checks,fuel,L.checker(vs,work,ids,clock,n),
       L.list(first,last,count),old,D.tick(clock)) : S.Value}
  starts(walk,vs,work,ids,clock,n,first,last,count)

def completed(+checks: Bool, +vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat, +first: Nat,
              +last: Nat, +count: Nat, safe: {S.safe(S.Plus{},63n,clock,1n) == True{} : Bool},
              walk: Walk(checks,1n+S.rows(ids),vs,work,ids,L.next(clock),n,0n,0n,first,last,count)) ->
  {G.eval(tree(checks),C.inputs(vs,work,ids,clock,n,first,last,count),S.Exact{}) ==
    S.Good{L.result(L.next(clock),L.scan(1n+S.rows(ids),vs,work,ids,L.next(clock),n,0n,0n,first,last,count))} : S.Value}:
  +old = C.inputs(vs,work,ids,clock,n,first,last,count)
  +tag = L.next(clock)
  +record = L.checker(vs,work,ids,clock,n)
  +owner = L.checker(vs,work,ids,tag,n)
  +ls = L.list(first,last,count)
  +env = base(S.Good{owner},S.word(tag),old)
  +fuel : Nat = 1n+S.rows(ids)
  +done = L.scan(fuel,vs,work,ids,tag,n,0n,0n,first,last,count)
  +out : S.Value = S.Good{L.result(tag,done)}
  %Equal.sym(S.Value,G.eval(tree(checks),old,S.Exact{}),begin(checks,fuel,record,ls,old,D.tick(clock)),
      begins(checks,vs,work,ids,clock,n,first,last,count)) : {_ == out : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,clock,1n),True{},safe) :
    {begin(checks,fuel,record,ls,old,S.checked(_,tag)) == out : S.Value}
  %Equal.sym(S.Value,run(checks,fuel,scope(vs,work,ids,ls,tag,n,0n,0n,env)),S.Good{snapshot(tag,n,done)},walk(env)) :
    {commit(_) == out : S.Value}
  committed(tag,n,done)


# No list or variable read is needed when the signed count is at most zero.
def stopped(+checks: Bool, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat,
            +first: Nat, +last: Nat, +count: Nat, test: {Cmp.is_lt(Z.compare(0n,n)) == False{} : Bool}, +e: G.Env) ->
  {run(checks,1n+S.rows(ids),scope(vs,work,ids,L.list(first,last,count),tag,n,0n,0n,e)) ==
    S.Good{snapshot(tag,n,L.scan(1n+S.rows(ids),vs,work,ids,tag,n,0n,0n,first,last,count))} : S.Value}:
  +ls = L.list(first,last,count)
  +env = scope(vs,work,ids,ls,tag,n,0n,0n,e)
  +fuel = S.rows(ids)
  +go = Cmp.is_lt(Z.compare(0n,n))
  +id = L.cell(ids,0n,0n)
  +done : L.CaptureResult = L.CapturedRows{vs,work,ids,0n,first,last,count}
  +take = after(fuel,vs,work,ids,tag,n,0n,0n,first,last,count,id,L.skip(vs,id,tag))
  %Equal.sym(S.Value,run(checks,1n+fuel,env),opened(checks,fuel,vs,work,ids,ls,tag,n,0n,0n,env,go),
      start(checks,fuel,vs,work,ids,ls,tag,n,0n,0n,e)) :
    {_ == S.Good{snapshot(tag,n,L.scan(1n+fuel,vs,work,ids,tag,n,0n,0n,first,last,count))} : S.Value}
  %Equal.sym(Bool,go,False{},test) :
    {opened(checks,fuel,vs,work,ids,ls,tag,n,0n,0n,env,_) ==
     S.Good{snapshot(tag,n,Bool.pick(L.CaptureResult,_,take,done))} : S.Value}
  {==}

def left(b: Bool, v: S.Value, ok: {S.choose(S.bit(b),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool},
        %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : P.Assert(_) Unit{})

def right(b: Bool, +v: S.Value, ok: {S.choose(S.bit(b),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {v == S.bit(True{}) : S.Value}:
  match b:
    case True{}: ok
    case False{}:
      Empty.absurd({v == S.bit(True{}) : S.Value},
        %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : P.Assert(_) Unit{})

def asks(fresh: Bool, inside: Bool, scan: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.choose(S.bit(fresh),S.bit(True{}),S.bit(inside)),scan)

def available(fresh: Bool, +work: Rows(), +last: Nat, +scan: S.Value,
              ok: {asks(fresh,Nat.is_lt(last,S.rows(work)),scan) == S.bit(True{}) : S.Value}) ->
  Tail(work,last,fresh):
  match fresh:
    case True{}: {==}
    case False{}: tail(work,last,False{},left(Nat.is_lt(last,S.rows(work)),scan,ok))

def validated(fresh: Bool, +inside: Bool, +scan: S.Value,
              ok: {asks(fresh,inside,scan) == S.bit(True{}) : S.Value}) ->
  {scan == S.bit(True{}) : S.Value}:
  match fresh:
    case True{}: ok
    case False{}: right(inside,scan,ok)

def query(+vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat, +first: Nat, +last: Nat, +count: Nat) -> S.Value:
  guard(1n+S.rows(ids),before(vs,work,ids,clock,n,L.list(first,last,count),0n,count,
    C.inputs(vs,work,ids,clock,n,first,last,count)))

def permitted(+vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat, +first: Nat, +last: Nat, +count: Nat,
              small: {Z.high(63n,n) == False{} : Bool},
              ok: {query(vs,work,ids,clock,n,first,last,count) == S.bit(True{}) : S.Value}) ->
  Permit(1n+S.rows(ids),ids,S.rows(vs),n,0n,count):
  +e = C.inputs(vs,work,ids,clock,n,first,last,count)
  +ls = L.list(first,last,count)
  +test = query(vs,work,ids,clock,n,first,last,count)
  now => ready(1n+S.rows(ids),vs,work,ids,clock,n,ls,0n,count,e,small,Unit{},now,
    %Equal.sym(S.Value,test,S.bit(True{}),ok) : P.Assert(_) Unit{})

def route(go: Bool, +checks: Bool, +vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat,
          +first: Nat, +last: Nat, +count: Nat, active: {Cmp.is_lt(Z.compare(0n,n)) == go : Bool},
          +ok: {S.choose(S.bit(go),asks(L.empty(last),Nat.is_lt(last,S.rows(work)),
             query(vs,work,ids,clock,n,first,last,count)),S.bit(True{})) == S.bit(True{}) : S.Value}) ->
  Walk(checks,1n+S.rows(ids),vs,work,ids,L.next(clock),n,0n,0n,first,last,count):
  match go:
    case False{}: +e => stopped(checks,vs,work,ids,L.next(clock),n,first,last,count,active,e)
    case True{}:
      +small = clear(Z.high(63n,n),n,active)
      +test = query(vs,work,ids,clock,n,first,last,count)
      +valid = validated(L.empty(last),Nat.is_lt(last,S.rows(work)),test,ok)
      +fuel : Nat = 1n+S.rows(ids)
      advance(fuel,checks,ids,S.rows(vs),L.next(clock),n,small,vs,work,ids,0n,0n,first,last,count,count,fuel,
        {==},{==},{==},{==},{==},
        permitted(vs,work,ids,clock,n,first,last,count,small,valid),
        permitted(vs,work,ids,clock,n,first,last,count,small,valid),
        untouched(fuel,ids,0n),available(L.empty(last),work,last,test,ok))

def execute(+checks: Bool, +vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat, +first: Nat,
            +last: Nat, +count: Nat,
            +ok: {G.eval(Req.entry(),C.inputs(vs,work,ids,clock,n,first,last,count),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(checks),C.inputs(vs,work,ids,clock,n,first,last,count),S.Exact{}) ==
    S.Good{L.result(L.next(clock),L.scan(1n+S.rows(ids),vs,work,ids,L.next(clock),n,0n,0n,first,last,count))} : S.Value}:
  +safe = S.safe(S.Plus{},63n,clock,1n)
  +go = Cmp.is_lt(Z.compare(0n,n))
  +test = query(vs,work,ids,clock,n,first,last,count)
  +rest = S.choose(S.bit(go),asks(L.empty(last),Nat.is_lt(last,S.rows(work)),test),S.bit(True{}))
  completed(checks,vs,work,ids,clock,n,first,last,count,left(safe,rest,ok),
    route(go,checks,vs,work,ids,clock,n,first,last,count,{==},right(safe,rest,ok)))


def translation(+vs: Rows(), +work: Rows(), +ids: Rows(), +clock: Nat, +n: Nat, +first: Nat, +last: Nat, +count: Nat) ->
  {M.run(vs,work,ids,clock,n,first,last,count) ==
   G.eval(C.tree(),C.inputs(vs,work,ids,clock,n,first,last,count),S.Exact{}) : S.Value}:
  Agreement.translation(vs,work,ids,clock,n,first,last,count)

def L.captured(vs,work,ids,clock,n,first,last,count,ok):
  +vs = vs
  +work = work
  +ids = ids
  +clock = clock
  +n = n
  +first = first
  +last = last
  +count = count
  +input = C.inputs(vs,work,ids,clock,n,first,last,count)
  +tag = L.next(clock)
  +done = L.scan(1n+S.rows(ids),vs,work,ids,tag,n,0n,0n,first,last,count)
  Equal.trans(S.Value,M.run(vs,work,ids,clock,n,first,last,count),G.eval(C.tree(),input,S.Exact{}),
    S.Good{L.result(tag,done)},translation(vs,work,ids,clock,n,first,last,count),execute(False{},vs,work,ids,clock,n,first,last,count,ok))

def Safety.calls(vs,work,ids,clock,n,first,last,count,ok):
  +vs = vs
  +work = work
  +ids = ids
  +clock = clock
  +n = n
  +first = first
  +last = last
  +count = count
  +ok = ok
  +input = C.inputs(vs,work,ids,clock,n,first,last,count)
  +tag = L.next(clock)
  +done = L.scan(1n+S.rows(ids),vs,work,ids,tag,n,0n,0n,first,last,count)
  +value : S.Value = S.Good{L.result(tag,done)}
  Equal.trans(S.Value,G.eval(tree(True{}),input,S.Exact{}),value,G.eval(C.tree(),input,S.Exact{}),
    execute(True{},vs,work,ids,clock,n,first,last,count,ok),
    Equal.sym(S.Value,G.eval(C.tree(),input,S.Exact{}),value,execute(False{},vs,work,ids,clock,n,first,last,count,ok)))

def Safety.total(vs,work,ids,clock,n,first,last,count,ok):
  +vs = vs
  +work = work
  +ids = ids
  +clock = clock
  +n = n
  +first = first
  +last = last
  +count = count
  +tag = L.next(clock)
  (L.result(tag,L.scan(1n+S.rows(ids),vs,work,ids,tag,n,0n,0n,first,last,count)),L.captured(vs,work,ids,clock,n,first,last,count,ok))

def Safety.satisfiable():
  ([[]],([[]],([[]],(0n,(1n,(0n,(0n,(1n,{==}))))))))
