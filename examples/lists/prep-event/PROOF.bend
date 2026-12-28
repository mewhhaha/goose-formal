import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./ListLinks.bend as Links
import ./LoanEvent.bend as E
import ./Model.bend as M
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def gate(write: Bool,present: Bool,room: Bool) -> S.Value:
  S.choose(S.bit(write),S.choose(S.bit(present),S.bit(room),S.bit(False{})),S.bit(True{}))

def combine(rec: S.Value,+change: S.Value) -> S.Value:
  S.bind(rec,+r => S.apply(~S.pair,r,change))

def post(write: Bool,full: S.Value,+rec: S.Value,change: S.Value) -> S.Value:
  S.choose(S.bit(write),S.chain(change,+v => combine(rec,v)),full)

def update(+i: Nat,b: Bool,room: Bool) -> S.Value:
  S.update(S.checked(room,S.sum(64n,i,1n)),S.Good{E.owner(i,b)},7n)

def full(i: Nat,xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Pair{E.owner(i,True{}),S.Table{xs}}}

def checked(+write: Bool,+present: Bool,+room: Bool,+i: Nat,+b: Bool,+xs: List<&2,List<&2,Nat>>,+v: Nat,
            ok: T.Active(gate(write,present,room))) ->
  {post(write,full(i,xs),update(i,b,room),S.within(present,S.table(S.replaced(xs,i,0n,v)))) ==
    S.Good{E.result(write,i,b,xs,v)} : S.Value}:
  match write present room:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: match ok:
    case True{} False{} _: match ok:
    case False{} _ _: {==}

def L.post(i,b,xs,tag,id,ok):
  +i = i
  +b = b
  +xs = xs
  +v = E.event(tag,id)
  +write = Cmp.is_lt(Z.compare(i,S.rows(xs)))
  +present = Nat.is_lt(i,S.rows(xs))
  +room = S.safe(S.Plus{},63n,i,1n)
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(present,S.table(S.replaced(xs,i,0n,v))),
    Links.edit(xs,i,0n,v)) :
    {post(write,full(i,xs),update(i,b,room),_) == S.Good{E.result(write,i,b,xs,v)} : S.Value}
  checked(write,present,room,i,b,xs,v,T.yes(gate(write,present,room),ok))

def Safety.total(i,b,xs,tag,id,ok):
  +i = i
  +b = b
  +xs = xs
  +tag = tag
  +id = id
  (E.after(i,b,xs,tag,id),L.post(i,b,xs,tag,id,ok))

def Safety.satisfiable():
  (0n,False{},[[0n]],0n,0n,{==})

# The two readers bind the result of the indexed assignment in different
# ways. A fault from this assignment must stop both before the increment.
def bound(+write: Bool,+overflow: S.Value,+rec: S.Value,+change: S.Value) ->
  {post(write,overflow,rec,change) ==
    S.choose(S.bit(write),S.bind(change,+x => combine(rec,x)),overflow) : S.Value}:
  match change:
    case S.Good{a}: {==}
    case S.Fault{}: {==}

def translation(+i: Nat,+b: Bool,+xs: List<&2,List<&2,Nat>>,+tag: Nat,+id: Nat) ->
  {M.run(i,b,xs,tag,id) == G.eval(C.tree(),C.inputs(i,b,xs,tag,id),S.Exact{}) : S.Value}:
  bound(Cmp.is_lt(Z.compare(i,S.rows(xs))),full(i,xs),update(i,b,S.safe(S.Plus{},63n,i,1n)),
    S.set_row(xs,i,0n,E.event(tag,id)))
