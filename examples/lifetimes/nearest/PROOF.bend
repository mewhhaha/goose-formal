import Base
import ./NearestCalls.bend as Calls
import ./LoopAgreement.bend as Agreement
import ./Capture.bend as C
import ./Goose.bend as G
import ./Nearest.bend as N
import ./LAWS.bend as L
import ./Model.bend as M
import ./Semantics.bend as S
import ./Safety.bend as Safety
import ./Signed.bend as Z
import ./Token.bend as Tk

# The inlined helper returns its final cursor with its updated record.
# Only the frames column goes back into the caller's receiver.
def pack(+xs: N.Rows(), +e: Nat, a: S.Value, v: S.Value) -> S.Value:
  S.bind(S.bind(v,+p => S.bind(S.first(p),+r => S.bind(S.second(p),+i =>
    S.apply(~S.pair,S.member(r,9n),i)))),+q =>
    S.bind(S.update(S.first(q),N.record(xs,e),9n),+r =>
      S.bind(S.second(q),+i => S.apply(~S.pair,a,r))))

def joined(+xs: N.Rows(), +e: Nat, +frame: Nat, value: S.Value) -> S.Value:
  S.bind(S.bind(value,+p => S.bind(S.first(p),+i => S.bind(S.second(p),+v => S.apply(~S.pair,i,v)))),+v =>
    S.bind(S.first(v),+stop => S.bind(S.second(v),+a =>
      pack(xs,e,a,M.loop1_1(1n+S.rows(xs),N.record(xs,e),S.word(frame),stop,a,v,S.word(frame))))))

def Answer(+xs: N.Rows(), +e: Nat, +v: S.Value) -> Type:
  (&a:Nat -> (&ys:N.Rows() -> ({v == S.Good{L.result(ys,e,a)} : S.Value} & L.Preserved(xs,ys))))

def finish(+xs: N.Rows(), +e: Nat, +a: Nat, +v: S.Value, complete: N.Complete(v,e,a,xs)) ->
  Answer(xs,e,pack(xs,e,S.word(a),v)):
  (+ys,post) = complete
  (+i,pair) = post
  (same,stable) = pair
  %Equal.sym(S.Value,v,N.done(ys,e,a,i),same) : Answer(xs,e,pack(xs,e,S.word(a),_))
  (a,(ys,({==},stable)))

def continue_from(+xs: N.Rows(), +e: Nat, +frame: Nat, +v: S.Value, found: N.Found(1n+S.rows(xs),xs,frame,v)) ->
  Answer(xs,e,joined(xs,e,frame,v)):
  (+stop,rest) = found
  (+a,evidence) = rest
  (same,way) = evidence
  %Equal.sym(S.Value,v,N.pair(stop,a),same) : Answer(xs,e,joined(xs,e,frame,_))
  finish(xs,e,a,N.fill(1n+S.rows(xs),xs,e,frame,xs,stop,a,frame),
    N.populate(1n+S.rows(xs),xs,e,frame,xs,stop,a,frame,way))

def wrap(v: S.Value) -> S.Value:
  S.chain(v,+p => S.chain(S.second(p),+r => S.apply(~S.pair,S.first(p),r)))

def wrapped(+xs: N.Rows(), +e: Nat, +v: S.Value, answer: Answer(xs,e,v)) -> Answer(xs,e,wrap(v)):
  (+a,done) = answer
  (+ys,evidence) = done
  (same,stable) = evidence
  %Equal.sym(S.Value,v,S.Good{L.result(ys,e,a)},same) : Answer(xs,e,wrap(_))
  (a,(ys,({==},stable)))

def hit(xs: N.Rows(), e: Nat, a: Nat) -> S.Value:
  S.Good{L.result(xs,e,a)}

def same(+xs: N.Rows(), +e: Nat, +a: Nat) -> Answer(xs,e,hit(xs,e,a)):
  (a,(xs,({==},({==},+i => +k => +p => +q => {==}))))

def choose(+xs: N.Rows(), +e: Nat, +i: Nat, +a: Nat, +v: S.Value, rec: Bool, cached: Bool, answer: Answer(xs,e,v)) ->
  Answer(xs,e,S.choose(S.bit(rec),hit(xs,e,i),S.choose(S.bit(cached),hit(xs,e,a),wrap(v)))):
  match rec cached:
    case True{} _: same(xs,e,i)
    case False{} True{}: same(xs,e,a)
    case False{} False{}: wrapped(xs,e,v,answer)

def fast(+xs: N.Rows(), +e: Nat, +i: Nat, v: S.Value, order: Cmp, valid: Bool) -> S.Value:
  +r = N.record(xs,e)
  +item = S.within(valid,S.Good{S.Row{S.row_at(xs,i)}})
  S.choose(S.bit(Cmp.is_le(order)),hit(xs,e,0n),
    S.chain(S.second(S.apply(~S.pair,item,S.word(i))),+j =>
      S.choose(S.binary(S.Ne{},S.Exact{},N.column(xs,j,27n),S.word(0n)),hit(xs,e,i),
        S.choose(S.binary(S.Eq{},S.Exact{},N.column(xs,j,33n),S.word(e)),
          S.apply(~S.pair,N.column(xs,j,34n),r),wrap(v)))))

def lookup(+xs: N.Rows(), +e: Nat, +i: Nat, v: S.Value, +valid: Bool) -> S.Value:
  +row = S.row_at(xs,i)
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(valid,S.word(S.cell(row,27n))),S.word(0n)),hit(xs,e,i),
    S.choose(S.binary(S.Eq{},S.Exact{},S.within(valid,S.word(S.cell(row,33n))),S.word(e)),
      S.apply(~S.pair,S.within(valid,S.word(S.cell(row,34n))),N.record(xs,e)),wrap(v)))

def early(+xs: N.Rows(), +e: Nat, +i: Nat, +v: S.Value, +order: Cmp, +valid: Bool, old: G.Env,
          inside: {N.here(xs,i) == valid : Bool},
          ok: {N.ask(S.rows(xs),xs,e,i,i,old,Cmp.is_gt(order),valid) == S.bit(True{}) : S.Value},
          answer: Answer(xs,e,v)) -> Answer(xs,e,fast(xs,e,i,v,order,valid)):
  match order valid:
    case LT{} _: same(xs,e,0n)
    case EQ{} _: same(xs,e,0n)
    case GT{} False{}: Empty.absurd(Answer(xs,e,S.Fault{}),Tk.yes(S.bit(False{}),ok))
    case GT{} True{}:
      +r = S.row_at(xs,i)
      %Equal.sym(Bool,N.here(xs,i),True{},inside) : Answer(xs,e,lookup(xs,e,i,v,_))
      choose(xs,e,i,S.cell(r,34n),v,Nat.is_ne(S.cell(r,27n),0n),Nat.is_eq(S.cell(r,33n),e),answer)

def L.preserves(xs,epoch,frame,ok):
  +xs = xs
  +epoch = epoch
  +frame = frame
  +ok = ok
  +i = S.bits64(frame)
  +fuel : Nat = 1n+S.rows(xs)
  +v = N.search(fuel,xs,epoch,i,i)
  +env = C.inputs(xs,epoch,frame)
  early(xs,epoch,i,joined(xs,epoch,i,v),Z.compare(i,0n),N.here(xs,i),env,{==},ok,
    continue_from(xs,epoch,i,v,N.discover(fuel,xs,epoch,i,i,env,ok)))

def result(+xs: N.Rows(), +e: Nat, +v: S.Value, answer: Answer(xs,e,v)) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (a,finished) = answer
  (ys,evidence) = finished
  (same,stable) = evidence
  (L.result(ys,e,a),same)

def Safety.total(xs,epoch,frame,ok):
  +xs = xs
  +epoch = epoch
  +frame = frame
  result(xs,epoch,M.run(xs,epoch,frame),L.preserves(xs,epoch,frame,ok))

def Safety.calls(xs,epoch,frame,ok):
  Calls.safe(xs,epoch,frame,ok)

def Safety.satisfiable():
  ([[0n],[0n,0n]],(1n,(1n,{==})))

def translation(+xs: N.Rows(), +e: Nat, +frame: Nat) ->
  {M.run(xs,e,frame) == G.eval(C.tree(),C.inputs(xs,e,frame),S.Exact{}) : S.Value}:
  Agreement.translation(xs,e,frame)
