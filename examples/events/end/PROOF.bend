import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Event.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

# Store both outputs of the writer, then remove the label.
def stored(out: S.Value, +on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>) -> S.Value:
  +record = S.put(0n,S.table(events),S.put(1n,S.bit(on),S.put(2n,S.buffer(code),S.put(6n,S.table(labels),S.blank()))))
  S.chain(out,+out => S.chain(S.update(S.first(out),record,0n),+f =>
    S.chain(S.update(S.settle(S.second(out)),f,2n),+f => S.chain(S.update(S.drop_row(S.member(f,6n)),f,6n),+f => f))))

# The rest of the function after the event row was built.
def finished(rows: S.Value, +on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>) -> S.Value:
  stored(S.apply(~S.pair,rows,S.Good{S.Buffer{code,[11n]}}),on,events,code,labels)

def nonempty(+code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>) -> S.Value:
  E.both(E.fits(S.count(code)),Nat.is_lt(0n,S.rows(labels)))

def built(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>) -> S.Value:
  E.build(events,S.cast32(S.Exact{},S.word(S.count(code))),S.word(0n),E.cast8(11n))

def recorded(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, fits: {S.bit(E.fits(S.count(code))) == S.bit(True{}) : S.Value}) ->
  {built(events,code) == S.Good{E.recorded(events,True{},code,11n,0n)} : S.Value}:
  E.checked(events,code,11n,0n,(fits,({==},{==})))

# Without a label the condition fails.
def absent(+a: Bool, +out: S.Value, +to: S.Value, ok: T.Active(E.both(a,False{}))) -> {out == to : S.Value}:
  match a:
    case True{}: match ok:
    case False{}: match ok:

# With a label the condition is the one on the length.
def fits(+a: Bool, ok: T.Active(E.both(a,True{}))) -> {S.bit(a) == S.bit(True{}) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: match ok:

def closed(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +h: List<&2,Nat>, +t: List<&2,List<&2,Nat>>,
           fits: {S.bit(E.fits(S.count(code))) == S.bit(True{}) : S.Value}) ->
  {Model.run(events,on,code,h <> t) == S.Good{L.ended(events,on,code,h <> t)} : S.Value}:
  match on:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(S.Value,built(events,code),S.Good{E.recorded(events,True{},code,11n,0n)},recorded(events,code,fits)) :
        {finished(_,True{},events,code,h <> t) == S.Good{L.ended(events,True{},code,h <> t)} : S.Value}
      {==}

def L.end(events,on,code,labels,ok):
  match labels:
    case Nil{}:
      +events = events
      +on = on
      +code = code
      absent(E.fits(S.count(code)),Model.run(events,on,code,Nil{}),S.Good{L.ended(events,on,code,Nil{})},
        T.yes(nonempty(code,Nil{}),ok))
    case +h <> +t:
      +code = code
      closed(on,events,code,h,t,fits(E.fits(S.count(code)),T.yes(nonempty(code,h <> t),ok)))

def Safety.total(events,on,code,labels,ok):
  +events = events
  +on = on
  +code = code
  +labels = labels
  (L.ended(events,on,code,labels),L.end(events,on,code,labels,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],([[2n]],{==}))))

# Both writers ask that the length fits. Test that as they do.
def tested(+pre: S.Value, +on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>) -> S.Value:
  row = S.choose(pre,Bool.pick(S.Value,on,built(events,code),S.table(events)),S.Fault{})
  stored(S.choose(pre,S.apply(~S.pair,row,S.Good{S.Buffer{code,[11n]}}),S.Fault{}),on,events,code,labels)

def met(+a: Bool, ok: {S.bit(a) == S.bit(True{}) : S.Value}) -> {E.both(a,True{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,S.bit(a),S.bit(True{}),ok) : {S.choose(_,S.bit(True{}),S.bit(False{})) == S.bit(True{}) : S.Value}
  {==}

def allowed(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +h: List<&2,Nat>, +t: List<&2,List<&2,Nat>>,
            ok: {S.bit(E.fits(S.count(code))) == S.bit(True{}) : S.Value}) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(events,on,code,h <> t),S.Exact{}) ==
    G.eval(C.tree(),C.inputs(events,on,code,h <> t),S.Exact{}) : S.Value}:
  match on:
    case True{}:
      %Equal.sym(S.Value,E.both(E.fits(S.count(code)),True{}),S.bit(True{}),met(E.fits(S.count(code)),ok)) :
        {tested(_,True{},events,code,h <> t) == G.eval(C.tree(),C.inputs(events,True{},code,h <> t),S.Exact{}) : S.Value}
      {==}
    case False{}:
      %Equal.sym(S.Value,E.both(E.fits(S.count(code)),True{}),S.bit(True{}),met(E.fits(S.count(code)),ok)) :
        {tested(_,False{},events,code,h <> t) == G.eval(C.tree(),C.inputs(events,False{},code,h <> t),S.Exact{}) : S.Value}
      {==}

def Safety.calls(events,on,code,labels,ok):
  match labels:
    case Nil{}:
      +events = events
      +on = on
      +code = code
      absent(E.fits(S.count(code)),G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(events,on,code,Nil{}),S.Exact{}),
        G.eval(C.tree(),C.inputs(events,on,code,Nil{}),S.Exact{}),T.yes(nonempty(code,Nil{}),ok))
    case +h <> +t:
      +code = code
      allowed(on,events,code,h,t,fits(E.fits(S.count(code)),T.yes(nonempty(code,h <> t),ok)))
