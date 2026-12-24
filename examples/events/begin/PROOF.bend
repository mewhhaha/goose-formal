import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Event.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Mask.bend as M
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./RowPush.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def narrowed(x: Nat) -> S.Value:
  S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,x,255n)})

def low(+x: Nat) -> {narrowed(x) == S.word(B.low(8n,x)) : S.Value}:
  M.masked_cast(8n,56n,x)

# One byte at the end of the buffer.
def byte(+out: S.Value, v: S.Value) -> S.Value:
  S.seq(out,S.bind(S.apply(~S.push,out,v),+out => out))

# Store the next serial number, add it to the labels and return it.
def labelled(next: S.Value, +f: S.Value) -> S.Value:
  S.chain(S.update(next,f,26n),+f =>
    S.chain(S.update(S.apply(~S.push_row,S.member(f,6n),R.cons(S.member(f,26n),R.empty())),f,6n),+f => S.apply(~S.pair,S.member(f,26n),f)))

# Store both outputs of the first writer and write the block type.
def stored(+p: S.Policy, out: S.Value, second: S.Value, +on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>,
           +labels: List<&2,List<&2,Nat>>, +serial: Nat) -> S.Value:
  +record = S.put(0n,S.table(events),S.put(1n,S.bit(on),S.put(2n,S.buffer(code),S.put(6n,S.table(labels),S.put(26n,S.word(serial),S.blank())))))
  S.chain(out,+out => S.chain(S.update(S.first(out),record,0n),+f =>
    S.chain(S.update(S.settle(S.second(out)),f,2n),+f => S.chain(S.update(S.settle(byte(S.member(f,2n),second)),f,2n),+f =>
      labelled(S.calculate(S.Plus{},False{},p,S.member(f,26n),S.word(1n)),f)))))

# The whole function, over the event rows and the two narrowed bytes.
def finished(+p: S.Policy, rows: S.Value, first: S.Value, second: S.Value, +on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>,
             +labels: List<&2,List<&2,Nat>>, +serial: Nat) -> S.Value:
  stored(p,S.apply(~S.pair,rows,byte(S.buffer(code),first)),second,on,events,code,labels,serial)

def built(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, op: Nat) -> S.Value:
  E.build(events,S.cast32(S.Exact{},S.word(S.count(code))),S.word(0n),E.cast8(op))

def rows(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, op: Nat) -> S.Value:
  Bool.pick(S.Value,on,built(events,code,op),S.table(events))

# The next serial number. The source stops when it overflows.
def counted(+serial: Nat) -> S.Value:
  S.checked(S.safe(S.Plus{},63n,serial,1n),L.following(serial))

def accept(+flag: Bool, +x: Nat, ok: T.Active(S.bit(flag))) -> {S.checked(flag,x) == S.word(x) : S.Value}:
  match flag:
    case True{}: {==}
    case False{}: match ok:

def accepted(+flag: Bool, +x: Nat, ok: {S.bit(flag) == S.bit(True{}) : S.Value}) -> {S.checked(flag,x) == S.word(x) : S.Value}:
  accept(flag,x,T.yes(S.bit(flag),ok))

# The two conditions, for the opcode as the caller passed it.
def bounds(+code: List<&2,Nat>, +op: Nat) -> Type:
  {S.bit(E.fits(S.count(code))) == S.bit(True{}) : S.Value} & {S.bit(Nat.is_lt(op,256n)) == S.bit(True{}) : S.Value}

def recorded(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +op: Nat, ok: bounds(code,op)) ->
  {rows(on,events,code,op) == S.Good{E.recorded(events,on,code,op,0n)} : S.Value}:
  match on:
    case False{}: {==}
    case True{}:
      (fits,small) = ok
      E.checked(events,code,op,0n,(fits,({==},small)))

# The record before the label is counted.
def opened(+rows: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +x: Nat, +y: Nat) -> S.Value:
  S.put(0n,S.table(rows),S.put(1n,S.bit(on),S.put(2n,S.buffer(S.concat(S.concat(code,[x]),[y])),
    S.put(6n,S.table(labels),S.put(26n,S.word(serial),S.blank())))))

def written(+rows: List<&2,List<&2,Nat>>, +on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>,
            +serial: Nat, +x: Nat, +y: Nat) ->
  {finished(S.Exact{},S.table(rows),S.word(x),S.word(y),on,events,code,labels,serial) == labelled(counted(serial),opened(rows,on,code,labels,serial,x,y)) : S.Value}:
  {==}

def left(+table: List<&2,List<&2,Nat>>, +rows: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +x: Nat, +y: Nat, +n: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{n},S.Field{0n,S.Table{rows},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{S.concat(S.concat(code,[x]),[y]),Nil{}},
    S.Field{6n,S.Table{table},S.Field{26n,S.Word{n},S.EmptyRecord{}}}}}}}}

def numbered(+rows: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +x: Nat, +y: Nat, +n: Nat) ->
  {labelled(S.word(n),opened(rows,on,code,labels,serial,x,y)) == left(S.extend_rows(labels,[n]),rows,on,code,x,y,n) : S.Value}:
  %R.materialized(labels,[S.Scalar{n}]) :
    {labelled(S.word(n),opened(rows,on,code,labels,serial,x,y)) == left(_,rows,on,code,x,y,n) : S.Value}
  {==}

def entered(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +op: Nat, +result: Nat) ->
  {Model.run(events,on,code,labels,serial,op,result) ==
    finished(S.Exact{},rows(on,events,code,S.bits64(op)),narrowed(S.bits64(op)),narrowed(S.bits64(result)),on,events,code,labels,serial) : S.Value}:
  match on:
    case True{}: {==}
    case False{}: {==}

def begins(+on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +op: Nat, +result: Nat,
           valid: {S.bit(S.safe(S.Plus{},63n,serial,1n)) == S.bit(True{}) : S.Value} & bounds(code,S.bits64(op))) ->
  {Model.run(events,on,code,labels,serial,op,result) == S.Good{L.begun(events,on,code,labels,serial,op,result)} : S.Value}:
  (room,ok) = valid
  +a = S.bits64(op)
  +b = S.bits64(result)
  +to : S.Value = S.Good{L.begun(events,on,code,labels,serial,op,result)}
  %Equal.sym(S.Value,Model.run(events,on,code,labels,serial,op,result),
      finished(S.Exact{},rows(on,events,code,a),narrowed(a),narrowed(b),on,events,code,labels,serial),entered(on,events,code,labels,serial,op,result)) :
    {_ == to : S.Value}
  %Equal.sym(S.Value,rows(on,events,code,a),S.Good{E.recorded(events,on,code,a,0n)},recorded(on,events,code,a,ok)) :
    {finished(S.Exact{},_,narrowed(a),narrowed(b),on,events,code,labels,serial) == to : S.Value}
  %Equal.sym(S.Value,narrowed(a),S.word(B.low(8n,a)),low(a)) :
    {finished(S.Exact{},S.Good{E.recorded(events,on,code,a,0n)},_,narrowed(b),on,events,code,labels,serial) == to : S.Value}
  %Equal.sym(S.Value,narrowed(b),S.word(B.low(8n,b)),low(b)) :
    {finished(S.Exact{},S.Good{E.recorded(events,on,code,a,0n)},S.word(B.low(8n,a)),_,on,events,code,labels,serial) == to : S.Value}
  +added : List<&2,Nat> = [B.low(32n,S.count(code)),B.low(32n,0n),B.low(8n,a)]
  +rows : List<&2,List<&2,Nat>> = Bool.pick(List<&2,List<&2,Nat>>,on,S.extend_rows(events,added),events)
  +x = B.low(8n,a)
  +y = B.low(8n,b)
  +n = L.following(serial)
  %Equal.sym(S.Value,finished(S.Exact{},S.table(rows),S.word(x),S.word(y),on,events,code,labels,serial),
      labelled(counted(serial),opened(rows,on,code,labels,serial,x,y)),written(rows,on,events,code,labels,serial,x,y)) :
    {_ == to : S.Value}
  %Equal.sym(S.Value,counted(serial),S.word(n),accepted(S.safe(S.Plus{},63n,serial,1n),n,room)) :
    {labelled(_,opened(rows,on,code,labels,serial,x,y)) == to : S.Value}
  numbered(rows,on,code,labels,serial,x,y,n)

def asked(+serial: Nat, +code: List<&2,Nat>, +op: Nat) -> S.Value:
  S.choose(S.bit(S.safe(S.Plus{},63n,serial,1n)),E.both(E.fits(S.count(code)),Nat.is_lt(op,256n)),S.bit(False{}))

def met(+serial: Nat, +code: List<&2,Nat>, +op: Nat, ok: {asked(serial,code,op) == S.bit(True{}) : S.Value}) ->
  {S.bit(S.safe(S.Plus{},63n,serial,1n)) == S.bit(True{}) : S.Value} & bounds(code,op):
  E.fields(S.safe(S.Plus{},63n,serial,1n),E.fits(S.count(code)),Nat.is_lt(op,256n),T.yes(asked(serial,code,op),ok))

def L.begin(events,on,code,labels,serial,op,result,ok):
  +serial = serial
  +code = code
  +op = op
  begins(on,events,code,labels,serial,op,result,met(serial,code,S.bits64(op),ok))

def Safety.total(events,on,code,labels,serial,op,result,ok):
  +events = events
  +on = on
  +code = code
  +labels = labels
  +serial = serial
  +op = op
  +result = result
  (L.begun(events,on,code,labels,serial,op,result),L.begin(events,on,code,labels,serial,op,result,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],([[2n]],(2n,(2n,(64n,{==})))))))

# Both writers ask for the two conditions. Test them as they do.
def tested(+pre: S.Value, on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +op: Nat, +result: Nat) -> S.Value:
  +on = on
  row = S.choose(pre,rows(on,events,code,op),S.Fault{})
  stored(S.Exact{},S.choose(pre,S.apply(~S.pair,row,byte(S.buffer(code),narrowed(op))),S.Fault{}),narrowed(result),on,events,code,labels,serial)

def together(+a: Bool, +b: Bool, ok: {S.bit(a) == S.bit(True{}) : S.Value} & {S.bit(b) == S.bit(True{}) : S.Value}) ->
  {E.both(a,b) == S.bit(True{}) : S.Value}:
  (pa,pb) = ok
  %Equal.sym(S.Value,S.bit(a),S.bit(True{}),pa) : {S.choose(_,S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}
  pb

def granted(+serial: Nat, +code: List<&2,Nat>, +op: Nat,
            valid: {S.bit(S.safe(S.Plus{},63n,serial,1n)) == S.bit(True{}) : S.Value} & bounds(code,op)) ->
  {E.both(E.fits(S.count(code)),Nat.is_lt(op,256n)) == S.bit(True{}) : S.Value}:
  (room,ok) = valid
  together(E.fits(S.count(code)),Nat.is_lt(op,256n),ok)

def allowed(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +op: Nat, +result: Nat,
            both: {E.both(E.fits(S.count(code)),Nat.is_lt(S.bits64(op),256n)) == S.bit(True{}) : S.Value}) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(events,on,code,labels,serial,op,result),S.Exact{}) ==
    G.eval(C.tree(),C.inputs(events,on,code,labels,serial,op,result),S.Exact{}) : S.Value}:
  match on:
    case True{}:
      +a = E.fits(S.count(code))
      +b = Nat.is_lt(S.bits64(op),256n)
      %Equal.sym(S.Value,E.both(a,b),S.bit(True{}),both) :
        {tested(_,True{},events,code,labels,serial,S.bits64(op),S.bits64(result)) ==
          G.eval(C.tree(),C.inputs(events,True{},code,labels,serial,op,result),S.Exact{}) : S.Value}
      {==}
    case False{}:
      +a = E.fits(S.count(code))
      +b = Nat.is_lt(S.bits64(op),256n)
      %Equal.sym(S.Value,E.both(a,b),S.bit(True{}),both) :
        {tested(_,False{},events,code,labels,serial,S.bits64(op),S.bits64(result)) ==
          G.eval(C.tree(),C.inputs(events,False{},code,labels,serial,op,result),S.Exact{}) : S.Value}
      {==}

def Safety.calls(events,on,code,labels,serial,op,result,ok):
  +serial = serial
  +code = code
  +op = op
  allowed(on,events,code,labels,serial,op,result,granted(serial,code,S.bits64(op),met(serial,code,S.bits64(op),ok)))
