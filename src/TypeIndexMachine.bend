import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./CodeSplit.bend as C
import ./Hash.bend as H
import ./Mix.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeHash.bend as T
import ./Wasm.bend as W

def arm(c: W.Code) -> W.Code:
  match c:
    case W.IfElse{a,b,t}: a
    case _: W.End{}

# The loops of type_index_sync and the code behind each of them.
def main(+code: W.Code) -> W.Code:
  C.block(20n,code)

def rebuild(+code: W.Code) -> W.Code:
  C.block(1n,main(code))

def double(+code: W.Code) -> W.Code:
  C.body(C.block(41n,rebuild(code)))

def relink(+code: W.Code) -> W.Code:
  C.body(C.block(146n,rebuild(code)))

def append(+code: W.Code) -> W.Code:
  C.body(C.block(2n,main(code)))

def pair() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}

# Where the types start, and which columns behind their kind the function
# reads. The hash needs the first layout. A caller can read more.
type Layout is Data:
  Hashed{}

type Place is Data:
  Place{data: Nat, layout: Layout}

def data(d: Place) -> Nat:
  match d:
    case Place{at,k}: at

def columns(d: Place) -> W.Slot:
  match d:
    case Place{at,Hashed{}}:
      W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},W.Column{24n,3n,W.Word{},W.Column{40n,5n,W.Word{},W.Unknown{}}}}}

def identity(d: Place) -> W.Slot:
  W.Column{0n,0n,W.Word{},columns(d)}

def types(+d: Place, h: Nat, t: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Header{h,W.Rows{data(d),180n,identity(d),t}}

def grown(+at: Nat, d: Nat, h: Nat, rows: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Header{h,W.Rows{d,16n,W.Growable{at,pair()},rows}}

def fields(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
           d0: Place, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat) -> W.Slot:
  W.Entry{20n,5n,types(d0,h0,t),W.Entry{68n,16n,grown(68n,d1,h1,a),W.Entry{72n,17n,grown(72n,d2,h2,b),
    W.Entry{76n,18n,W.Long{n},W.Unknown{}}}}}

# The machine state between two visits of a loop.
def again(ok: Bool, fields: W.Slot, x: W.Slot, y: W.Slot) -> W.IndexTurn:
  Bool.pick(W.IndexTurn,ok,W.AgainIndex{fields,x,y},W.BadIndex{})

# A nested update succeeds if it returns both tables.
def both(+result: S.Value) -> Bool:
  Bool.and(W.has_table(S.member(result,16n)),Bool.and(W.has_table(S.member(result,17n)),True{}))

def buckets(result: S.Value) -> List<&2,List<&2,Nat>>:
  W.table_rows(S.member(result,16n))

def links(result: S.Value) -> List<&2,List<&2,Nat>>:
  W.table_rows(S.member(result,17n))

# The record that a nested update receives.
def view(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, d1: Nat, h1: Nat, d2: Nat, h2: Nat) -> W.Slot:
  W.Entry{68n,16n,W.Header{h1,W.Rows{d1,16n,W.SliceAt{68n,pair()},a}},
    W.Entry{72n,17n,W.Header{h2,W.Rows{d2,16n,W.SliceAt{72n,pair()},b}},W.Unknown{}}}

def nested(+body: W.Code, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, i: Nat, r: Nat,
           d1: Nat, h1: Nat, d2: Nat, h2: Nat, m: Nat) -> S.Value:
  W.walk(body,W.SetAt{1n,W.Long{i},W.SetAt{0n,W.Mutable{r,0n,view(a,b,d1,h1,d2,h2)},W.BaseLocals{}}},m,b)

# Run a part of one visit. A stage keeps the code behind it opaque.
def go(+code: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  W.dispatch(~W.index_advance,~W.nested,~W.index_call,code,f,m,0n,0n,32n)

def stage(from: Nat, count: Nat, code: W.Code, rest: W.Code) -> W.Code:
  C.take(count,C.after(from,code),rest)

def turned(f: W.Flow) -> W.IndexTurn:
  W.index_turned(f,32n)

# A row of checks that hold for every input.
def checked(n: Nat, f: W.Flow) -> W.Flow:
  match n:
    case 0n: f
    case 1n+n: W.Fork{True{},checked(n,f),W.Trap{}}

def hashing(+code: W.Code) -> W.Code:
  C.block(77n,append(code))

def mixing(+code: W.Code) -> W.Code:
  C.block(83n,hashing(code))

# The locals before the hash of a new row.
def opened(+t: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, d0: Place, h0: Nat, d2: Nat, h2: Nat, frame: W.Locals) -> W.Locals:
  W.SetAt{13n,W.Frame{24n},W.SetAt{4n,W.Limit{True{},0n},W.SetAt{13n,W.Frame{16n},W.SetAt{12n,W.Frame{16n},
    W.SetAt{11n,grown(72n,d2,h2,b),W.SetAt{3n,W.Long{n},W.SetAt{11n,types(d0,h0,t),frame}}}}}}}

def called(+n: Nat, +r: Nat, +old: W.Slot, tail: W.Locals) -> W.Locals:
  W.SetAt{15n,W.Flag{False{}},W.SetAt{4n,W.Long{n},W.SetAt{14n,W.Mutable{r,0n,old},tail}}}

def part(+t: List<&2,List<&2,Nat>>, +i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(t,i),k)

def loaded(+d: Place, +t: List<&2,List<&2,Nat>>, +i: Nat) -> W.Slot:
  W.RowData{180n,W.project(identity(d),S.row_at(t,i))}

def keys(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, tail: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{d},W.SetAt{7n,W.Long{f},W.SetAt{6n,W.Long{c},W.SetAt{5n,W.Long{e},W.SetAt{4n,W.Long{k},tail}}}}}

def row(+t: List<&2,List<&2,Nat>>, +i: Nat, +d: Place, +h: Nat, tail: W.Locals) -> W.Locals:
  keys(part(t,i,0n),part(t,i,1n),part(t,i,2n),part(t,i,5n),part(t,i,3n),
    W.SetAt{14n,W.Record{Nat.add(data(d),Nat.mul(i,180n)),0n,loaded(d,t,i)},W.SetAt{5n,W.Rows{data(d),180n,identity(d),t},W.SetAt{14n,types(d,h,t),tail}}})

def tee(u: W.Slot, v: W.Slot, tail: W.Locals) -> W.Locals:
  W.SetAt{9n,u,W.SetAt{9n,v,tail}}

def top(v: W.Slot) -> W.Stack:
  W.Push{v,W.EmptyStack{}}

# The hash of one more field before and after the shift.
def times(h: Nat) -> Nat:
  S.by_literal(64n,h,K.prime())

def mix(h: Nat, x: Nat) -> Nat:
  H.shifted(64n,K.prime(),29n,h,x)

def shifted(+y: Nat, tail: W.Locals) -> W.Locals:
  tee(W.Long{K.shift_xor(64n,29n,y)},W.Long{y},tail)

def ready(st: W.State, fs: W.Slot, g: W.Slot, v: W.Slot, ls: W.Locals) -> W.Flow:
  W.Run{ls,top(v),W.index_state(st,fs,g)}

def trail(+k: Nat, +e: Nat, +c: Nat, +f: Nat, ls: W.Locals) -> W.Locals:
  +h1 = M.start(64n,K.prime(),29n,K.seed(),k)
  +h2 = mix(h1,e)
  shifted(times(B.exclusive(64n,mix(h2,c),f)),shifted(times(B.exclusive(64n,h2,c)),shifted(times(B.exclusive(64n,h1,e)),
    shifted(times(S.seeded(64n,K.seed(),k)),ls))))

def halved(+x: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.Long{B.high(1n,K.shift_xor(64n,29n,times(x)))},shifted(times(x),ls)}

# The checks of a read-only row access before the row is used.
def inside(+i: Nat, +t: List<&2,List<&2,Nat>>, f: W.Flow) -> W.Flow:
  checked(5n,W.Fork{Cmp.is_ge(Nat.cmp(i,S.rows(t))),W.Trap{},checked(1n,W.Fork{Cmp.is_lt(Nat.cmp(i,S.rows(t))),checked(15n,f),W.Trap{}})})

def seeds(ls: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Pattern{K.seed()},ls}

def shared(+t: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  T.prefix(part(t,i,0n),part(t,i,1n),part(t,i,2n),part(t,i,5n))

# What the last round of the hash mixes in, without and with a fixed
# declaration for arrays.
def plain(+t: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  B.exclusive(64n,shared(t,i),part(t,i,3n))

def array(+t: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  B.xor_negative(shared(t,i),0n)

def trailing(+t: List<&2,List<&2,Nat>>, +i: Nat, ls: W.Locals) -> W.Locals:
  trail(part(t,i,0n),part(t,i,1n),part(t,i,2n),part(t,i,5n),ls)

def result(+x: Nat) -> Nat:
  B.high(1n,K.shift_xor(64n,29n,times(x)))

def either(+t: List<&2,List<&2,Nat>>, +i: Nat, plain: W.Flow, array: W.Flow) -> W.Flow:
  W.Fork{Bool.not(Nat.is_eq(part(t,i,0n),5n)),plain,array}

def after_plain(+t: List<&2,List<&2,Nat>>, +i: Nat, ls: W.Locals) -> W.Locals:
  halved(plain(t,i),trailing(t,i,seeds(ls)))

def after_array(+t: List<&2,List<&2,Nat>>, +i: Nat, ls: W.Locals) -> W.Locals:
  halved(array(t,i),trailing(t,i,W.SetAt{8n,W.Limit{True{},0n},seeds(ls)}))

def cells(+h: Nat) -> List<&2,S.Cell>:
  [S.Ones{64n},S.Scalar{h}]

def behind(+b: List<&2,List<&2,Nat>>, +h: Nat) -> List<&2,List<&2,Nat>>:
  S.join_rows(b,W.index_behind(b,cells(h)))

# Publish a new row only if the old length and the reservation agree.
def current(+b: List<&2,List<&2,Nat>>, +h: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(Nat.is_eq(S.rows(b),S.rows(b)),True{}),Bool.and(Nat.is_eq(S.rows(b),S.rows(b)),Nat.is_eq(S.rows(b),S.rows(b)))),
    Bool.and(Nat.is_eq(S.rows(b),S.rows(b)),Nat.is_eq(1n,S.rows(W.index_behind(b,cells(h))))))

def longer(+b: List<&2,List<&2,Nat>>, +h: Nat) -> Bool:
  Nat.is_eq(1n+S.rows(b),Nat.add(S.rows(b),S.rows(W.index_behind(b,cells(h)))))

def publishing(+b: List<&2,List<&2,Nat>>, +h: Nat, f: W.Flow) -> W.Flow:
  checked(7n,W.Fork{False{},W.Trap{},checked(2n,W.Fork{False{},W.Trap{},checked(3n,
    W.Fork{current(b,h),W.Fork{longer(b,h),checked(2n,f),W.Trap{}},W.Trap{}})})})

def frame() -> W.State:
  W.Copying{W.Saved{},32n,W.Unknown{}}

def begun(+t: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, d0: Place, h0: Nat, d2: Nat, h2: Nat, +old: W.Slot) -> W.Locals:
  called(n,r,old,opened(t,b,n,d0,h0,d2,h2,W.index_locals(W.Mutable{r,0n,old},x,y)))

def published(+n: Nat, +b: List<&2,List<&2,Nat>>, +h: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{16n,W.Enlarge{W.NewEdge{72n,S.rows(b),1n}},W.SetAt{15n,W.Enlarge{W.Edge{72n,16n,S.rows(b)}},W.SetAt{14n,W.Enlarge{W.Arena{72n}},
    W.SetAt{4n,W.Long{16n},W.SetAt{13n,W.Enlarge{W.Longer{S.rows(b)}},W.SetAt{4n,W.Long{h},ls}}}}}}

# The state after the nested update linked row n and the count moved on.
def counted(+result: S.Value, +t: List<&2,List<&2,Nat>>, +n: Nat, d0: Place, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat) -> W.IndexTurn:
  +k = S.sum(64n,n,1n)
  again(both(result),fields(t,buckets(result),links(result),k,d0,h0,d1,h1,d2,h2),W.Long{k},W.Long{16n})

def guarded(+t: List<&2,List<&2,Nat>>, +n: Nat, leave: W.IndexTurn, more: W.IndexTurn) -> W.IndexTurn:
  Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(n,S.rows(t)))),leave,more)

def visited(+t: List<&2,List<&2,Nat>>, +n: Nat, leave: W.IndexTurn, plain: W.IndexTurn, array: W.IndexTurn) -> W.IndexTurn:
  guarded(t,n,leave,
    Bool.pick(W.IndexTurn,Cmp.is_ge(Nat.cmp(n,S.rows(t))),W.BadIndex{},Bool.pick(W.IndexTurn,Cmp.is_lt(Nat.cmp(n,S.rows(t))),
      Bool.pick(W.IndexTurn,Bool.not(Nat.is_eq(part(t,n,0n),5n)),plain,array),W.BadIndex{})))

# The whole body, with every loop run to its end.
def all(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  W.dispatch(~W.index_advance,~W.index_loop,~W.index_call,code,f,m,limit,limit,48n)

# Everything behind the outermost block.
def ending(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  W.index_observe(all(C.after(21n,code),W.restore(W.EmptyStack{},W.leave(f)),m,limit))

# The rebuild clears the buckets and fills x new ones.
def start(+r: Nat, +old: W.Slot, x: W.Slot, y: W.Slot) -> W.Locals:
  W.index_locals(W.Mutable{r,0n,old},x,y)

def wiped(+a: List<&2,List<&2,Nat>>, +x: Nat, +d1: Nat, +h1: Nat, tail: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Limit{True{},0n},W.SetAt{13n,W.Frame{8n},W.SetAt{4n,W.Limit{True{},0n},W.SetAt{13n,W.Frame{0n},W.SetAt{12n,W.Frame{0n},
    W.SetAt{11n,grown(68n,d1,h1,Nil{}),W.SetAt{12n,W.Enlarge{W.Start{68n}},W.SetAt{12n,W.Flag{False{}},W.SetAt{11n,grown(68n,d1,h1,a),tail}}}}}}}}}

def sized(+x: Nat, tail: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Offset{x},W.SetAt{13n,W.Full32{0n},tail}}

def missing(+x: Nat) -> Nat:
  S.shortfall(0n,B.low(32n,x))

def reserved(+k: Nat, tail: W.Locals) -> W.Locals:
  W.SetAt{19n,W.Flag{False{}},W.SetAt{18n,W.Enlarge{W.NewEdge{68n,0n,k}},W.SetAt{17n,W.Enlarge{W.Edge{68n,16n,0n}},W.SetAt{16n,W.Enlarge{W.Arena{68n}},
    W.SetAt{3n,W.Enlarge{W.MissingBytes{k,16n}},W.SetAt{15n,W.Enlarge{W.Missing{k}},tail}}}}}}

def filler() -> W.Slot:
  W.Enlarge{W.Filled{0n,16n,[S.Ones{64n},S.Ones{64n}]}}

def copying(+k: Nat, tail: W.Locals) -> W.Locals:
  W.SetAt{21n,W.Unknown{},W.SetAt{20n,W.Unknown{},W.SetAt{15n,W.Enlarge{W.FillBound{}},W.SetAt{17n,W.Enlarge{W.FillBase{68n,16n}},reserved(k,tail)}}}}

def copy(+code: W.Code) -> W.Code:
  C.body(C.block(40n,arm(C.after(125n,rebuild(code)))))

def filled(left: Nat, +code: W.Code, +k: Nat, +tail: W.Locals, +m: Nat) -> S.Value:
  W.index_fill_steps(left,copy(code),19n,copying(k,tail),68n,16n,frame(),filler(),m)

def relinking(+n: Nat, +k: Nat, tail: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{n},W.SetAt{3n,W.Long{0n},W.SetAt{21n,W.Unknown{},W.SetAt{20n,W.Unknown{},W.SetAt{19n,W.Unknown{},reserved(k,tail)}}}}}

# All rows are filled before the new length is published.
def refilled(+k: Nat, +size: Nat, +fill: S.Value, f: W.Flow) -> W.Flow:
  +count = S.rows(W.table_rows(fill))
  W.Fork{Nat.is_gt(size,0n),checked(4n,W.Fork{False{},W.Trap{},checked(2n,W.Fork{False{},W.Trap{},checked(3n,
    W.Fork{W.has_table(fill),W.Fork{Bool.and(Bool.and(Nat.is_eq(k,k),Nat.is_eq(k,k)),Nat.is_eq(k,count)),W.Fork{Nat.is_eq(size,count),checked(5n,f),W.Trap{}},W.Trap{}},W.Trap{}})})}),W.Trap{}}

def left(turn: W.IndexTurn, r: Nat, old: W.Slot) -> W.Flow:
  W.restore(W.EmptyStack{},W.leave(W.index_left(turn,W.Mutable{r,0n,old},32n)))

# The result of the function once the append loop is left.
def finished(+code: W.Code, turn: W.IndexTurn, r: Nat, old: W.Slot, +m: Nat, +limit: Nat) -> S.Value:
  ending(code,all(C.after(3n,main(code)),left(turn,r,old),m,limit),m,limit)

# The result once the rebuild is over, by way of the append loop.
def appending(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  ending(code,all(C.after(2n,main(code)),W.restore(W.EmptyStack{},W.leave(f)),m,limit),m,limit)

def linked(+code: W.Code, turn: W.IndexTurn, r: Nat, old: W.Slot, +m: Nat, +limit: Nat) -> S.Value:
  appending(code,left(turn,r,old),m,limit)

def scanning(rest: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Large32{W.Groups{118n,2n}},rest}}

# The checks of the whole resize around everything behind it.
def resized(+x: Nat, +fill: S.Value, f: W.Flow) -> W.Flow:
  checked(12n,W.Fork{Cmp.is_lt(Z.compare(x,0n)),W.Trap{},checked(5n,checked(1n,W.Fork{Z.high(32n,x),W.Trap{},
    W.Fork{Nat.is_gt(B.low(32n,x),0n),refilled(missing(x),B.low(32n,x),fill,f),W.Trap{}}}))})

def base(+a: List<&2,List<&2,Nat>>, +x: Nat, +d1: Nat, +h1: Nat, +r: Nat, +old: W.Slot) -> W.Locals:
  sized(x,wiped(a,x,d1,h1,start(r,old,W.Long{x},W.Unknown{})))

# The result once the capacity is known.
def sizing(+code: W.Code, turn: W.IndexTurn, r: Nat, old: W.Slot, +m: Nat, +limit: Nat) -> S.Value:
  appending(code,all(C.after(42n,rebuild(code)),left(turn,r,old),m,limit),m,limit)
