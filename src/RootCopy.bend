import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./RootLists.bend as L
import ./Wasm.bend as W

# The list walk of a function whose last action is that walk.
def walk(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{body}: walk(body)
    case G.Let{slot,value,rest}: walk(rest)
    case G.If{test,yes,no}: walk(no)
    case other: other

def gate(e: G.Expr) -> G.Expr:
  match e:
    case G.Relay{owner,source,field,cursor,tmp,test,step}: test
    case _: G.Abort{}

def step(e: G.Expr) -> G.Expr:
  match e:
    case G.Relay{owner,source,field,cursor,tmp,test,step}: step
    case _: G.Abort{}

# The same function with other code in place of the walk.
def plant(e: G.Expr, walk: G.Expr) -> G.Expr:
  match e:
    case G.Block{body}: G.Block{plant(body,walk)}
    case G.Let{slot,value,rest}: G.Let{slot,value,plant(rest,walk)}
    case G.If{test,yes,no}: G.If{test,yes,plant(no,walk)}
    case other: walk

# The specification both sides reduce to: the rows of the source's list
# in order, each added to the tables that the row before it left behind.
def column(+rows: List<&2,List<&2,Nat>>, +at: Nat, +c: Nat) -> Nat:
  B.extend(31n,32n,S.cell(S.row_at(rows,at),c))

def table(+value: S.Value, +key: Nat) -> List<&2,List<&2,Nat>>:
  W.table_rows(S.member(value,key))

def added(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat) -> S.Value:
  L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,column(rows,at,1n),column(rows,at,2n))

def copying(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +stop: Nat) -> S.Value:
  match fuel:
    case 0n: S.Fault{}
    case 1n+n:
      +value = added(rows,xs,ys,a,at)
      S.choose(S.bit(Cmp.is_lt(Z.compare(at,0n))),L.receiver(rows,xs,ys),S.choose(S.bit(Nat.is_eq(at,stop)),L.receiver(rows,xs,ys),
        S.choose(S.bit(Cmp.is_lt(Nat.cmp(at,S.rows(rows)))),
          S.seq(value,copying(n,table(value,10n),table(value,11n),table(value,12n),a,column(rows,at,3n),stop)),S.Fault{})))

# Before the walk: two equal heads or an empty source list change
# nothing, and an empty destination takes over the source's list.
def shared(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +x: Nat) -> S.Value:
  L.heads(rows,xs,ys,a,L.key_index(a),B.low(32n,x),Z.compare(a,0n))

def choice(+x: Nat, +own: S.Value, +copy: S.Value, +index: S.Value, +same: S.Value) -> S.Value:
  +y = W.number_of(own)
  S.choose(S.bit(W.minus_one(own)),S.choose(S.bit(Bool.not(S.negative_equal(0n,x))),index,same),
    S.choose(S.bit(W.is_word(own)),S.choose(S.bit(Bool.not(Nat.is_eq(y,x))),S.choose(S.bit(Cmp.is_ge(Z.compare(y,0n))),copy,index),same),S.Fault{}))

def opening(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +x: Nat, +own: S.Value) -> S.Value:
  choice(x,own,copying(1n+S.rows(rows),rows,xs,ys,a,x,W.number_of(own)),shared(rows,xs,ys,a,x),L.receiver(rows,xs,ys))

def listed(+from: S.Value, +open: S.Value, +same: S.Value) -> S.Value:
  S.choose(S.bit(W.minus_one(from)),same,S.choose(S.bit(W.is_word(from)),
    S.choose(S.bit(Cmp.is_ge(Z.compare(W.number_of(from),0n))),open,same),S.Fault{}))

def copied(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +from: S.Value, +own: S.Value) -> S.Value:
  listed(from,opening(rows,xs,ys,a,W.number_of(from),own),L.receiver(rows,xs,ys))

def head(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  L.first(xs,ys,i,L.key_index(i),Z.compare(i,0n))

# The three outcomes of a lookup.
def loaded(+past: Bool, +inside: Bool, +v: Nat) -> S.Value:
  S.choose(S.bit(past),S.boundary(True{},0n),S.widen32(S.within(inside,S.word(v))))
