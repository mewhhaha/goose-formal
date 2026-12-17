import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./NodeWrites.bend as N

# A checked source cast and the corresponding modulo cast produce
# the same cell when the entry condition establishes signed i32 range.
def cast(mode: S.Policy, +x: Nat) -> Type:
  {S.cast32(mode,S.word(x)) == S.word(B.low(32n,x)) : S.Value}

def checks(a: Nat, b: Nat, c: Nat, d: Nat) -> S.Value:
  S.choose(S.bit(N.valid(a)),S.choose(S.bit(N.valid(b)),
    S.choose(S.bit(N.valid(c)),S.bit(N.valid(d)),S.bit(False{})),S.bit(False{})),S.bit(False{}))

def bounds(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
           +ok: {checks(a,b,c,d) == S.bit(True{}) : S.Value}) ->
  N.fits(a) & N.fits(b) & N.fits(c) & N.fits(d):
  +last = S.choose(S.bit(N.valid(c)),S.bit(N.valid(d)),S.bit(False{}))
  +rest = S.choose(S.bit(N.valid(b)),last,S.bit(False{}))
  +r = N.right(N.valid(a),rest,ok)
  +s = N.right(N.valid(b),last,r)
  (N.left(N.valid(a),rest,ok),(N.left(N.valid(b),last,r),
    (N.left(N.valid(c),S.bit(N.valid(d)),s),N.right(N.valid(c),S.bit(N.valid(d)),s))))

def owner(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.blank())

def write(+p: S.Value, i: S.Value, c: Nat, v: S.Value) -> S.Value:
  change = S.apply(~S.pair,i,S.apply(~S.pair,S.word(c),v))
  S.update(S.apply(~S.revise,S.member(p,4n),change),p,4n)

def create(+p: S.Value, k: Nat, token: S.Value, guard: S.Value) -> S.Value:
  +table = S.member(p,4n)
  +i = S.length(table)
  call = S.seq(i,S.apply(~S.pair,i,S.apply(~S.push_row,table,N.payload(S.word(k),token))))
  S.seq(p,S.choose(guard,call,S.Fault{}))

def length(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>) ->
  {S.rows(S.extend_cells(xs,a)) == 1n+S.rows(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      %length(t,a) : {1n+S.rows(S.extend_cells(t,a)) == 1n+_ : Nat}
      {==}

def index(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +mode: S.Policy,
          ok: cast(mode,1n+S.rows(xs))) ->
  {S.cast32(mode,S.word(S.rows(S.extend_cells(xs,a)))) == S.word(B.low(32n,1n+S.rows(xs))) : S.Value}:
  %Equal.sym(Nat,S.rows(S.extend_cells(xs,a)),1n+S.rows(xs),length(xs,a)) :
    {S.cast32(mode,S.word(_)) == S.word(B.low(32n,1n+S.rows(xs))) : S.Value}
  ok

def both(xs: List<&2,List<&2,Nat>>, a: List<&2,S.Cell>, b: List<&2,S.Cell>) -> List<&2,List<&2,Nat>>:
  S.extend_cells(S.extend_cells(xs,a),b)

# The saved index addresses the first appended row even when a nested
# constructor has appended one or two further rows. Preserve the suffix.
def two(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>, +c: Nat, +v: Nat,
        +next: List<&2,S.Cell>, ok: {S.set_cell(S.materialize(a),c,v) == S.materialize(next) : List<&2,Nat>}) ->
  {S.set_row(both(xs,a,b),S.rows(xs),c,v) == S.table(both(xs,next,b)) : S.Value}:
  match xs:
    case Nil{}:
      %ok :
        {S.table([S.set_cell(S.materialize(a),c,v),S.materialize(b)]) ==
         S.table([_,S.materialize(b)]) : S.Value}
      {==}
    case +h <> +t:
      %two(t,a,b,c,v,next,ok) :
        {S.prepend_row(h,S.set_row(both(t,a,b),S.rows(t),c,v)) == S.prepend_row(h,_) : S.Value}
      {==}

def three(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>, +d: List<&2,S.Cell>,
          +c: Nat, +v: Nat) ->
  {S.set_row(S.extend_cells(both(xs,a,b),d),S.rows(xs),c,v) ==
   S.table(S.extend_cells(both(xs,N.put(a,c,v),b),d)) : S.Value}:
  match xs:
    case Nil{}:
      %N.stored(a,c,v) :
        {S.table([S.set_cell(S.materialize(a),c,v),S.materialize(b),S.materialize(d)]) ==
         S.table([_,S.materialize(b),S.materialize(d)]) : S.Value}
      {==}
    case +h <> +t:
      %three(t,a,b,d,c,v) :
        {S.prepend_row(h,S.set_row(S.extend_cells(both(t,a,b),d),S.rows(t),c,v)) ==
         S.prepend_row(h,_) : S.Value}
      {==}

# Leave every other projected field in place across an edit.
def frame(extra: S.Atom,xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.Good{extra})

def changed(+extra: S.Atom, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +v: Nat,
            ok: {S.set_row(xs,i,c,v) == S.table(ys) : S.Value}) ->
  {write(frame(extra,xs),S.word(i),c,S.word(v)) == frame(extra,ys) : S.Value}:
  %ok : {S.update(S.set_row(xs,i,c,v),frame(extra,xs),4n) == S.update(_,frame(extra,xs),4n) : S.Value}
  {==}

# Resume the source continuation with the complete updated receiver.
def framed(+extra: S.Atom, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat,
           +x: S.Value, +v: Nat, rest: @+p:S.Value -> S.Value, +goal: S.Value,
           cast_ok: {x == S.word(v) : S.Value},
           ok: {S.set_row(xs,i,c,v) == S.table(ys) : S.Value},
           next: {rest(frame(extra,ys)) == goal : S.Value}) ->
  {S.chain(write(frame(extra,xs),S.word(i),c,x),rest) == goal : S.Value}:
  %Equal.sym(S.Value,x,S.word(v),cast_ok) :
    {S.chain(write(frame(extra,xs),S.word(i),c,_),rest) == goal : S.Value}
  %Equal.sym(S.Value,write(frame(extra,xs),S.word(i),c,S.word(v)),frame(extra,ys),changed(extra,xs,ys,i,c,v,ok)) :
    {S.chain(_,rest) == goal : S.Value}
  next

def follow(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat,
           +x: S.Value, +v: Nat, rest: @+p:S.Value -> S.Value, +goal: S.Value,
           cast_ok: {x == S.word(v) : S.Value},
           ok: {S.set_row(xs,i,c,v) == S.table(ys) : S.Value},
           next: {rest(owner(ys)) == goal : S.Value}) ->
  {S.chain(write(owner(xs),S.word(i),c,x),rest) == goal : S.Value}:
  framed(S.EmptyRecord{},xs,ys,i,c,x,v,rest,goal,cast_ok,ok,next)
