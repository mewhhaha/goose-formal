import Base
import ./Narrowing.bend as N
import ./Token.bend as T
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Semantics.bend as S

# Change one symbolic cell before materialization. Reducing the i32
# default of -1 to a unary natural during a proof would exhaust the kernel.
def put(xs: List<&2,S.Cell>, c: Nat, v: Nat) -> List<&2,S.Cell>:
  match xs c:
    case Nil{} 0n: S.Scalar{v} <> Nil{}
    case Nil{} 1n+n: S.Scalar{0n} <> put(Nil{},n,v)
    case h <> t 0n: S.Scalar{v} <> t
    case h <> t 1n+n: h <> put(t,n,v)

def stored(+xs: List<&2,S.Cell>, +c: Nat, +v: Nat) ->
  {S.set_cell(S.materialize(xs),c,v) == S.materialize(put(xs,c,v)) : List<&2,Nat>}:
  match xs c:
    case Nil{} 0n: {==}
    case Nil{} 1n+n:
      %stored(Nil{},n,v) : {0n <> S.set_cell(Nil{},n,v) == 0n <> _ : List<&2,Nat>}
      {==}
    case S.Scalar{x} <> t 0n: {==}
    case S.Ones{w} <> t 0n: {==}
    case S.PowerCell{w} <> t 0n: {==}
    case S.NegativePower{w} <> t 0n: {==}
    case S.Scalar{+x} <> +t 1n++n:
      %stored(t,n,v) : {x <> S.set_cell(S.materialize(t),n,v) == x <> _ : List<&2,Nat>}
      {==}
    case S.Ones{+w} <> +t 1n++n:
      %stored(t,n,v) : {Z.mask(w) <> S.set_cell(S.materialize(t),n,v) == Z.mask(w) <> _ : List<&2,Nat>}
      {==}
    case S.PowerCell{+w} <> +t 1n++n:
      %stored(t,n,v) : {Z.weight(w) <> S.set_cell(S.materialize(t),n,v) == Z.weight(w) <> _ : List<&2,Nat>}
      {==}
    case S.NegativePower{+w} <> +t 1n++n:
      %stored(t,n,v) : {B.boundary(True{},w) <> S.set_cell(S.materialize(t),n,v) == B.boundary(True{},w) <> _ : List<&2,Nat>}
      {==}

# Lift a single checked column change to the whole appended table.
def revised(+xs: List<&2,List<&2,Nat>>, +old: List<&2,S.Cell>, +next: List<&2,S.Cell>, +c: Nat, +v: Nat,
            ok: {S.set_cell(S.materialize(old),c,v) == S.materialize(next) : List<&2,Nat>}) ->
  {S.set_row(S.extend_cells(xs,old),S.rows(xs),c,v) == S.table(S.extend_cells(xs,next)) : S.Value}:
  match xs:
    case Nil{}:
      %ok : {S.table(S.set_cell(S.materialize(old),c,v) <> Nil{}) == S.table(_ <> Nil{}) : S.Value}
      {==}
    case +h <> +t:
      %revised(t,old,next,c,v,ok) :
        {S.prepend_row(h,S.set_row(S.extend_cells(t,old),S.rows(t),c,v)) == S.prepend_row(h,_) : S.Value}
      {==}

# Fold a sequence of assignments at the saved index. The step lemma
# discharges one cast and one field replacement at a time.
type Edit is Data:
  Write{column: Nat, value: S.Value}

def owner(xs: List<&2,List<&2,Nat>>, row: List<&2,S.Cell>) -> S.Value:
  S.put(4n,S.table(S.extend_cells(xs,row)),S.blank())

def edits(changes: List<&2,Edit>, +i: S.Value, +p: S.Value) -> S.Value:
  match changes:
    case Nil{}: S.apply(~S.pair,i,S.member(p,4n))
    case Write{c,v} <> t:
      change = S.apply(~S.pair,i,S.apply(~S.pair,S.word(c),v))
      updated = S.apply(~S.revise,S.member(p,4n),change)
      S.chain(S.update(updated,p,4n), +q => edits(t,i,q))

def begin(xs: List<&2,List<&2,Nat>>, changes: List<&2,Edit>, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),S.put(4n,S.table(xs),S.blank()),4n),+p =>
      S.bind(S.first(out),+i => edits(changes,i,p))))

def run(+xs: List<&2,List<&2,Nat>>, cells: List<&2,S.Cell>, changes: List<&2,Edit>) -> S.Value:
  edits(changes,S.word(S.rows(xs)),owner(xs,cells))

def step(+xs: List<&2,List<&2,Nat>>, +old: List<&2,S.Cell>, +next: List<&2,S.Cell>,
         +c: Nat, +x: S.Value, +v: Nat, +tail: List<&2,Edit>,
         cast: {x == S.word(v) : S.Value},
         ok: {put(old,c,v) == next : List<&2,S.Cell>}) ->
  {run(xs,old,Write{c,x} <> tail) == run(xs,next,tail) : S.Value}:
  %ok : {run(xs,old,Write{c,x} <> tail) == run(xs,_,tail) : S.Value}
  %Equal.sym(S.Value,x,S.word(v),cast) :
    {run(xs,old,Write{c,_} <> tail) == run(xs,put(old,c,v),tail) : S.Value}
  %Equal.sym(S.Value,S.set_row(S.extend_cells(xs,old),S.rows(xs),c,v),
             S.table(S.extend_cells(xs,put(old,c,v))),revised(xs,old,put(old,c,v),c,v,stored(old,c,v))) :
    {S.chain(S.update(_,owner(xs,old),4n),+q => edits(tail,S.word(S.rows(xs)),q)) == run(xs,put(old,c,v),tail) : S.Value}
  {==}

# Each result fixes all 14 columns, including unmodified defaults.
def fields(k: Nat, t: Nat, integer: Nat, left: S.Cell, right: S.Cell, ty: S.Cell, sym: S.Cell, aux: S.Cell) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  [S.Scalar{integer},S.Scalar{0n},S.Scalar{k},S.Scalar{B.low(32n,t)},n,n,n,left,right,n,ty,sym,n,aux]

def empty(k: Nat, t: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(k,t,0n,n,n,n,n,n)

def low(x: Nat) -> S.Cell:
  S.Scalar{B.low(32n,x)}

def answer(+xs: List<&2,List<&2,Nat>>, cells: List<&2,S.Cell>) -> S.Atom:
  S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(xs,cells)}}

def result(xs: List<&2,List<&2,Nat>>, cells: List<&2,S.Cell>) -> S.Value:
  S.Good{answer(xs,cells)}

def fits(+x: Nat) -> Type:
  {S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)) == S.bit(True{}) : S.Value}

def literal(k: Nat, t: Nat, value: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(k,t,value,n,n,n,n,n)

def guarded(xs: List<&2,List<&2,Nat>>, v: Bool, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),S.put(4n,S.table(xs),S.blank()),4n),+p =>
      S.bind(S.first(out),+i =>
        S.bind(S.choose(S.bit(v),S.update(S.apply(~S.revise,S.member(p,4n),
          S.apply(~S.pair,i,S.apply(~S.pair,S.word(0n),S.word(1n)))),p,4n),p),
          +q => S.apply(~S.pair,i,S.member(q,4n))))))

def branch(+xs: List<&2,List<&2,Nat>>, +v: Bool, +old: List<&2,S.Cell>) ->
  {guarded(xs,v,result(xs,old)) == result(xs,Bool.pick(List<&2,S.Cell>,v,put(old,0n,1n),old)) : S.Value}:
  match v:
    case False{}: {==}
    case True{}:
      +next = put(old,0n,1n)
      %Equal.sym(S.Value,S.set_row(S.extend_cells(xs,old),S.rows(xs),0n,1n),
                 S.table(S.extend_cells(xs,next)),revised(xs,old,next,0n,1n,stored(old,0n,1n))) :
        {S.bind(S.update(_,owner(xs,old),4n),+q => S.apply(~S.pair,S.word(S.rows(xs)),S.member(q,4n))) ==
         result(xs,next) : S.Value}
      {==}

def typed(x: Nat, t: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(38n,t,0n,n,n,low(x),n,n)

def variable(t: Nat, x: Nat, aux: S.Cell, value: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(17n,t,value,n,n,n,low(x),aux)

def narrow(x: Nat) -> S.Value:
  S.cast32(S.Exact{},S.word(x))

def binary(t: Nat, op: Nat, left: Nat, right: S.Cell) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(19n,t,op,low(left),right,n,n,n)

def accept(+flag: Bool, +x: Nat, ok: T.Active(S.bit(flag))) ->
  {S.within(flag,S.word(x)) == S.word(x) : S.Value}:
  match flag:
    case True{}:
      {==}
    case False{}:
      match ok:

def cast(+x: Nat, ok: {S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)) == S.bit(True{}) : S.Value}) ->
  {S.cast32(S.Exact{},S.word(x)) == S.word(B.low(32n,x)) : S.Value}:
  %Equal.sym(Bool,S.fits32(S.word(x)),Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x),N.signed32(x)) :
    {S.within(_,S.word(B.low(32n,x))) == S.word(B.low(32n,x)) : S.Value}
  accept(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x),B.low(32n,x),
    T.yes(S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)),ok))

def valid(+x: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)

def payload(k: S.Value, t: S.Value) -> S.Value:
  +none = S.boundary(False{},32n)
  +zero = S.word(0n)
  S.apply(~S.row_cell,zero,S.apply(~S.row_cell,zero,S.apply(~S.row_cell,k,S.apply(~S.row_cell,t,
    S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,
    S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,
    S.Good{S.PendingRow{Nil{}}}))))))))))))))

def build(+xs: List<&2,List<&2,Nat>>, k: S.Value, t: S.Value) -> S.Value:
  row = payload(k,t)
  S.apply(~S.pair,S.word(S.rows(xs)),S.apply(~S.push_row,S.table(xs),row))

def initial(+xs: List<&2,List<&2,Nat>>, +k: Nat, +t: Nat, ok: fits(t)) ->
  {build(xs,S.word(k),narrow(t)) == result(xs,empty(k,t)) : S.Value}:
  %Equal.sym(S.Value,narrow(t),S.word(B.low(32n,t)),cast(t,ok)) :
    {build(xs,S.word(k),_) == result(xs,empty(k,t)) : S.Value}
  {==}

def impossible(A: Type, bad: Empty) -> A:
  match bad:

def left(+a: Bool, +b: S.Value, ok: {S.choose(S.bit(a),b,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {S.bit(a) == S.bit(True{}) : S.Value}:
  match a:
    case True{}: {==}
    case False{}:
      impossible({S.bit(False{}) == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))

def right(+a: Bool, +b: S.Value, ok: {S.choose(S.bit(a),b,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {b == S.bit(True{}) : S.Value}:
  match a:
    case True{}: ok
    case False{}:
      impossible({b == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))

def forward(+flag: Bool, +result: S.Value, ok: T.Active(S.bit(flag))) ->
  {S.choose(S.bit(flag),result,S.Fault{}) == result : S.Value}:
  match flag:
    case True{}: {==}
    case False{}: match ok:

def set_variable(+xs: List<&2,List<&2,Nat>>, +t: Nat, +sym: Nat, +x: S.Value,
                 ok: {x == S.word(B.low(32n,sym)) : S.Value}) ->
  {run(xs,empty(17n,t),[Write{11n,x},Write{13n,S.word(1n)},Write{0n,S.word(t)}]) ==
   result(xs,variable(t,sym,S.Scalar{1n},t)) : S.Value}:
  +first = variable(t,sym,S.Ones{32n},0n)
  +second = variable(t,sym,S.Scalar{1n},0n)
  +last = variable(t,sym,S.Scalar{1n},t)
  +one : Edit = Write{13n,S.word(1n)}
  +value : Edit = Write{0n,S.word(t)}
  %Equal.sym(S.Value,run(xs,empty(17n,t),[Write{11n,x},one,value]),run(xs,first,[one,value]),
    step(xs,empty(17n,t),first,11n,x,B.low(32n,sym),[one,value],ok,{==})) :
    {_ == result(xs,last) : S.Value}
  %Equal.sym(S.Value,run(xs,first,[one,value]),run(xs,second,[value]),
    step(xs,first,second,13n,S.word(1n),1n,[value],{==},{==})) :
    {_ == result(xs,last) : S.Value}
  step(xs,second,last,0n,S.word(t),t,Nil{},{==},{==})

def set_binary(+xs: List<&2,List<&2,Nat>>, +op: Nat, +l: Nat, +r: Nat, +t: Nat, +x: S.Value, +y: S.Value,
               lv: {x == S.word(B.low(32n,l)) : S.Value}, rv: {y == S.word(B.low(32n,r)) : S.Value}) ->
  {run(xs,empty(19n,t),[Write{7n,x},Write{8n,y},Write{0n,S.word(op)}]) ==
   result(xs,binary(t,op,l,low(r))) : S.Value}:
  +first = binary(t,0n,l,S.Ones{32n})
  +second = binary(t,0n,l,low(r))
  +last = binary(t,op,l,low(r))
  +right : Edit = Write{8n,y}
  +value : Edit = Write{0n,S.word(op)}
  %Equal.sym(S.Value,run(xs,empty(19n,t),[Write{7n,x},right,value]),run(xs,first,[right,value]),
    step(xs,empty(19n,t),first,7n,x,B.low(32n,l),[right,value],lv,{==})) :
    {_ == result(xs,last) : S.Value}
  %Equal.sym(S.Value,run(xs,first,[right,value]),run(xs,second,[value]),
    step(xs,first,second,8n,y,B.low(32n,r),[value],rv,{==})) :
    {_ == result(xs,last) : S.Value}
  step(xs,second,last,0n,S.word(op),op,Nil{},{==},{==})
