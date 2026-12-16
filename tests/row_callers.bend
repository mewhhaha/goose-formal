import Base
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Model.bend as New
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./IntegerNode.bend as I
import ./BooleanNode.bend as F
import ./TypeNode.bend as T
import ./Coro.bend as H
import ./BinaryNode.bend as D
import ./Member.bend as M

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
    case S.Scalar{+x} <> +t 1n++n:
      %stored(t,n,v) : {x <> S.set_cell(S.materialize(t),n,v) == x <> _ : List<&2,Nat>}
      {==}
    case S.Ones{+w} <> +t 1n++n:
      %stored(t,n,v) : {Z.mask(w) <> S.set_cell(S.materialize(t),n,v) == Z.mask(w) <> _ : List<&2,Nat>}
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

def result(+xs: List<&2,List<&2,Nat>>, cells: List<&2,S.Cell>) -> S.Value:
  S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(xs,cells)}}}

def fits(+x: Nat) -> Type:
  {S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)) == S.bit(True{}) : S.Value}

def literal(k: Nat, t: Nat, value: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(k,t,value,n,n,n,n,n)

def integer(+xs: List<&2,List<&2,Nat>>, +v: Nat, +t: Nat,
            ok: {G.eval(Requires.entry(),C.inputs(xs,12n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {I.run(xs,v,t) == result(xs,literal(12n,t,v)) : S.Value}:
  %Equal.sym(S.Value,New.run(xs,12n,t),S.Good{L.inserted(xs,12n,t)},L.append_node(xs,12n,t,ok)) :
    {begin(xs,[Write{0n,S.word(v)}],_) == result(xs,literal(12n,t,v)) : S.Value}
  step(xs,empty(12n,t),literal(12n,t,v),0n,S.word(v),v,Nil{},{==},{==})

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

def boolean(+xs: List<&2,List<&2,Nat>>, +v: Bool, +t: Nat,
            ok: {G.eval(Requires.entry(),C.inputs(xs,15n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {F.run(xs,v,t) == result(xs,Bool.pick(List<&2,S.Cell>,v,literal(15n,t,1n),empty(15n,t))) : S.Value}:
  %Equal.sym(S.Value,New.run(xs,15n,t),S.Good{L.inserted(xs,15n,t)},L.append_node(xs,15n,t,ok)) :
    {guarded(xs,v,_) == result(xs,Bool.pick(List<&2,S.Cell>,v,literal(15n,t,1n),empty(15n,t))) : S.Value}
  branch(xs,v,empty(15n,t))

def typed(x: Nat, t: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(38n,t,0n,n,n,low(x),n,n)

def type_node(+xs: List<&2,List<&2,Nat>>, +x: Nat, +t: Nat, valid: fits(x),
              ok: {G.eval(Requires.entry(),C.inputs(xs,38n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {T.run(xs,x,t) == result(xs,typed(x,t)) : S.Value}:
  +cast = S.cast32(S.Exact{},S.word(x))
  %Equal.sym(S.Value,New.run(xs,38n,t),S.Good{L.inserted(xs,38n,t)},L.append_node(xs,38n,t,ok)) :
    {begin(xs,[Write{10n,cast}],_) == result(xs,typed(x,t)) : S.Value}
  step(xs,empty(38n,t),typed(x,t),10n,cast,B.low(32n,x),Nil{},P.cast(x,valid),{==})

def variable(t: Nat, x: Nat, aux: S.Cell, value: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(17n,t,value,n,n,n,low(x),aux)

def narrow(x: Nat) -> S.Value:
  S.cast32(S.Exact{},S.word(x))

def coro_ident(+xs: List<&2,List<&2,Nat>>, +t: Nat, +sym: Nat, valid: fits(sym),
               ok: {G.eval(Requires.entry(),C.inputs(xs,17n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {H.run(xs,t,sym) == result(xs,variable(t,sym,S.Scalar{1n},t)) : S.Value}:
  +first = variable(t,sym,S.Ones{32n},0n)
  +second = variable(t,sym,S.Scalar{1n},0n)
  +last = variable(t,sym,S.Scalar{1n},t)
  +one : Edit = Write{13n,S.word(1n)}
  +value : Edit = Write{0n,S.word(t)}
  %Equal.sym(S.Value,New.run(xs,17n,t),S.Good{L.inserted(xs,17n,t)},L.append_node(xs,17n,t,ok)) :
    {begin(xs,[Write{11n,narrow(sym)},one,value],_) == result(xs,last) : S.Value}
  %Equal.sym(S.Value,run(xs,empty(17n,t),[Write{11n,narrow(sym)},one,value]),run(xs,first,[one,value]),
    step(xs,empty(17n,t),first,11n,narrow(sym),B.low(32n,sym),[one,value],P.cast(sym,valid),{==})) :
    {_ == result(xs,last) : S.Value}
  %Equal.sym(S.Value,run(xs,first,[one,value]),run(xs,second,[value]),
    step(xs,first,second,13n,S.word(1n),1n,[value],{==},{==})) :
    {_ == result(xs,last) : S.Value}
  step(xs,second,last,0n,S.word(t),t,Nil{},{==},{==})

def binary(t: Nat, op: Nat, left: Nat, right: S.Cell) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(19n,t,op,low(left),right,n,n,n)

def operation_binary(+xs: List<&2,List<&2,Nat>>, +op: Nat, +l: Nat, +r: Nat, +t: Nat,
                     lv: fits(l), rv: fits(r),
                     ok: {G.eval(Requires.entry(),C.inputs(xs,19n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {D.run(xs,op,l,r,t) == result(xs,binary(t,op,l,low(r))) : S.Value}:
  +first = binary(t,0n,l,S.Ones{32n})
  +second = binary(t,0n,l,low(r))
  +last = binary(t,op,l,low(r))
  +right : Edit = Write{8n,narrow(r)}
  +value : Edit = Write{0n,S.word(op)}
  %Equal.sym(S.Value,New.run(xs,19n,t),S.Good{L.inserted(xs,19n,t)},L.append_node(xs,19n,t,ok)) :
    {begin(xs,[Write{7n,narrow(l)},right,value],_) == result(xs,last) : S.Value}
  %Equal.sym(S.Value,run(xs,empty(19n,t),[Write{7n,narrow(l)},right,value]),run(xs,first,[right,value]),
    step(xs,empty(19n,t),first,7n,narrow(l),B.low(32n,l),[right,value],P.cast(l,lv),{==})) :
    {_ == result(xs,last) : S.Value}
  %Equal.sym(S.Value,run(xs,first,[right,value]),run(xs,second,[value]),
    step(xs,first,second,8n,narrow(r),B.low(32n,r),[value],P.cast(r,rv),{==})) :
    {_ == result(xs,last) : S.Value}
  step(xs,second,last,0n,S.word(op),op,Nil{},{==},{==})

# A second constructor runs before the first row receives its left link.
# Preserve the second row, including its distinct name token.
def both(xs: List<&2,List<&2,Nat>>, a: List<&2,S.Cell>, b: List<&2,S.Cell>) -> List<&2,List<&2,Nat>>:
  S.extend_cells(S.extend_cells(xs,a),b)

def earlier(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>, +v: Nat) ->
  {S.set_row(both(xs,a,b),S.rows(xs),7n,v) == S.table(both(xs,put(a,7n,v),b)) : S.Value}:
  match xs:
    case Nil{}:
      %stored(a,7n,v) :
        {S.table([S.set_cell(S.materialize(a),7n,v),S.materialize(b)]) ==
         S.table([_,S.materialize(b)]) : S.Value}
      {==}
    case +h <> +t:
      %earlier(t,a,b,v) :
        {S.prepend_row(h,S.set_row(both(t,a,b),S.rows(t),7n,v)) == S.prepend_row(h,_) : S.Value}
      {==}

def link(+i: S.Value, +p: S.Value, v: S.Value) -> S.Value:
  edits([Write{7n,v}],i,p)

def second(+i: S.Value, p: S.Value, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),p,4n),+q => link(i,q,S.cast32(S.Exact{},S.first(out)))))

def first(xs: List<&2,List<&2,Nat>>, base: Nat, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),S.put(4n,S.table(xs),S.blank()),4n),+p =>
      S.bind(S.first(out),+i => second(i,p,M.callee1(p,S.word(base))))))

def linked(+xs: List<&2,List<&2,Nat>>, a: List<&2,S.Cell>, b: List<&2,S.Cell>) -> S.Value:
  S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{both(xs,a,b)}}}

def commit(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>,
           +index: Nat, valid: fits(index)) ->
  {link(S.word(S.rows(xs)),S.put(4n,S.table(both(xs,a,b)),S.blank()),narrow(index)) ==
   linked(xs,put(a,7n,B.low(32n,index)),b) : S.Value}:
  +p = S.put(4n,S.table(both(xs,a,b)),S.blank())
  +v = B.low(32n,index)
  %Equal.sym(S.Value,narrow(index),S.word(v),P.cast(index,valid)) :
    {link(S.word(S.rows(xs)),p,_) == linked(xs,put(a,7n,v),b) : S.Value}
  %Equal.sym(S.Value,S.set_row(both(xs,a,b),S.rows(xs),7n,v),S.table(both(xs,put(a,7n,v),b)),earlier(xs,a,b,v)) :
    {S.chain(S.update(_,p,4n),+q => S.apply(~S.pair,S.word(S.rows(xs)),S.member(q,4n))) ==
     linked(xs,put(a,7n,v),b) : S.Value}
  {==}

def member_row(field: Nat, index: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  fields(21n,field,0n,low(index),n,n,n,n)

def member(+xs: List<&2,List<&2,Nat>>, +base: Nat, +field: Nat,
           left: {G.eval(Requires.entry(),C.inputs(xs,21n,field),S.Exact{}) == S.bit(True{}) : S.Value},
           right: {G.eval(Requires.entry(),C.inputs(xs,17n,base),S.Exact{}) == S.bit(True{}) : S.Value},
           valid: fits(S.rows(S.extend_cells(xs,empty(21n,field))))) ->
  {M.run(xs,base,field) ==
   linked(xs,member_row(field,S.rows(S.extend_cells(xs,empty(21n,field)))),empty(17n,base)) : S.Value}:
  +a = empty(21n,field)
  +b = empty(17n,base)
  +ys = S.extend_cells(xs,a)
  +index = S.rows(ys)
  %Equal.sym(S.Value,New.run(xs,21n,field),S.Good{L.inserted(xs,21n,field)},L.append_node(xs,21n,field,left)) :
    {first(xs,base,_) == linked(xs,member_row(field,index),b) : S.Value}
  %Equal.sym(S.Value,New.run(ys,17n,base),S.Good{L.inserted(ys,17n,base)},L.append_node(ys,17n,base,right)) :
    {second(S.word(S.rows(xs)),owner(xs,a),_) == linked(xs,member_row(field,index),b) : S.Value}
  commit(xs,a,b,index,valid)
