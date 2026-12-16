import Base
import ./NodeWrites.bend as N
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

def integer(+xs: List<&2,List<&2,Nat>>, +v: Nat, +t: Nat,
            ok: {G.eval(Requires.entry(),C.inputs(xs,12n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {I.run(xs,v,t) == N.result(xs,N.literal(12n,t,v)) : S.Value}:
  %Equal.sym(S.Value,New.run(xs,12n,t),S.Good{L.inserted(xs,12n,t)},L.append_node(xs,12n,t,ok)) :
    {N.begin(xs,[N.Write{0n,S.word(v)}],_) == N.result(xs,N.literal(12n,t,v)) : S.Value}
  N.step(xs,N.empty(12n,t),N.literal(12n,t,v),0n,S.word(v),v,Nil{},{==},{==})

def boolean(+xs: List<&2,List<&2,Nat>>, +v: Bool, +t: Nat,
            ok: {G.eval(Requires.entry(),C.inputs(xs,15n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {F.run(xs,v,t) == N.result(xs,Bool.pick(List<&2,S.Cell>,v,N.literal(15n,t,1n),N.empty(15n,t))) : S.Value}:
  %Equal.sym(S.Value,New.run(xs,15n,t),S.Good{L.inserted(xs,15n,t)},L.append_node(xs,15n,t,ok)) :
    {N.guarded(xs,v,_) == N.result(xs,Bool.pick(List<&2,S.Cell>,v,N.literal(15n,t,1n),N.empty(15n,t))) : S.Value}
  N.branch(xs,v,N.empty(15n,t))

def type_node(+xs: List<&2,List<&2,Nat>>, +x: Nat, +t: Nat, valid: N.fits(x),
              ok: {G.eval(Requires.entry(),C.inputs(xs,38n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {T.run(xs,x,t) == N.result(xs,N.typed(x,t)) : S.Value}:
  +cast = S.cast32(S.Exact{},S.word(x))
  %Equal.sym(S.Value,New.run(xs,38n,t),S.Good{L.inserted(xs,38n,t)},L.append_node(xs,38n,t,ok)) :
    {N.begin(xs,[N.Write{10n,cast}],_) == N.result(xs,N.typed(x,t)) : S.Value}
  N.step(xs,N.empty(38n,t),N.typed(x,t),10n,cast,B.low(32n,x),Nil{},P.cast(x,valid),{==})

def coro_ident(+xs: List<&2,List<&2,Nat>>, +t: Nat, +sym: Nat, valid: N.fits(sym),
               ok: {G.eval(Requires.entry(),C.inputs(xs,17n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {H.run(xs,t,sym) == N.result(xs,N.variable(t,sym,S.Scalar{1n},t)) : S.Value}:
  +last = N.variable(t,sym,S.Scalar{1n},t)
  +one : N.Edit = N.Write{13n,S.word(1n)}
  +value : N.Edit = N.Write{0n,S.word(t)}
  %Equal.sym(S.Value,New.run(xs,17n,t),S.Good{L.inserted(xs,17n,t)},L.append_node(xs,17n,t,ok)) :
    {N.begin(xs,[N.Write{11n,N.narrow(sym)},one,value],_) == N.result(xs,last) : S.Value}
  N.set_variable(xs,t,sym,N.narrow(sym),P.cast(sym,valid))

def operation_binary(+xs: List<&2,List<&2,Nat>>, +op: Nat, +l: Nat, +r: Nat, +t: Nat,
                     lv: N.fits(l), rv: N.fits(r),
                     ok: {G.eval(Requires.entry(),C.inputs(xs,19n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {D.run(xs,op,l,r,t) == N.result(xs,N.binary(t,op,l,N.low(r))) : S.Value}:
  +last = N.binary(t,op,l,N.low(r))
  +right : N.Edit = N.Write{8n,N.narrow(r)}
  +value : N.Edit = N.Write{0n,S.word(op)}
  %Equal.sym(S.Value,New.run(xs,19n,t),S.Good{L.inserted(xs,19n,t)},L.append_node(xs,19n,t,ok)) :
    {N.begin(xs,[N.Write{7n,N.narrow(l)},right,value],_) == N.result(xs,last) : S.Value}
  N.set_binary(xs,op,l,r,t,N.narrow(l),N.narrow(r),P.cast(l,lv),P.cast(r,rv))

# A second constructor runs before the first row receives its left link.
# Preserve the second row, including its distinct name token.
def both(xs: List<&2,List<&2,Nat>>, a: List<&2,S.Cell>, b: List<&2,S.Cell>) -> List<&2,List<&2,Nat>>:
  S.extend_cells(S.extend_cells(xs,a),b)

def earlier(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>, +v: Nat) ->
  {S.set_row(both(xs,a,b),S.rows(xs),7n,v) == S.table(both(xs,N.put(a,7n,v),b)) : S.Value}:
  match xs:
    case Nil{}:
      %N.stored(a,7n,v) :
        {S.table([S.set_cell(S.materialize(a),7n,v),S.materialize(b)]) ==
         S.table([_,S.materialize(b)]) : S.Value}
      {==}
    case +h <> +t:
      %earlier(t,a,b,v) :
        {S.prepend_row(h,S.set_row(both(t,a,b),S.rows(t),7n,v)) == S.prepend_row(h,_) : S.Value}
      {==}

def link(+i: S.Value, +p: S.Value, v: S.Value) -> S.Value:
  N.edits([N.Write{7n,v}],i,p)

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
           +index: Nat, valid: N.fits(index)) ->
  {link(S.word(S.rows(xs)),S.put(4n,S.table(both(xs,a,b)),S.blank()),N.narrow(index)) ==
   linked(xs,N.put(a,7n,B.low(32n,index)),b) : S.Value}:
  +p = S.put(4n,S.table(both(xs,a,b)),S.blank())
  +v = B.low(32n,index)
  %Equal.sym(S.Value,N.narrow(index),S.word(v),P.cast(index,valid)) :
    {link(S.word(S.rows(xs)),p,_) == linked(xs,N.put(a,7n,v),b) : S.Value}
  %Equal.sym(S.Value,S.set_row(both(xs,a,b),S.rows(xs),7n,v),S.table(both(xs,N.put(a,7n,v),b)),earlier(xs,a,b,v)) :
    {S.chain(S.update(_,p,4n),+q => S.apply(~S.pair,S.word(S.rows(xs)),S.member(q,4n))) ==
     linked(xs,N.put(a,7n,v),b) : S.Value}
  {==}

def member_row(field: Nat, index: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  N.fields(21n,field,0n,N.low(index),n,n,n,n)

def member(+xs: List<&2,List<&2,Nat>>, +base: Nat, +field: Nat,
           left: {G.eval(Requires.entry(),C.inputs(xs,21n,field),S.Exact{}) == S.bit(True{}) : S.Value},
           right: {G.eval(Requires.entry(),C.inputs(xs,17n,base),S.Exact{}) == S.bit(True{}) : S.Value},
           valid: N.fits(S.rows(S.extend_cells(xs,N.empty(21n,field))))) ->
  {M.run(xs,base,field) ==
   linked(xs,member_row(field,S.rows(S.extend_cells(xs,N.empty(21n,field)))),N.empty(17n,base)) : S.Value}:
  +a = N.empty(21n,field)
  +b = N.empty(17n,base)
  +ys = S.extend_cells(xs,a)
  +index = S.rows(ys)
  %Equal.sym(S.Value,New.run(xs,21n,field),S.Good{L.inserted(xs,21n,field)},L.append_node(xs,21n,field,left)) :
    {first(xs,base,_) == linked(xs,member_row(field,index),b) : S.Value}
  %Equal.sym(S.Value,New.run(ys,17n,base),S.Good{L.inserted(ys,17n,base)},L.append_node(ys,17n,base,right)) :
    {second(S.word(S.rows(xs)),N.owner(xs,a),_) == linked(xs,member_row(field,index),b) : S.Value}
  commit(xs,a,b,index,valid)
