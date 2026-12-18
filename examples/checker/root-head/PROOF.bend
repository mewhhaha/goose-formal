import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./RootNumber.bend as N
import ./LAWS.bend as L

def get(+xs: List<&2,List<&2,Nat>>, +i: Nat, +sign: Bool) -> S.Value:
  +n = S.rows(xs)
  S.choose(S.bit(Cmp.is_ge(Z.order(sign,Z.high(63n,n),i,n))),S.boundary(True{},0n),
    S.widen32(S.within(Nat.is_lt(i,n),S.word(S.cell(S.row_at(xs,i),0n)))))

def bounded(+huge: Bool, +order: Cmp, +v: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(Bool.pick(Cmp,huge,GT{},order))),S.boundary(True{},0n),
     S.widen32(S.within(Cmp.is_lt(order),S.word(v)))) ==
   S.Good{Bool.pick(S.Atom,Bool.and(Bool.not(huge),Cmp.is_lt(order)),
     S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n})} : S.Value}:
  match huge order:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def loaded(+huge: Bool, +i: Nat, +n: Nat, +v: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(Z.order(False{},huge,i,n))),S.boundary(True{},0n),
     S.widen32(S.within(Nat.is_lt(i,n),S.word(v)))) ==
   S.Good{Bool.pick(S.Atom,Bool.and(Bool.not(huge),Nat.is_lt(i,n)),
     S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n})} : S.Value}:
  match huge:
    case True{}: {==}
    case False{}: bounded(False{},Nat.cmp(i,n),v)

def direct(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> {get(xs,i,False{}) == S.Good{L.lookup(xs,i)} : S.Value}:
  +n = S.rows(xs)
  loaded(Z.high(63n,n),i,n,S.cell(S.row_at(xs,i),0n))

def check(+safe: Bool, +a: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(safe),S.calculate(S.Minus{},True{},S.Exact{},S.checked(safe,a),S.word(1n)))

def use(+ys: List<&2,List<&2,Nat>>, +index: S.Value) -> S.Value:
  S.bind(index,+v => S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.length(S.table(ys))),
    S.boundary(True{},0n),S.widen32(S.apply(~S.column,S.table(ys),S.apply(~S.pair,v,S.word(0n))))))

def minus(+ys: List<&2,List<&2,Nat>>, safe: Bool, +a: Nat) -> S.Value:
  use(ys,S.calculate(S.Minus{},False{},S.Exact{},S.checked(safe,a),S.word(1n)))

def nonnegative(+i: Nat) -> {Cmp.is_ge(Nat.cmp(i,0n)) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+_: {==}

def minus_ok(+i: Nat) -> Bool:
  S.safe(S.Minus{},63n,0n,i)

def magnitude(+i: Nat) -> Nat:
  S.difference(64n,0n,i)

def difference(+a: Nat) -> Nat:
  S.difference(64n,a,1n)

def wrapping(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +neg: Bool) -> S.Value:
  +j = difference(magnitude(i))
  S.choose(S.bit(Cmp.is_ge(Z.order(neg,False{},i,0n))),get(xs,i,neg),get(ys,j,Z.high(63n,j)))

def selected(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +neg: Bool,
             lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
             eq: {neg == True{} : Bool} -> {S.difference(64n,0n,i) == 1n+j : Nat}) ->
  {wrapping(xs,ys,i,neg) == S.Good{Bool.pick(S.Atom,neg,L.lookup(ys,j),L.lookup(xs,i))} : S.Value}:
  match neg:
    case False{}:
      +k = difference(magnitude(i))
      %Equal.sym(Bool,Cmp.is_ge(Nat.cmp(i,0n)),True{},nonnegative(i)) :
        {S.choose(S.bit(_),get(xs,i,False{}),get(ys,k,Z.high(63n,k))) == S.Good{L.lookup(xs,i)} : S.Value}
        direct(xs,i)
    case True{}:
      %Equal.sym(Nat,magnitude(i),1n+j,eq({==})) :
        {get(ys,difference(_),Z.high(63n,difference(_))) == S.Good{L.lookup(ys,j)} : S.Value}
      %Equal.sym(Nat,difference(1n+j),j,N.decrement(j)) :
        {get(ys,_,Z.high(63n,_)) == S.Good{L.lookup(ys,j)} : S.Value}
      %Equal.sym(Bool,Z.high(63n,j),False{},lo({==})) : {get(ys,j,_) == S.Good{L.lookup(ys,j)} : S.Value}
        direct(ys,j)

def widen(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +i: Nat, same: {B.low(64n,value) == i : Nat}) ->
  {wrapping(xs,ys,i,Z.high(63n,i)) ==
    S.Good{Bool.pick(S.Atom,Z.high(63n,i),L.lookup(ys,N.index(63n,value)),L.lookup(xs,i))} : S.Value}:
  %same : {wrapping(xs,ys,_,Z.high(63n,_)) ==
    S.Good{Bool.pick(S.Atom,Z.high(63n,_),L.lookup(ys,N.index(63n,value)),L.lookup(xs,_))} : S.Value}
    selected(xs,ys,B.low(64n,value),N.index(63n,value),Z.high(63n,B.low(64n,value)),
      test => N.second(63n,value,test),test => N.first(63n,value,test))

def modulo(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,value),S.Modulo{m}) ==
   wrapping(xs,ys,S.bits64(value),Z.high(63n,S.bits64(value))) : S.Value}:
  {==}

def checked_result(+ys: List<&2,List<&2,Nat>>, +a: Nat, +safe: Bool) ->
  {use(ys,S.checked(safe,a)) == S.choose(S.bit(safe),get(ys,a,Z.high(63n,a)),S.Fault{}) : S.Value}:
  match safe:
    case True{}: {==}
    case False{}: {==}

def exact_minus(+ys: List<&2,List<&2,Nat>>, +safe: Bool, +a: Nat) ->
  {minus(ys,safe,a) ==
   S.choose(check(safe,a),get(ys,difference(a),Z.high(63n,difference(a))),S.Fault{}) : S.Value}:
  match safe:
    case False{}: {==}
    case True{}: checked_result(ys,difference(a),S.safe(S.Minus{},63n,a,1n))

def guard(+direct: Bool, +node: S.Value, +ys: List<&2,List<&2,Nat>>, +safe: Bool, +a: Nat) ->
  {S.choose(S.bit(direct),node,minus(ys,safe,a)) ==
   S.choose(S.choose(S.bit(direct),S.bit(True{}),check(safe,a)),
     S.choose(S.bit(direct),node,get(ys,difference(a),Z.high(63n,difference(a)))),S.Fault{}) : S.Value}:
  match direct:
    case True{}: {==}
    case False{}: exact_minus(ys,safe,a)

def domain(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +m: Nat) ->
  {M.run(xs,ys,value) == S.choose(G.eval(Req.entry(),C.inputs(xs,ys,value),S.Exact{}),
    G.eval(C.tree(),C.inputs(xs,ys,value),S.Modulo{m}),S.Fault{}) : S.Value}:
  +i = S.bits64(value)
  guard(Cmp.is_ge(Z.compare(i,0n)),get(xs,i,Z.high(63n,i)),ys,minus_ok(i),magnitude(i))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,value),S.Modulo{m}) ==
   S.Good{Bool.pick(S.Atom,Z.high(63n,S.bits64(value)),L.lookup(ys,N.index(63n,value)),L.lookup(xs,S.bits64(value)))} : S.Value}:
  Equal.trans(S.Value,G.eval(C.tree(),C.inputs(xs,ys,value),S.Modulo{m}),
    wrapping(xs,ys,S.bits64(value),Z.high(63n,S.bits64(value))),
    S.Good{Bool.pick(S.Atom,Z.high(63n,S.bits64(value)),L.lookup(ys,N.index(63n,value)),L.lookup(xs,S.bits64(value)))},
    modulo(xs,ys,value,m),widen(xs,ys,value,S.bits64(value),{==}))

def L.wrapped(xs,ys,value,m):
  +xs = xs
  +ys = ys
  +value = value
  +m = m
  (domain(xs,ys,value,m),result(xs,ys,value,m))

def admitted(+exact: S.Value, +test: S.Value, +wrapped: S.Value, +answer: S.Value,
             mode: {exact == S.choose(test,wrapped,S.Fault{}) : S.Value},
             ok: {test == S.bit(True{}) : S.Value}, actual: {wrapped == answer : S.Value}) ->
  {exact == answer : S.Value}:
  %Equal.sym(S.Value,exact,S.choose(test,wrapped,S.Fault{}),mode) : {_ == answer : S.Value}
  %Equal.sym(S.Value,test,S.bit(True{}),ok) : {S.choose(_,wrapped,S.Fault{}) == answer : S.Value}
    actual

def L.root(xs,ys,value,allowed):
  +xs = xs
  +ys = ys
  +value = value
  admitted(M.run(xs,ys,value),G.eval(Req.entry(),C.inputs(xs,ys,value),S.Exact{}),
    G.eval(C.tree(),C.inputs(xs,ys,value),S.Modulo{0n}),
    S.Good{Bool.pick(S.Atom,Z.high(63n,S.bits64(value)),L.lookup(ys,N.index(63n,value)),L.lookup(xs,S.bits64(value)))},
    domain(xs,ys,value,0n),allowed,result(xs,ys,value,0n))

def Safety.total(xs,ys,value,ok):
  +xs = xs
  +ys = ys
  +value = value
  (Bool.pick(S.Atom,Z.high(63n,S.bits64(value)),L.lookup(ys,N.index(63n,value)),L.lookup(xs,S.bits64(value))),L.root(xs,ys,value,ok))

def Safety.satisfiable():
  ([],[],0n,{==})
