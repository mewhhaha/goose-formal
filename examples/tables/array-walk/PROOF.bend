import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Chains.bend as C
import ./Links.bend as K
import ./Goose.bend as G
import ./Capture.bend as T
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./WalkFinish.bend as F

def root(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def state(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, a: Nat, i: Nat) -> S.Value:
  M.walk(n,root(xs,ys),S.word(a),S.word(i))

def tag(inside: Bool, k: Nat, want: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(k)),S.word(want))

def after(sign: Cmp, +inside: Bool, +k: Nat, i: Nat) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),
      S.binary(S.Or{},S.Exact{},tag(inside,k,5n),tag(inside,k,6n))),S.word(i),S.boundary(True{},0n))

def either(a: Bool, b: Bool, +i: Nat) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),S.word(i),S.boundary(True{},0n)) ==
   Bool.pick(S.Value,Bool.or(a,b),S.word(i),S.boundary(True{},0n)) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def settled(sign: Cmp, inside: Bool, +k: Nat, +i: Nat) ->
  {after(sign,inside,k,i) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.boundary(True{},0n),S.within(inside,
     Bool.pick(S.Value,Bool.or(Nat.is_eq(k,5n),Nat.is_eq(k,6n)),S.word(i),S.boundary(True{},0n)))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: either(Nat.is_eq(k,5n),Nat.is_eq(k,6n),i)
    case GT{} True{}: either(Nat.is_eq(k,5n),Nat.is_eq(k,6n),i)

def last(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  after(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),S.cell(S.row_at(ys,i),0n),i)

def exit(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> {last(ys,i) == L.answer(ys,i) : S.Value}:
  settled(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),S.cell(S.row_at(ys,i),0n),i)

def choice(b: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat, +x: S.Value, +v: S.Value, +y: S.Value,
           go: {x == L.finish(ys,v) : S.Value}, stop: {y == L.answer(ys,i) : S.Value}) ->
  {S.choose(S.bit(b),x,y) == L.finish(ys,Bool.pick(S.Value,b,v,S.word(i))) : S.Value}:
  match b:
    case True{}: go
    case False{}: stop

def step(sign: Cmp, inside: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +j: Nat,
         +v: S.Value, +y: S.Value, f: @+x:S.Value -> S.Value,
         go: {f(S.word(j)) == L.finish(ys,v) : S.Value}, stop: {y == L.answer(ys,i) : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),tag(inside,k,7n)),
     S.bind(S.within(inside,S.word(j)),f),y) ==
   L.finish(ys,C.select(Cmp.is_lt(sign),inside,Nat.is_eq(k,7n),i,v)) : S.Value}:
  match sign inside:
    case LT{} _: stop
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: choice(Nat.is_eq(k,7n),ys,i,f(S.word(j)),v,y,go,stop)
    case GT{} True{}: choice(Nat.is_eq(k,7n),ys,i,f(S.word(j)),v,y,go,stop)

def connect(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat) ->
  {state(n,xs,ys,a,i) == L.finish(ys,L.follow(n,ys,i)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(ys,i)
      +j = S.cell(row,1n)
      +r = root(xs,ys)
      step(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),ys,i,S.cell(row,0n),j,
        L.follow(k,ys,j),last(ys,i),+v => M.walk(k,r,S.word(a),v),connect(k,xs,ys,a,j),exit(ys,i))

# The guard and the seed come first. Both run before any type is read.
def begin(negative: Bool, inside: Bool, +t: Nat, f: @+x:S.Value -> S.Value) -> S.Value:
  S.choose(S.bit(negative),S.boundary(True{},0n),S.bind(S.widen32(S.within(inside,S.word(t))),f))

def entry(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, f: @+x:S.Value -> S.Value) -> S.Value:
  begin(Cmp.is_lt(Z.compare(a,0n)),Nat.is_lt(a,S.rows(xs)),S.cell(S.row_at(xs,a),10n),f)

def seed(+xs: List<&2,List<&2,Nat>>, +a: Nat) -> S.Value:
  S.widen32(S.within(Nat.is_lt(a,S.rows(xs)),S.word(S.cell(S.row_at(xs,a),10n))))

def prologue(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,ys,a),p) ==
   S.choose(S.bit(Cmp.is_lt(Z.compare(a,0n))),S.boundary(True{},0n),
     S.seq(seed(xs,a),G.execute(F.loop(1n+S.rows(ys)),G.Bind{2n,seed(xs,a),T.inputs(xs,ys,a)},p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,ys,a),p) == M.run(xs,ys,a) : S.Value}:
  +v = seed(xs,a)
  %F.translate(1n+S.rows(ys),T.inputs(xs,ys,a),v,p) :
    {G.eval(T.tree(),T.inputs(xs,ys,a),p) ==
     S.choose(S.bit(Cmp.is_lt(Z.compare(a,0n))),S.boundary(True{},0n),S.seq(v,_)) : S.Value}
  prologue(xs,ys,a,p)

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat) ->
  {M.run(xs,ys,a) == G.eval(T.tree(),T.inputs(xs,ys,a),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,ys,a),S.Exact{}),M.run(xs,ys,a),source(xs,ys,a,S.Exact{}))

def started(negative: Bool, inside: Bool, +t: Nat, +v: S.Value, f: @+x:S.Value -> S.Value,
            eq: {f(S.word(S.link(True{},t))) == v : S.Value}) ->
  {begin(negative,inside,t,f) ==
   Bool.pick(S.Value,negative,S.boundary(True{},0n),S.within(inside,v)) : S.Value}:
  match negative inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: eq

def L.array(xs,ys,a):
  +xs = xs
  +ys = ys
  +a = a
  +n : Nat = 1n+S.rows(ys)
  +i = L.first(xs,a)
  +r = root(xs,ys)
  started(Cmp.is_lt(Z.compare(a,0n)),Nat.is_lt(a,S.rows(xs)),S.cell(S.row_at(xs,a),10n),
    L.finish(ys,L.follow(n,ys,i)),+v => M.walk(n,r,S.word(a),v),connect(n,xs,ys,a,i))

def Good(v: S.Value) -> Type:
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value})

def settle(sign: Bool, inside: Bool, seen: Bool, active: Bool, hit: Bool, +j: Nat,
           done: C.Done(sign,inside,seen,active)) ->
  Good(Bool.pick(S.Value,sign,S.boundary(True{},0n),S.within(inside,
    Bool.pick(S.Value,hit,S.word(j),S.boundary(True{},0n))))):
  match sign inside hit:
    case True{} _ _: (S.Limit{True{},0n},{==})
    case False{} False{} _:
      match done:
    case False{} True{} True{}: (S.Word{j},{==})
    case False{} True{} False{}: (S.Limit{True{},0n},{==})

def ends(ids: List<&2,Nat>, +ys: List<&2,List<&2,Nat>>, +visited: List<&2,Nat>, +i: Nat, +j: Nat,
         path: C.Path(ids,ys,1n,False{},L.gate(),visited,i,j)) -> Good(L.answer(ys,j)):
  match ids:
    case Nil{}:
      (eq,done) = path
      +row = S.row_at(ys,i)
      +k = S.cell(row,0n)
      %eq : Good(L.answer(ys,_))
      settle(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),S.seen(visited,i),
        S.follows(L.gate(),i,row),Bool.or(Nat.is_eq(k,5n),Nat.is_eq(k,6n)),i,done)
    case x <> tail:
      (eq,step,rest) = path
      ends(tail,ys,i <> visited,K.next(ys,1n,False{},i),j,rest)

def total(+ys: List<&2,List<&2,Nat>>, +i: Nat,
          found: C.Answer(1n+S.rows(ys),ys,1n,False{},L.gate(),Nil{},i,L.follow(1n+S.rows(ys),ys,i))) ->
  Good(L.finish(ys,L.follow(1n+S.rows(ys),ys,i))):
  (ids,+j,path,len,end) = found
  %Equal.sym(S.Value,L.follow(1n+S.rows(ys),ys,i),S.word(j),end) : Good(L.finish(ys,_))
  ends(ids,ys,Nil{},i,j,path)

def Admitted(negative: Bool, +inside: Bool, t: Nat, ys: List<&2,List<&2,Nat>>) -> Type:
  {S.choose(S.bit(negative),S.bit(True{}),S.choose(S.bit(inside),
     S.check_path(S.widen32(S.within(inside,S.word(t))),S.table(ys),1n,False{},L.gate()),S.bit(False{}))) ==
   S.bit(True{}) : S.Value}

def admitted(negative: Bool, inside: Bool, +t: Nat, +ys: List<&2,List<&2,Nat>>,
             ok: Admitted(negative,inside,t,ys)) ->
  Good(Bool.pick(S.Value,negative,S.boundary(True{},0n),S.within(inside,
    L.finish(ys,L.follow(1n+S.rows(ys),ys,S.link(True{},t)))))):
  match negative inside:
    case True{} _: (S.Limit{True{},0n},{==})
    case False{} True{}:
      +i = S.link(True{},t)
      total(ys,i,C.finite(ys,1n,False{},L.gate(),i,ok))
    case False{} False{}:
      Empty.absurd(Good(S.Fault{}),
        %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : K.Enabled(_)
        Unit{})

def Safety.total(xs,ys,a,ok):
  +xs = xs
  +ys = ys
  +a = a
  %Equal.sym(S.Value,M.run(xs,ys,a),L.result(xs,ys,a),L.array(xs,ys,a)) : Good(_)
  admitted(Cmp.is_lt(Z.compare(a,0n)),Nat.is_lt(a,S.rows(xs)),S.cell(S.row_at(xs,a),10n),ys,ok)

# A reference to an array type.
def Safety.satisfiable():
  ([[0n]],[[7n,1n],[5n]],0n,{==})
