import Base
import ./PathBound.bend as D
import ./Complement.bend as Twice
import ./Threshold.bend as H
import ./Edges.bend as E
import ./Requires.bend as Requires
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Links.bend as L
import ./Model.bend as Model
import ./Refine.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def loop(n: Nat) -> G.Expr:
  G.walk(n,3n,G.Binary{S.SignedGe{},G.Name{3n},G.Integer{0n}},
    G.Binary{S.Eq{},G.Name{3n},G.Name{2n}},G.Block{G.Return{G.Boolean{True{}}}},
    G.Column{G.Member{0n,7n},G.Pair{G.Name{3n},G.Integer{0n}}},G.Return{G.Boolean{False{}}})

def column(env: G.Env, v: S.Value) -> S.Value:
  S.apply(~S.column,S.member(G.lookup(env,0n),7n),S.apply(~S.pair,v,S.word(0n)))

def round(+env: G.Env, +v: S.Value, next: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
    S.choose(S.binary(S.Eq{},S.Exact{},v,G.lookup(env,2n)),S.bit(True{}),S.seq(column(env,v),next)),
    S.bit(False{}))

def one(+n: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{3n,v,env},p) ==
   round(env,v,G.execute(loop(n),G.Bind{3n,column(env,v),G.Bind{3n,v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{3n,v,env},p) ==
   Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),v) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      %translate(k,G.Bind{3n,v,env},column(env,v),p) :
        {G.execute(loop(1n+k),G.Bind{3n,v,env},p) == round(env,v,_) : S.Value}
      one(k,env,v,p)

def state(n: Nat, xs: List<&2,List<&2,Nat>>, inner: Nat, outer: Nat, i: Nat) -> S.Value:
  Model.walk(n,S.put(7n,S.table(xs),S.blank()),S.word(inner),S.word(outer),S.word(i))

def source(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,a,b),p) == state(1n+S.rows(xs),xs,a,b,a) : S.Value}:
  translate(1n+S.rows(xs),C.inputs(xs,a,b),S.word(a),p)

def translation(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) ->
  {Model.run(xs,a,b) == S.predicate(G.eval(C.tree(),C.inputs(xs,a,b),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,a,b),S.Exact{}),
     state(1n+S.rows(xs),xs,a,b,a),source(xs,a,b,S.Exact{})) :
    {Model.run(xs,a,b) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def carry(hit: Bool, +r: Bool, +n: Nat, +len: Nat, +v: S.Value, proof: D.Cutoff(len,n,v,S.bit(r))) ->
  D.Cutoff(1n+len,1n+n,S.choose(S.bit(hit),S.bit(True{}),v),S.bit(Bool.or(hit,r))):
  match hit:
    case True{}:
      (ok => {==},room => {==})
    case False{}:
      proof

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +i: Nat, +len: Nat, +r: Bool,
            active: {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool},
            inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
            rest: D.Cutoff(len,n,state(n,xs,a,b,L.next(xs,0n,False{},i)),S.bit(r))) ->
  D.Cutoff(1n+len,1n+n,state(1n+n,xs,a,b,i),S.bit(Bool.or(Nat.is_eq(i,b),r))):
  +x = S.cell(S.row_at(xs,i),0n)
  +root = S.put(7n,S.table(xs),S.blank())
  +hit = S.bit(Nat.is_eq(i,b))
  +step = S.within(Nat.is_lt(i,S.rows(xs)),S.word(x))
  +want = S.bit(Bool.or(Nat.is_eq(i,b),r))
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(i,0n)),True{},active) :
    D.Cutoff(1n+len,1n+n,S.choose(S.bit(_),S.choose(hit,S.bit(True{}),
      S.seq(step,Model.walk(n,root,S.word(a),S.word(b),step))),S.bit(False{})),want)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
    D.Cutoff(1n+len,1n+n,S.choose(hit,S.bit(True{}),S.bind(S.within(_,S.word(x)),
      +v => Model.walk(n,root,S.word(a),S.word(b),v))),want)
  carry(Nat.is_eq(i,b),r,n,len,state(n,xs,a,b,x),rest)

def finish(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +i: Nat,
           inactive: {Cmp.is_ge(Z.compare(i,0n)) == False{} : Bool}) ->
  {state(1n+n,xs,a,b,i) == S.bit(False{}) : S.Value}:
  +root = S.put(7n,S.table(xs),S.blank())
  +step = S.within(Nat.is_lt(i,S.rows(xs)),S.word(S.cell(S.row_at(xs,i),0n)))
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(i,0n)),False{},inactive) :
    {S.choose(S.bit(_),S.choose(S.bit(Nat.is_eq(i,b)),S.bit(True{}),
      S.seq(step,Model.walk(n,root,S.word(a),S.word(b),step))),S.bit(False{})) == S.bit(False{}) : S.Value}
  {==}

def search(ids: List<&2,Nat>, n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +i: Nat,
           path: L.Path(ids,xs,0n,False{},i)) ->
  D.Cutoff(S.count(ids),n,state(n,xs,a,b,i),S.bit(L.contains(ids,b))):
  match ids n:
    case +list 0n:
      (ok => Empty.absurd({S.Fault{} == S.bit(L.contains(list,b)) : S.Value},ok),
       room => Empty.absurd({S.Fault{} == S.bit(L.contains(list,b)) : S.Value},B.impossible(S.count(list),room)))
    case Nil{} 1n+ +k:
      %Equal.sym(S.Value,state(1n+k,xs,a,b,i),S.bit(False{}),
         finish(k,xs,a,b,i,L.negative(Z.compare(i,0n),path))) :
        D.Cutoff(0n,1n+k,_,S.bit(False{}))
      (ok => {==},room => {==})
    case +x <> +tail 1n+ +k:
      (eq,active,inside,rest) = path
      %Equal.sym(Nat,x,i,eq) :
        D.Cutoff(1n+S.count(tail),1n+k,state(1n+k,xs,a,b,i),S.bit(L.contains(_ <> tail,b)))
      advance(k,xs,a,b,i,S.count(tail),L.contains(tail,b),active,inside,
        search(tail,k,xs,a,b,L.next(xs,0n,False{},i),rest))

def widen(+k: Nat, +rows: Nat, +n: Nat, +v: S.Value, +w: S.Value, cap: Z.Below(k,1n+rows),
          proof: D.Cutoff(k,n,v,w)) -> D.Cutoff(rows,n,v,w):
  (partial,full) = proof
  (partial,room => full(H.grow(k,1n+rows,n,cap,room)))

def result(+ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
           path: L.Path(ids,xs,0n,False{},a), room: Z.Below(S.count(ids),1n+S.rows(xs))) ->
  {Model.run(xs,a,b) == Some{L.contains(ids,b)} : Maybe<&2,Bool>}:
  +n = S.rows(xs)
  +v = state(1n+n,xs,a,b,a)
  +w = S.bit(L.contains(ids,b))
  %D.answer(v,w,n,widen(S.count(ids),n,1n+n,v,w,room,search(ids,1n+n,xs,a,b,a,path))) :
    {Model.run(xs,a,b) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def cutoff(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, route: L.Route(S.rows(xs),xs,0n,False{},a)) ->
  D.Cutoff(S.rows(xs),n,state(n,xs,a,b,a),Laws.value(Model.run(xs,a,b))):
  (+ids,path,room) = route
  +v = state(n,xs,a,b,a)
  +rows = S.rows(xs)
  +k = S.count(ids)
  L.twice(L.Path(ids,xs,0n,False{},a),D.Cutoff(rows,n,v,Laws.value(Model.run(xs,a,b))),
    L.copy(ids,xs,0n,False{},a,path),left => right =>
    L.twice(Z.Below(k,1n+rows),D.Cutoff(rows,n,v,Laws.value(Model.run(xs,a,b))),
      Twice.twice(k,1n+rows,room),p => q =>
      %Equal.sym(Maybe<&2,Bool>,Model.run(xs,a,b),Some{L.contains(ids,b)},result(ids,xs,a,b,left,p)) :
        D.Cutoff(rows,n,v,Laws.value(_))
      widen(k,rows,n,v,S.bit(L.contains(ids,b)),q,search(ids,n,xs,a,b,a,right))))

def Laws.cutoff(n,xs,a,b,ok):
  +xs = xs
  +a = a
  cutoff(n,xs,a,b,L.finite(xs,0n,False{},a,ok))

def answer(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, route: L.Route(S.rows(xs),xs,0n,False{},a)) ->
  (&ids:List<&2,Nat> -> L.Path(ids,xs,0n,False{},a) &
    {Model.run(xs,a,b) == Some{L.contains(ids,b)} : Maybe<&2,Bool>}):
  (+ids,path,room) = route
  (ids,R.both(L.Path(ids,xs,0n,False{},a),
    {Model.run(xs,a,b) == Some{L.contains(ids,b)} : Maybe<&2,Bool>},L.copy(ids,xs,0n,False{},a,path),
    p => result(ids,xs,a,b,p,room)))

def Laws.ancestors(xs,a,b,ok):
  +xs = xs
  +a = a
  answer(xs,a,b,L.finite(xs,0n,False{},a,ok))

def total(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
          answer: (&ids:List<&2,Nat> -> L.Path(ids,xs,0n,False{},a) &
            {Model.run(xs,a,b) == Some{L.contains(ids,b)} : Maybe<&2,Bool>})) ->
  (&v:Bool -> {Model.run(xs,a,b) == Some{v} : Maybe<&2,Bool>}):
  (ids,path,eq) = answer
  (L.contains(ids,b),eq)

def Safety.total(xs,a,b,ok):
  +xs = xs
  +a = a
  +b = b
  total(xs,a,b,Laws.ancestors(xs,a,b,ok))

# Row zero has a negative parent. Row one points at row zero.
def nonempty(+x: Nat, eq: {Z.high(63n,x) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> &a:Nat -> &b:Nat ->
    {G.eval(Requires.entry(),C.inputs(xs,a,b),S.Exact{}) == S.bit(True{}) : S.Value}):
  ([[x],[0n]],(1n,(0n,
    %Equal.sym(Bool,Z.high(63n,x),True{},eq) :
      {L.valid(Bool.and(Bool.or(Cmp.is_lt(Z.order(_,False{},x,0n)),Nat.is_lt(x,0n)),True{}),
        False{},True{}) == S.bit(True{}) : S.Value}
    {==})))

def Safety.satisfiable():
  nonempty(Z.weight(63n),E.min_sign(63n))
