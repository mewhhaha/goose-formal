import Base
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as R
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./KeySearch.bend as K
import ./Cursor32.bend as D
import ./LinkedGuard.bend as J
import ./WalkAgreement.bend as T

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,i,key),p) == Model.run(xs,i,key) : S.Value}:
  +first = D.seed(xs,i,4n)
  +env = C.inputs(xs,i,key)
  +fuel : Nat = 1n+S.rows(xs)
  %T.translate(fuel,env,first,p) :
    {G.eval(C.tree(),C.inputs(xs,i,key),p) == K.guard(L.child(),Z.compare(i,0n),S.seq(first,_)) : S.Value}
  {==}

def state(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat, key: Nat, j: Nat) -> S.Value:
  L.cursor(n,C.inputs(xs,i,key),S.word(j))

def branch(+sign: Cmp, +inside: Bool, +child: Bool, +a: Nat, +row: List<&2,Nat>, +key: Nat,
           f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(
    S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(S.cell(row,11n)))),S.word(key)),
    Bool.pick(S.Value,child,S.widen32(S.within(inside,S.word(S.cell(row,8n)))),S.word(a)),
    S.bind(S.within(inside,S.word(S.cell(row,6n))),f)),K.missing()) ==
    K.step(Cmp.is_lt(sign),inside,K.hit(row,key),K.value(child,a,row),f(S.word(S.cell(row,6n)))) : S.Value}:
  match sign inside child:
    case LT{} _ _: {==}
    case EQ{} False{} _: {==}
    case GT{} False{} _: {==}
    case EQ{} True{} True{}: {==}
    case GT{} True{} True{}: {==}
    case EQ{} True{} False{}: {==}
    case GT{} True{} False{}: {==}

def link(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat, +j: Nat) ->
  {state(n,xs,i,key,j) == L.scan(n,xs,key,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +a = D.wide(j)
      +inside = Nat.is_lt(a,S.rows(xs))
      +row = S.row_at(xs,a)
      +next = S.cell(row,6n)
      +out = K.value(L.child(),a,row)
      %link(k,xs,i,key,next) :
        {state(1n+k,xs,i,key,j) == K.step(Cmp.is_lt(Z.compare(a,0n)),inside,K.hit(row,key),out,_) : S.Value}
      %J.zero(j) :
        {state(1n+k,xs,i,key,j) == K.step(Cmp.is_lt(_),inside,K.hit(row,key),out,state(k,xs,i,key,next)) : S.Value}
      branch(Z.compare32(j,0n),inside,L.child(),a,row,key,+v => L.cursor(k,C.inputs(xs,i,key),v))

def read(+inside: Bool, +j: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.within(inside,S.word(j)),f) == S.within(inside,f(S.word(j))) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def agreement(+xs: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat) ->
  {Model.run(xs,i,key) == L.result(xs,i,key) : S.Value}:
  +fuel : Nat = 1n+S.rows(xs)
  +first = D.value(xs,i,4n)
  +inside = Nat.is_lt(i,S.rows(xs))
  +sign = Z.compare(i,0n)
  %link(fuel,xs,i,key,first) :
    {Model.run(xs,i,key) == K.guard(L.child(),sign,S.within(inside,_)) : S.Value}
  %read(inside,first,+v => L.cursor(fuel,C.inputs(xs,i,key),v)) :
    {Model.run(xs,i,key) == K.guard(L.child(),sign,_) : S.Value}
  {==}

def complete(+inside: Bool, +v: S.Value, ok: A.Truth(inside), good: K.Total(v)) ->
  K.Total(S.within(inside,v)):
  match inside:
    case True{}: good
    case False{}: match ok:

def safe(+xs: List<&2,List<&2,Nat>>, +key: Nat, +inside: Bool, +first: Nat,
         proof: A.Truth(inside) & A.Truth(D.path(xs,6n,first))) ->
  K.Total(S.within(inside,L.scan(1n+S.rows(xs),xs,key,first))):
  (valid,chain) = proof
  complete(inside,L.scan(1n+S.rows(xs),xs,key,first),valid,
    K.finite(1n+S.rows(xs),xs,key,L.child(),Nil{},D.wide(first),chain))

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat,
          allowed: {G.eval(R.entry(),C.inputs(xs,i,key),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  K.Total(Model.run(xs,i,key)):
  +first = D.value(xs,i,4n)
  +in_range = Nat.is_lt(i,S.rows(xs))
  %Equal.sym(S.Value,Model.run(xs,i,key),L.result(xs,i,key),agreement(xs,i,key)) : K.Total(_)
  K.allowed(L.child(),Z.compare(i,0n),D.condition(in_range,first,xs,6n),
    S.within(in_range,L.scan(1n+S.rows(xs),xs,key,first)),allowed,
    ok => safe(xs,key,in_range,first,D.accepted(in_range,first,xs,6n,ok)))

def empty(+xs: List<&2,List<&2,Nat>>, +j: Nat, signed: {Z.compare(D.wide(j),0n) == LT{} : Cmp}) ->
  {D.condition(True{},j,xs,6n) == S.bit(True{}) : S.Value}:
  +i = D.wide(j)
  +next = D.wide(D.value(xs,i,6n))
  %Equal.sym(Cmp,Z.compare(i,0n),LT{},signed) :
    {S.bit(Bool.or(Cmp.is_lt(_),Bool.and(Nat.is_lt(i,S.rows(xs)),
      S.acyclic(S.rows(xs),xs,6n,True{},S.Always{},[i],next)))) == S.bit(True{}) : S.Value}
  {==}

def witness(+j: Nat, sign: {Z.high(31n,j) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> &i:Nat -> &key:Nat ->
    {G.eval(R.entry(),C.inputs(xs,i,key),S.Exact{}) == S.bit(True{}) : S.Value}):
  +rows : List<&2,List<&2,Nat>> = [[0n,0n,0n,0n,j]]
  (rows,0n,0n,empty(rows,j,D.negative(j,sign)))
