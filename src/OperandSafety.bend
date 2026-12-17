import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Chains.bend as Ch
import ./Contracts.bend as K
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./NodeLinks.bend as R
import ./NodeWrites.bend as N
import ./OperandDecision.bend as D
import ./OperandRows.bend as O
import ./OperandSource.bend as P
import ./PathUse.bend as U
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Token.bend as T
import ./WalkAgreement.bend as A

def Allowed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat) -> Type:
  {G.eval(Q.entry(),C.inputs(xs,ys,a,t,b),S.Exact{}) == S.bit(True{}) : S.Value}

def guard(ys: List<&2,List<&2,Nat>>,t: Nat) -> S.Value:
  Ch.condition(ys,1n,False{},D.gate(),t)

def fit(+v: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),v)),v)

def field(+inside: Bool,x: Nat,a: Nat,i: Nat) -> S.Value:
  +v = S.widen32(S.within(inside,S.word(x)))
  S.binary(S.And{},S.Exact{},S.choose(S.bit(inside),fit(v),S.bit(False{})),
    S.choose(S.bit(N.valid(a)),S.bit(N.valid(i)),S.bit(False{})))

def bound(array: Bool,+xs: List<&2,List<&2,Nat>>,a: Nat,+b: Nat) -> S.Value:
  match array:
    case True{}: R.checks(a,b,1n+S.rows(xs),2n+S.rows(xs))
    case False{}: field(Nat.is_lt(b,S.rows(xs)),S.cell(S.row_at(xs,b),3n),a,1n+S.rows(xs))

def required(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,v: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},v,S.word(S.rows(ys))),bound(L.array(),xs,a,b))

def entry(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,ok: Allowed(xs,ys,a,t,b)) ->
  {guard(ys,t) == S.bit(True{}) : S.Value} &
  {required(xs,ys,a,t,b,D.endpoint(ys,t)) == S.bit(True{}) : S.Value}:
  +ok : {G.eval(Q.entry(),C.inputs(xs,ys,a,t,b),S.Exact{}) == S.bit(True{}) : S.Value} = ok
  +path = S.acyclic(1n+S.rows(ys),ys,1n,False{},D.gate(),Nil{},t)
  +rest = required(xs,ys,a,t,b,D.endpoint(ys,t))
  (N.left(path,rest,ok),N.right(path,rest,ok))

def Valid(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat) -> Type:
  {guard(ys,t) == S.bit(True{}) : S.Value} &
  {bound(L.array(),xs,a,b) == S.bit(True{}) : S.Value} &
  (&j:Nat -> {D.endpoint(ys,t) == S.word(j) : S.Value} & {S.bit(Nat.is_lt(j,S.rows(ys))) == S.bit(True{}) : S.Value})

def endpoint(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,test: {guard(ys,t) == S.bit(True{}) : S.Value},
             rest: {required(xs,ys,a,t,b,D.endpoint(ys,t)) == S.bit(True{}) : S.Value},
             result: Ch.Answer(1n+S.rows(ys),ys,1n,False{},D.gate(),Nil{},t,D.endpoint(ys,t))) ->
  Valid(xs,ys,a,t,b):
  (ids,j,path,len,end) = result
  +j = j
  +end : {D.endpoint(ys,t) == S.word(j) : S.Value} = end
  +after : {required(xs,ys,a,t,b,S.word(j)) == S.bit(True{}) : S.Value} =
    %end : {required(xs,ys,a,t,b,_) == S.bit(True{}) : S.Value}
    rest
  +inside = Nat.is_lt(j,S.rows(ys))
  +limits = bound(L.array(),xs,a,b)
  (test,N.right(inside,limits,after),j,end,N.left(inside,limits,after))

def valid(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,both:
          {guard(ys,t) == S.bit(True{}) : S.Value} &
          {required(xs,ys,a,t,b,D.endpoint(ys,t)) == S.bit(True{}) : S.Value}) ->
  Valid(xs,ys,a,t,b):
  (test,rest) = both
  +test : {guard(ys,t) == S.bit(True{}) : S.Value} = test
  endpoint(xs,ys,a,t,b,test,rest,Ch.finite(ys,1n,False{},D.gate(),t,test))

def conditions(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,ok: Allowed(xs,ys,a,t,b)) -> Valid(xs,ys,a,t,b):
  valid(xs,ys,a,t,b,entry(xs,ys,a,t,b,ok))

def enabled(check: Bool,+v: S.Value,yes: {v == S.bit(True{}) : S.Value}) ->
  {Bool.pick(S.Value,check,v,S.bit(True{})) == S.bit(True{}) : S.Value}:
  match check:
    case True{}: yes
    case False{}: {==}

def array_casts(+check: Bool,+xs: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,
                ok: {R.checks(a,b,1n+S.rows(xs),2n+S.rows(xs)) == S.bit(True{}) : S.Value},
                sizes: N.fits(a) & N.fits(b) & N.fits(1n+S.rows(xs)) & N.fits(2n+S.rows(xs))) ->
  P.Ready(check,True{},xs,a,b,S.Exact{}):
  (av,bv,iv,jv) = sizes
  +av : {S.bit(N.valid(a)) == S.bit(True{}) : S.Value} = av
  +bv : {S.bit(N.valid(b)) == S.bit(True{}) : S.Value} = bv
  +i : Nat = 1n+S.rows(xs)
  (enabled(check,R.checks(a,b,i,1n+i),ok),enabled(check,S.bit(N.valid(a)),av),enabled(check,S.bit(N.valid(b)),bv),
    N.cast(a,av),N.cast(b,bv),N.cast(i,iv),N.cast(1n+i,jv))

def member_casts(+check: Bool,+xs: List<&2,List<&2,Nat>>,+a: Nat,+c: Nat,
                 +ok: {P.member_ok(c,a,1n+S.rows(xs)) == S.bit(True{}) : S.Value}) ->
  P.Ready(check,False{},xs,a,c,S.Exact{}):
  +i : Nat = 1n+S.rows(xs)
  +end = S.bit(N.valid(i))
  +rest = S.choose(S.bit(N.valid(a)),end,S.bit(False{}))
  +both = N.right(N.valid(c),rest,ok)
  +cv = N.left(N.valid(c),rest,ok)
  +av = N.left(N.valid(a),end,both)
  (enabled(check,P.member_ok(c,a,i),ok),enabled(check,S.bit(N.valid(a)),av),enabled(check,S.bit(N.valid(c)),cv),
   N.cast(a,av),N.cast(c,cv),N.cast(i,N.right(N.valid(a),end,both)),Unit{})

def field_casts(inside: Bool,check: Bool,+xs: List<&2,List<&2,Nat>>,+a: Nat,+x: Nat,
                ok: {field(inside,x,a,1n+S.rows(xs)) == S.bit(True{}) : S.Value}) ->
  P.Ready(check,False{},xs,a,B.extend(31n,32n,x),S.Exact{}):
  match inside:
    case False{}:
      +c = B.extend(31n,32n,x)
      member_casts(check,xs,a,c,N.right(False{},P.member_ok(c,a,1n+S.rows(xs)),ok))
    case True{}: member_casts(check,xs,a,B.extend(31n,32n,x),ok)

def casts(+check: Bool,array: Bool,+xs: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,
          +ok: {bound(array,xs,a,b) == S.bit(True{}) : S.Value}) ->
  P.Ready(check,array,xs,a,P.actual(array,xs,b),S.Exact{}):
  match array:
    case True{}:
      array_casts(check,xs,a,b,ok,R.bounds(a,b,1n+S.rows(xs),2n+S.rows(xs),ok))
    case False{}:
      field_casts(Nat.is_lt(b,S.rows(xs)),check,xs,a,S.cell(S.row_at(xs,b),3n),ok)

def modulo(array: Bool,xs: List<&2,List<&2,Nat>>,a: Nat,c: Nat,m: Nat) ->
  P.Ready(False{},array,xs,a,c,S.Modulo{m}):
  match array:
    case True{}: ({==},{==},{==},{==},{==},{==},{==})
    case False{}: ({==},{==},{==},{==},{==},{==},Unit{})

def checked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,v: S.Value) -> S.Value:
  P.after(P.guarded(True{}),xs,ys,a,t,b,v,S.Exact{})

def calls_tree(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat) -> S.Value:
  G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,a,t,b),S.Exact{})

def execute(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat) -> S.Value:
  G.eval(C.tree(),C.inputs(xs,ys,a,t,b),S.Exact{})

def start(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,test: {guard(ys,t) == S.bit(True{}) : S.Value}) ->
  {calls_tree(xs,ys,a,t,b) == checked(xs,ys,a,t,b,D.endpoint(ys,t)) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +env = P.context(xs,ys,a,t,b)
  +v = G.execute(A.loop(n),G.Bind{6n,S.word(t),env},S.Exact{})
  %P.connect(n,xs,ys,t,t) :
    {calls_tree(xs,ys,a,t,b) == checked(xs,ys,a,t,b,_) : S.Value}
  %A.translate(n,env,S.word(t),S.Exact{}) :
    {calls_tree(xs,ys,a,t,b) == checked(xs,ys,a,t,b,_) : S.Value}
  %test : {calls_tree(xs,ys,a,t,b) == checked(xs,ys,a,t,b,S.choose(_,v,S.Fault{})) : S.Value}
  {==}

def enforced(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,test: {guard(ys,t) == S.bit(True{}) : S.Value},
             limits: {bound(L.array(),xs,a,b) == S.bit(True{}) : S.Value}) ->
  {calls_tree(xs,ys,a,t,b) == D.result(L.array(),xs,ys,a,t,b) : S.Value}:
  %Equal.sym(S.Value,calls_tree(xs,ys,a,t,b),checked(xs,ys,a,t,b,D.endpoint(ys,t)),start(xs,ys,a,t,b,test)) :
    {_ == D.result(L.array(),xs,ys,a,t,b) : S.Value}
  P.dispatch(True{},xs,ys,a,t,b,D.endpoint(ys,t),S.Exact{},casts(True{},L.array(),xs,a,b,limits),
    U.end(1n+S.rows(ys),ys,1n,False{},D.gate(),t))

def exact(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,limits: {bound(L.array(),xs,a,b) == S.bit(True{}) : S.Value}) ->
  {execute(xs,ys,a,t,b) == D.result(L.array(),xs,ys,a,t,b) : S.Value}:
  P.answer(xs,ys,a,t,b,S.Exact{},casts(False{},L.array(),xs,a,b,limits))

def calls(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,valid: Valid(xs,ys,a,t,b)) ->
  {calls_tree(xs,ys,a,t,b) == execute(xs,ys,a,t,b) : S.Value}:
  (test,limits,more) = valid
  +limits : {bound(L.array(),xs,a,b) == S.bit(True{}) : S.Value} = limits
  %Equal.sym(S.Value,execute(xs,ys,a,t,b),D.result(L.array(),xs,ys,a,t,b),exact(xs,ys,a,t,b,limits)) :
    {calls_tree(xs,ys,a,t,b) == _ : S.Value}
  enforced(xs,ys,a,t,b,test,limits)

def constructs(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,valid: Valid(xs,ys,a,t,b)) ->
  {Model.run(xs,ys,a,t,b) == D.result(L.array(),xs,ys,a,t,b) : S.Value}:
  (test,limits,more) = valid
  Equal.trans(S.Value,Model.run(xs,ys,a,t,b),execute(xs,ys,a,t,b),D.result(L.array(),xs,ys,a,t,b),
    P.translation(xs,ys,a,t,b),exact(xs,ys,a,t,b,limits))

def Good(+v: S.Value) -> Type:
  (&out:S.Atom -> {v == S.Good{out} : S.Value})

def impossible(v: S.Value,bad: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> Good(v):
  N.impossible(Good(v),T.yes(S.bit(False{}),bad))

def member(inside: Bool,+x: Nat,+xs: List<&2,List<&2,Nat>>,+a: Nat,
           ok: {field(inside,x,a,1n+S.rows(xs)) == S.bit(True{}) : S.Value}) ->
  Good(S.within(inside,S.Good{O.member(xs,a,B.extend(31n,32n,x))})):
  match inside:
    case True{}: (O.member(xs,a,B.extend(31n,32n,x)),{==})
    case False{}: impossible(S.Fault{},ok)

def specialized(+array: Bool,+xs: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,
                ok: {bound(array,xs,a,b) == S.bit(True{}) : S.Value}) ->
  Good(D.special(array,xs,a,b)):
  match array:
    case True{}: (O.marked(34n,xs,a,b),{==})
    case False{}: member(Nat.is_lt(b,S.rows(xs)),S.cell(S.row_at(xs,b),3n),xs,a,ok)

def dispatch(inside: Bool,plain: Bool,+ordinary: S.Atom,+other: S.Value,
             ok: {S.bit(inside) == S.bit(True{}) : S.Value},done: Good(other)) ->
  Good(S.within(inside,Bool.pick(S.Value,plain,S.Good{ordinary},other))):
  match inside plain:
    case False{} _: impossible(S.Fault{},ok)
    case True{} True{}: (ordinary,{==})
    case True{} False{}: done

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,valid: Valid(xs,ys,a,t,b)) -> Good(Model.run(xs,ys,a,t,b)):
  (test,limits,j,end,inside) = valid
  +j = j
  +limits : {bound(L.array(),xs,a,b) == S.bit(True{}) : S.Value} = limits
  +row = S.row_at(ys,j)
  %Equal.sym(S.Value,Model.run(xs,ys,a,t,b),execute(xs,ys,a,t,b),P.translation(xs,ys,a,t,b)) : Good(_)
  %Equal.sym(S.Value,execute(xs,ys,a,t,b),D.result(L.array(),xs,ys,a,t,b),exact(xs,ys,a,t,b,limits)) : Good(_)
  %Equal.sym(S.Value,D.endpoint(ys,t),S.word(j),end) : Good(D.finish(L.array(),xs,ys,a,b,_))
  dispatch(Nat.is_lt(j,S.rows(ys)),D.plain(L.array(),S.cell(row,0n)),O.identifier(xs,a),
    D.special(L.array(),xs,a,b),inside,specialized(L.array(),xs,a,b,limits))
