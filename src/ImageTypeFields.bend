import Base
import ./Semantics.bend as S
import ./ImageTypeRule.bend as X
import ./ImageTypeExpr.bend as E
import ./ImageTypeCache.bend as K
import ./ImageRule.bend as I
import ./SizeClass.bend as D
import ./SizePlan.bend as P
import ./SizeDecision.bend as J

# Only an accepted size query can reach this continuation. It supplies
# the exact revised receiver. Skipped children need no success premise.
def Good(+xs: List<&2,List<&2,Nat>>,+i: Nat,goal: S.Value,search: E.Search()) -> Type:
  @+zs: List<&2,List<&2,Nat>> ->
  @ok: {goal == K.pair(xs,zs,Some{True{}}) : S.Value} ->
  {search(K.pair(xs,zs,Some{True{}}),P.input(xs,zs)) == I.value(I.result(xs,zs,i)) : S.Value}

def base(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+b: Maybe<&2,Bool>) ->
  {E.pair(I.value(b),P.input(xs,ys)) == K.pair(xs,ys,b) : S.Value}:
  match b:
    case None{}: {==}
    case Some{v}: {==}

def pack(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: S.Value,+b: Maybe<&2,Bool>,
         ok: {a == I.value(b) : S.Value}) ->
  {E.pair(a,P.input(xs,ys)) == K.pair(xs,ys,b) : S.Value}:
  %Equal.sym(S.Value,a,I.value(b),ok) : {E.pair(_,P.input(xs,ys)) == K.pair(xs,ys,b) : S.Value}
  base(xs,ys,b)

def choose(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+en: Bool,
           search: E.Search(),ok: Good(xs,i,K.pair(xs,ys,Some{b}),search)) ->
  {S.choose(S.bit(b),E.pair(E.either(S.bit(en),search(K.pair(xs,ys,Some{b}),P.input(xs,ys))),P.input(xs,ys)),
     K.pair(xs,ys,Some{False{}})) ==
   K.pair(xs,ys,I.pick(b,I.pick(en,Some{True{}},I.result(xs,ys,i)),Some{False{}})) : S.Value}:
  match b en:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}:
      pack(xs,ys,search(K.pair(xs,ys,Some{True{}}),P.input(xs,ys)),I.result(xs,ys,i),ok(ys,{==}))

def reached(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+b: Bool,
            +goal: S.Value,search: E.Search(),+eq: {goal == K.pair(xs,ys,Some{b}) : S.Value},
            ok: Good(xs,i,goal,search)) ->
  {E.fields(S.word(k),goal,search) ==
   K.pair(xs,ys,I.pick(b,I.pick(Nat.is_eq(k,9n),Some{True{}},I.result(xs,ys,i)),Some{False{}})) : S.Value}:
  %Equal.sym(S.Value,goal,K.pair(xs,ys,Some{b}),eq) :
    {E.fields(S.word(k),_,search) ==
     K.pair(xs,ys,I.pick(b,I.pick(Nat.is_eq(k,9n),Some{True{}},I.result(xs,ys,i)),Some{False{}})) : S.Value}
  choose(xs,ys,i,b,Nat.is_eq(k,9n),search,
    +zs => same => ok(zs,Equal.trans(S.Value,goal,K.pair(xs,ys,Some{b}),K.pair(xs,zs,Some{True{}}),eq,same)))

# The plain and contract-instrumented callers only differ at the
# memo write. Share every branch, including failure and short circuit.
def Save() -> Type:
  @v: S.Value -> S.Value

def Writes(+xs: List<&2,List<&2,Nat>>,+i: Nat,save: Save()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+out: Maybe<&2,Bool> ->
  {save(K.pair(xs,ys,out)) == X.value(xs,X.write(ys,i,out)) : S.Value}

def after(save: Save(),+xs: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+goal: S.Value,
          +r: D.Reply,search: E.Search(),write: Writes(xs,i,save),
          eq: {goal == S.chain(D.value(xs,r),+v => S.bind(S.second(v),+t => E.pair(E.eq(S.first(v),1n),t))) : S.Value},
          ok: Good(xs,i,goal,search)) ->
  {save(E.fields(S.word(k),goal,search)) ==
   X.value(xs,X.after(xs,i,Nat.is_eq(k,9n),r)) : S.Value}:
  match r:
    case D.Failed{}:
      %Equal.sym(S.Value,goal,S.Fault{},eq) : {save(E.fields(S.word(k),_,search)) == S.Fault{} : S.Value}
      write([],None{})
    case D.Sized{+c,+zs}:
      +b = Nat.is_eq(D.size(c),1n)
      +en = Nat.is_eq(k,9n)
      +v = I.pick(b,I.pick(en,Some{True{}},I.result(xs,zs,i)),Some{False{}})
      %Equal.sym(S.Value,E.fields(S.word(k),goal,search),K.pair(xs,zs,v),reached(xs,zs,i,k,b,goal,search,eq,ok)) :
        {save(_) == X.value(xs,X.write(zs,i,v)) : S.Value}
      write(zs,v)

def test(+k: Nat) -> S.Value:
  E.either(E.eq(S.word(k),8n),E.eq(S.word(k),9n))

def container(save: Save(),+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
              +r: D.Reply,+active: Bool,search: E.Search(),write: Writes(xs,i,save),
              take: {test(k) == S.bit(active) : S.Value},
              ok: Good(xs,i,E.gate(P.input(xs,ys),S.word(k),D.value(xs,r)),search)) ->
  {save(E.fields(S.word(k),E.gate(P.input(xs,ys),S.word(k),D.value(xs,r)),search)) ==
   X.value(xs,Bool.pick(X.Reply,active,X.after(xs,i,Nat.is_eq(k,9n),r),X.write(ys,i,Some{False{}}))) : S.Value}:
  match active:
    case True{}:
      +goal = E.gate(P.input(xs,ys),S.word(k),D.value(xs,r))
      +v = S.chain(D.value(xs,r),+v => S.bind(S.second(v),+t => E.pair(E.eq(S.first(v),1n),t)))
      after(save,xs,i,k,goal,r,search,write,
        (%Equal.sym(S.Value,test(k),S.bit(True{}),take) :
          {S.choose(_,v,K.pair(xs,ys,Some{False{}})) == v : S.Value}
          {==}),ok)
    case False{}:
      +v = S.chain(D.value(xs,r),+v => S.bind(S.second(v),+t => E.pair(E.eq(S.first(v),1n),t)))
      %Equal.sym(S.Value,test(k),S.bit(False{}),take) :
        {save(E.fields(S.word(k),S.choose(_,v,K.pair(xs,ys,Some{False{}})),search)) ==
         X.value(xs,X.write(ys,i,Some{False{}})) : S.Value}
      write(ys,Some{False{}})

def pick(save: Save(),+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
         +r: D.Reply,+array: Bool,+open: Bool,search: E.Search(),write: Writes(xs,i,save),
         ok: Good(xs,i,E.gate(P.input(xs,ys),S.word(k),D.value(xs,r)),search)) ->
  {save(S.choose(S.bit(array),K.pair(xs,ys,Some{open}),
     E.fields(S.word(k),E.gate(P.input(xs,ys),S.word(k),D.value(xs,r)),search))) ==
   X.value(xs,Bool.pick(X.Reply,array,X.write(ys,i,Some{open}),
     Bool.pick(X.Reply,Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),
       X.after(xs,i,Nat.is_eq(k,9n),r),X.write(ys,i,Some{False{}})))) : S.Value}:
  match array:
    case True{}: write(ys,Some{open})
    case False{}:
      +a = Nat.is_eq(k,8n)
      +b = Nat.is_eq(k,9n)
      container(save,xs,ys,i,k,r,Bool.or(a,b),search,write,J.either(a,b),ok)
