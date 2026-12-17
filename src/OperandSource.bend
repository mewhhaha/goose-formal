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
import ./PathUse.bend as U
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./WalkAgreement.bend as A

def extra(ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{5n,S.Table{ys},S.EmptyRecord{}}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  R.frame(extra(ys),xs)

def context(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat) -> G.Env:
  G.Bind{5n,S.word(t),G.Bind{4n,input(xs,ys),C.inputs(xs,ys,a,t,b)}}

def model(n: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,t: Nat,i: Nat) -> S.Value:
  Model.walk4(n,input(xs,ys),S.word(t),S.word(i))

def compare_tag(b: Bool, +i: Nat, +x: S.Value, +y: S.Value, eq: {x == y : S.Value}) ->
  {S.choose(S.bit(b),x,S.word(i)) == Bool.pick(S.Value,b,y,S.word(i)) : S.Value}:
  match b:
    case True{}:
      eq
    case False{}:
      {==}

def compare(sign: Cmp, inside: Bool, +tag: Nat, +j: Nat, +i: Nat, +v: S.Value,
            f: @+x:S.Value -> S.Value, ih: {f(S.word(j)) == v : S.Value}) ->
  {S.choose(S.choose(S.bit(Cmp.is_ge(sign)),
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(tag)),S.word(7n)),S.bit(False{})),
    S.bind(S.within(inside,S.word(j)),f),S.word(i)) ==
   Ch.select(Cmp.is_lt(sign),inside,Nat.is_eq(tag,7n),i,v) : S.Value}:
  match sign inside:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case GT{} False{}:
      {==}
    case EQ{} True{}:
      compare_tag(Nat.is_eq(tag,7n),i,f(S.word(j)),v,ih)
    case GT{} True{}:
      compare_tag(Nat.is_eq(tag,7n),i,f(S.word(j)),v,ih)

def connect(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+t: Nat,+i: Nat) ->
  {model(n,xs,ys,t,i) == D.follow(n,ys,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(ys,i)
      +next = S.cell(row,1n)
      compare(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),S.cell(row,0n),next,i,
        D.follow(k,ys,next),+v => Model.walk4(k,input(xs,ys),S.word(t),v),connect(k,xs,ys,t,next))

# Replace the completed call inside the subscript with its value.
# The arm expressions, including all append calls, stay unchanged.
def resume(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.Let{slot,G.Column{tab,G.Pair{call,col}},body}}:
      G.Let{slot,G.Column{tab,G.Pair{G.Name{6n},col}},body}
    case G.Block{G.If{G.Binary{op,G.Column{tab,G.Pair{call,col}},tag},yes,no}}:
      G.If{G.Binary{op,G.Column{tab,G.Pair{G.Name{6n},col}},tag},yes,no}
    case _: G.Abort{}

def after(e: G.Expr,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,v: S.Value,p: S.Policy) -> S.Value:
  G.execute(resume(e),G.Bind{6n,v,C.inputs(xs,ys,a,t,b)},p)

def starts(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,a,t,b),p) == after(C.tree(),xs,ys,a,t,b,model(1n+S.rows(ys),xs,ys,t,t),p) : S.Value}:
  %A.translate(1n+S.rows(ys),context(xs,ys,a,t,b),S.word(t),p) :
    {G.eval(C.tree(),C.inputs(xs,ys,a,t,b),p) == after(C.tree(),xs,ys,a,t,b,_,p) : S.Value}
  {==}

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat) ->
  {Model.run(xs,ys,a,t,b) == G.eval(C.tree(),C.inputs(xs,ys,a,t,b),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,a,t,b),S.Exact{}),Model.run(xs,ys,a,t,b),
    starts(xs,ys,a,t,b,S.Exact{}))

def path(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,a,t,b),p) == after(C.tree(),xs,ys,a,t,b,D.endpoint(ys,t),p) : S.Value}:
  %connect(1n+S.rows(ys),xs,ys,t,t) :
    {G.eval(C.tree(),C.inputs(xs,ys,a,t,b),p) == after(C.tree(),xs,ys,a,t,b,_,p) : S.Value}
  starts(xs,ys,a,t,b,p)

def guarded(check: Bool) -> G.Expr:
  Bool.pick(G.Expr,check,K.enforce(C.tree(),Q.rules()),C.tree())

def branch(array: Bool,+kind: S.Value,yes: S.Value,no: S.Value,+p: S.Policy) -> S.Value:
  match array:
    case True{}:
      S.seq(kind,S.choose(S.binary(S.And{},p,S.binary(S.Ne{},p,kind,S.word(5n)),
        S.binary(S.Ne{},p,kind,S.word(6n))),yes,no))
    case False{}:
      S.choose(S.binary(S.Ne{},p,kind,S.word(8n)),yes,no)

# The token for a field is loaded from nodes, while an index uses the
# fourth argument directly. Pass this value explicitly to the last call.
def arm(e: G.Expr, +plain: Bool) -> G.Expr:
  match e:
    case G.Block{x}: arm(x,plain)
    case G.Let{i,value,rest}: arm(rest,plain)
    case G.If{c,yes,G.Return{G.Call{f,G.Let{i,x,G.Let{j,y,G.Let{k,z,body}}}}}}:
      Bool.pick(G.Expr,plain,yes,G.Let{i,x,G.Let{j,y,G.Let{k,G.Name{3n},body}}})
    case _: G.Abort{}

def key(array: Bool,+xs: List<&2,List<&2,Nat>>,+b: Nat) -> S.Value:
  match array:
    case True{}: S.word(b)
    case False{}: S.widen32(S.within(Nat.is_lt(b,S.rows(xs)),S.word(S.cell(S.row_at(xs,b),3n))))

def tag(ys: List<&2,List<&2,Nat>>,v: S.Value) -> S.Value:
  S.apply(~S.column,S.table(ys),S.apply(~S.pair,v,S.word(0n)))

def call(check: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,a: Nat,
         actual: S.Value,plain: Bool,p: S.Policy) -> S.Value:
  G.execute(arm(guarded(check),plain),G.Bind{3n,actual,C.inputs(xs,ys,a,0n,0n)},p)

def choice(+check: Bool,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,v: S.Value,+p: S.Policy) -> S.Value:
  +actual = key(L.array(),xs,b)
  branch(L.array(),tag(ys,v),call(check,xs,ys,a,actual,True{},p),call(check,xs,ys,a,actual,False{},p),p)

def selected(+check: Bool,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+v: S.Value,+p: S.Policy) ->
  {after(guarded(check),xs,ys,a,t,b,v,p) == choice(check,xs,ys,a,t,b,v,p) : S.Value}:
  match check:
    case False{}: {==}
    case True{}: {==}

def token(check: Bool,x: Nat) -> S.Value:
  Bool.pick(S.Value,check,S.bit(N.valid(x)),S.bit(True{}))

def member_ok(c: Nat,a: Nat,i: Nat) -> S.Value:
  S.choose(S.bit(N.valid(c)),S.choose(S.bit(N.valid(a)),S.bit(N.valid(i)),S.bit(False{})),S.bit(False{}))

def checks(check: Bool,array: Bool,xs: List<&2,List<&2,Nat>>,+a: Nat,+c: Nat) -> S.Value:
  +i = S.rows(xs)
  Bool.pick(S.Value,check,Bool.pick(S.Value,array,
    R.checks(a,c,1n+i,2n+i),member_ok(c,a,1n+i)),S.bit(True{}))

def written(bits: Nat,array: Bool,xs: List<&2,List<&2,Nat>>,a: Nat,c: Nat) -> S.Atom:
  match array:
    case True{}: O.marked(bits,xs,a,c)
    case False{}: O.member(xs,a,c)

def marked(bits: Nat,array: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,a: Nat,c: Nat,
          +p: S.Policy,g: S.Value,h: S.Value) -> S.Value:
  match array:
    case True{}: O.run(extra(ys),bits,xs,S.cast32(p,S.word(a)),S.cast32(p,S.word(c)),p,g,h)
    case False{}: O.build(extra(ys),xs,S.cast32(p,S.word(a)),S.cast32(p,S.word(c)),p,g,h)

# Abstract only the named flag in the assignment. Instantiating bits
# with 34 must recover the captured tree by definitional equality.
def flag(e: G.Expr, +bits: Nat) -> G.Expr:
  match e:
    case G.Block{x}: G.Block{flag(x,bits)}
    case G.Let{i,x,rest}: G.Let{i,flag(x,bits),flag(rest,bits)}
    case G.If{c,x,y}: G.If{c,flag(x,bits),flag(y,bits)}
    case G.Update{i,c,x}: G.Update{i,c,flag(x,bits)}
    case G.Revise{x,y}: G.Revise{x,flag(y,bits)}
    case G.Pair{x,y}: G.Pair{x,flag(y,bits)}
    case G.NamedPower{slot,34n}: G.NamedPower{slot,bits}
    case x: x

def parameter(+bits: Nat,+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+c: Nat,+p: S.Policy) ->
  {G.execute(flag(arm(guarded(check),False{}),bits),G.Bind{3n,S.word(c),C.inputs(xs,ys,a,0n,0n)},p) ==
   S.choose(checks(check,L.array(),xs,a,c),
     marked(bits,L.array(),xs,ys,a,c,p,token(check,a),token(check,c)),S.Fault{}) : S.Value}:
  match check p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}

def fallback(+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+v: S.Value,+p: S.Policy) ->
  {call(check,xs,ys,a,v,True{},p) ==
   O.ident(input(xs,ys),S.cast32(p,S.word(a)),token(check,a)) : S.Value}:
  match check p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}

def last(array: Bool,p: S.Policy,n: Nat) -> Type:
  match array:
    case True{}: R.cast(p,n)
    case False{}: Unit

def Ready(+check: Bool,+array: Bool,+xs: List<&2,List<&2,Nat>>,+a: Nat,+c: Nat,+p: S.Policy) -> Type:
  {checks(check,array,xs,a,c) == S.bit(True{}) : S.Value} &
  {token(check,a) == S.bit(True{}) : S.Value} & {token(check,c) == S.bit(True{}) : S.Value} &
  R.cast(p,a) & R.cast(p,c) & R.cast(p,1n+S.rows(xs)) & last(array,p,2n+S.rows(xs))

def compute(+array: Bool,+bits: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+c: Nat,+p: S.Policy,
            av: R.cast(p,a),cv: R.cast(p,c),iv: R.cast(p,1n+S.rows(xs)),jv: last(array,p,2n+S.rows(xs))) ->
  {marked(bits,array,xs,ys,a,c,p,S.bit(True{}),S.bit(True{})) == S.Good{written(bits,array,xs,a,c)} : S.Value}:
  match array:
    case True{}: O.compute(extra(ys),bits,xs,a,c,p,av,cv,iv,jv)
    case False{}: O.install(extra(ys),xs,a,c,p,av,cv,iv)

def permitted(+check: Bool,+array: Bool,+bits: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +a: Nat,+c: Nat,+p: S.Policy,ok: Ready(check,array,xs,a,c,p)) ->
  {S.choose(checks(check,array,xs,a,c),
     marked(bits,array,xs,ys,a,c,p,token(check,a),token(check,c)),S.Fault{}) ==
   S.Good{written(bits,array,xs,a,c)} : S.Value}:
  (call,g,h,av,cv,iv,jv) = ok
  +goal : S.Value = S.Good{written(bits,array,xs,a,c)}
  +yes = S.bit(True{})
  %Equal.sym(S.Value,checks(check,array,xs,a,c),yes,call) :
    {S.choose(_,marked(bits,array,xs,ys,a,c,p,token(check,a),token(check,c)),S.Fault{}) == goal : S.Value}
  %Equal.sym(S.Value,token(check,a),yes,g) :
    {marked(bits,array,xs,ys,a,c,p,_,token(check,c)) == goal : S.Value}
  %Equal.sym(S.Value,token(check,c),yes,h) :
    {marked(bits,array,xs,ys,a,c,p,yes,_) == goal : S.Value}
  compute(array,bits,xs,ys,a,c,p,av,cv,iv,jv)

def installed(+bits: Nat,+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+c: Nat,+p: S.Policy,
              +e: G.Expr,same: {flag(arm(guarded(check),False{}),bits) == e : G.Expr},
              ok: Ready(check,L.array(),xs,a,c,p)) ->
  {G.execute(e,G.Bind{3n,S.word(c),C.inputs(xs,ys,a,0n,0n)},p) == S.Good{written(bits,L.array(),xs,a,c)} : S.Value}:
  +goal : S.Value = S.Good{written(bits,L.array(),xs,a,c)}
  +env : G.Env = G.Bind{3n,S.word(c),C.inputs(xs,ys,a,0n,0n)}
  %same : {G.execute(_,env,p) == goal : S.Value}
  Equal.trans(S.Value,G.execute(flag(arm(guarded(check),False{}),bits),env,p),
    S.choose(checks(check,L.array(),xs,a,c),
      marked(bits,L.array(),xs,ys,a,c,p,token(check,a),token(check,c)),S.Fault{}),goal,
    parameter(bits,check,xs,ys,a,c,p),permitted(check,L.array(),bits,xs,ys,a,c,p,ok))

def specialized(+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+c: Nat,+p: S.Policy,
                ok: Ready(check,L.array(),xs,a,c,p)) ->
  {call(check,xs,ys,a,S.word(c),False{},p) == S.Good{written(34n,L.array(),xs,a,c)} : S.Value}:
  match check:
    case True{}:
      installed(34n,True{},xs,ys,a,c,p,arm(guarded(True{}),False{}),{==},ok)
    case False{}:
      installed(34n,False{},xs,ys,a,c,p,arm(guarded(False{}),False{}),{==},ok)

def ordinary(+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+v: S.Value,+p: S.Policy,
             g: {token(check,a) == S.bit(True{}) : S.Value},av: R.cast(p,a)) ->
  {call(check,xs,ys,a,v,True{},p) == S.Good{O.identifier(xs,a)} : S.Value}:
  +goal : S.Value = S.Good{O.identifier(xs,a)}
  %Equal.sym(S.Value,call(check,xs,ys,a,v,True{},p),O.ident(input(xs,ys),S.cast32(p,S.word(a)),token(check,a)),
             fallback(check,xs,ys,a,v,p)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,token(check,a),S.bit(True{}),g) :
    {O.ident(input(xs,ys),S.cast32(p,S.word(a)),_) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(p,S.word(a)),S.word(B.low(32n,a)),av) :
    {O.ident(input(xs,ys),_,S.bit(True{})) == goal : S.Value}
  {==}

def actual(array: Bool,xs: List<&2,List<&2,Nat>>,b: Nat) -> Nat:
  match array:
    case True{}: b
    case False{}: D.token(xs,b)

def Casts(check: Bool,+xs: List<&2,List<&2,Nat>>,a: Nat,b: Nat,p: S.Policy) -> Type:
  Ready(check,L.array(),xs,a,actual(L.array(),xs,b),p)

def field(inside: Bool,+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+x: Nat,+p: S.Policy,
          ok: Ready(check,L.array(),xs,a,B.extend(31n,32n,x),p)) ->
  {call(check,xs,ys,a,S.widen32(S.within(inside,S.word(x))),False{},p) ==
   S.within(inside,S.Good{written(34n,L.array(),xs,a,B.extend(31n,32n,x))}) : S.Value}:
  match inside:
    case True{}: specialized(check,xs,ys,a,B.extend(31n,32n,x),p,ok)
    case False{}:
      match check:
        case True{}: {==}
        case False{}: {==}

def specialized_value(array: Bool,+xs: List<&2,List<&2,Nat>>,a: Nat,+b: Nat) -> S.Value:
  match array:
    case True{}: S.Good{written(34n,L.array(),xs,a,b)}
    case False{}: S.within(Nat.is_lt(b,S.rows(xs)),S.Good{written(34n,L.array(),xs,a,D.token(xs,b))})

def child(+array: Bool,+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,+p: S.Policy,
          ok: Ready(check,L.array(),xs,a,actual(array,xs,b),p)) ->
  {call(check,xs,ys,a,key(array,xs,b),False{},p) == specialized_value(array,xs,a,b) : S.Value}:
  match array:
    case True{}: specialized(check,xs,ys,a,b,p,ok)
    case False{}: field(Nat.is_lt(b,S.rows(xs)),check,xs,ys,a,S.cell(S.row_at(xs,b),3n),p,ok)

def combine(x: Bool,y: Bool,l: S.Value,r: S.Value) ->
  {S.choose(S.choose(S.bit(x),S.bit(y),S.bit(False{})),l,r) == Bool.pick(S.Value,Bool.and(x,y),l,r) : S.Value}:
  match x y:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def single(x: Bool,l: S.Value,r: S.Value) ->
  {S.choose(S.bit(x),l,r) == Bool.pick(S.Value,x,l,r) : S.Value}:
  match x:
    case True{}: {==}
    case False{}: {==}

def selected_arm(+array: Bool,inside: Bool,+kind: Nat,+yes: S.Value,+no: S.Value,+p: S.Policy) ->
  {branch(array,S.within(inside,S.word(kind)),yes,no,p) ==
   S.within(inside,Bool.pick(S.Value,D.plain(array,kind),yes,no)) : S.Value}:
  match array inside:
    case True{} False{}: {==}
    case False{} False{}: {==}
    case True{} True{}: combine(Nat.is_ne(kind,5n),Nat.is_ne(kind,6n),yes,no)
    case False{} True{}: single(Nat.is_ne(kind,8n),yes,no)

def terminal(+check: Bool,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+j: Maybe<&2,Nat>,+p: S.Policy,ok: Casts(check,xs,a,b,p)) ->
  {choice(check,xs,ys,a,t,b,U.value(j),p) == D.finish(L.array(),xs,ys,a,b,U.value(j)) : S.Value}:
  match j:
    case None{}: {==}
    case Some{+i}:
      (f,g,h,av,cv,iv,jv) = ok
      +g = g
      +av : {S.cast32(p,S.word(a)) == S.word(B.low(32n,a)) : S.Value} = av
      +v = key(L.array(),xs,b)
      +left = call(check,xs,ys,a,v,True{},p)
      +right = call(check,xs,ys,a,v,False{},p)
      +kind = S.cell(S.row_at(ys,i),0n)
      +inside = Nat.is_lt(i,S.rows(ys))
      +cond = D.plain(L.array(),kind)
      %ordinary(check,xs,ys,a,v,p,g,av) :
        {choice(check,xs,ys,a,t,b,S.word(i),p) == S.within(inside,Bool.pick(S.Value,cond,_,D.special(L.array(),xs,a,b))) : S.Value}
      %child(L.array(),check,xs,ys,a,b,p,(f,g,h,av,cv,iv,jv)) :
        {choice(check,xs,ys,a,t,b,S.word(i),p) == S.within(inside,Bool.pick(S.Value,cond,left,_)) : S.Value}
      selected_arm(L.array(),inside,kind,left,right,p)

def dispatch(+check: Bool,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+v: S.Value,+p: S.Policy,ok: Casts(check,xs,a,b,p),result: U.End(v)) ->
  {after(guarded(check),xs,ys,a,t,b,v,p) == D.finish(L.array(),xs,ys,a,b,v) : S.Value}:
  (j,eq) = result
  +j = j
  %Equal.sym(S.Value,after(guarded(check),xs,ys,a,t,b,v,p),choice(check,xs,ys,a,t,b,v,p),
    selected(check,xs,ys,a,t,b,v,p)) : {_ == D.finish(L.array(),xs,ys,a,b,v) : S.Value}
  %Equal.sym(S.Value,v,U.value(j),eq) :
    {choice(check,xs,ys,a,t,b,_,p) == D.finish(L.array(),xs,ys,a,b,_) : S.Value}
  terminal(check,xs,ys,a,t,b,j,p,ok)

def answer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: S.Policy,ok: Casts(False{},xs,a,b,p)) ->
  {G.eval(C.tree(),C.inputs(xs,ys,a,t,b),p) == D.result(L.array(),xs,ys,a,t,b) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,a,t,b),p),after(C.tree(),xs,ys,a,t,b,D.endpoint(ys,t),p),
    path(xs,ys,a,t,b,p)) : {_ == D.result(L.array(),xs,ys,a,t,b) : S.Value}
  dispatch(False{},xs,ys,a,t,b,D.endpoint(ys,t),p,ok,U.end(1n+S.rows(ys),ys,1n,False{},D.gate(),t))
