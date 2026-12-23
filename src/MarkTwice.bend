import Base
import ./Capture.bend as C
import ./Contracts.bend as Q
import ./Goose.bend as G
import ./MarkTail.bend as K
import ./MarkTailSource.bend as P
import ./MemoRows.bend as M
import ./Model.bend as Model
import ./Requires.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# Another function asks the recursive query twice. The second question
# reads the rows that the first one returned, with a new budget of the
# same size.
def again(r: K.Reply, +xs: List<&2,List<&2,Nat>>, +j: Nat) -> K.Reply:
  match r:
    case K.Failed{}: K.Failed{}
    case K.Found{True{},ys}: K.Found{True{},ys}
    case K.Found{False{},+ys}: K.result(xs,ys,j)

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) -> K.Reply:
  again(K.result(xs,ys,i),xs,j)

def model(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) ->
  {Model.query1(n,P.record(xs,ys),S.word(j)) == K.value(xs,K.search(n,xs,ys,j)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +next = K.cell(xs,K.cell(ys,j,0n),1n)
      P.turn(False{},S.Exact{},xs,ys,j,+v => Model.query1(k,P.record(xs,ys),v),K.search(k,xs,ys,next),
        model(k,xs,ys,next),P.kept(k,xs,ys,next))

def onward(+v: S.Value, +j: Nat) -> S.Value:
  S.chain(v,+w => S.bind(S.second(w),+q => S.choose(S.first(w),S.apply(~S.pair,S.bit(True{}),q),Model.callee0(q,S.word(j)))))

def answered(r: K.Reply, +xs: List<&2,List<&2,Nat>>, +j: Nat) -> {onward(K.value(xs,r),j) == K.value(xs,again(r,xs,j)) : S.Value}:
  match r:
    case K.Failed{}: {==}
    case K.Found{True{},+ys}: {==}
    case K.Found{False{},+ys}: model(1n+S.rows(ys),xs,ys,j)

def effect(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {Model.run(xs,ys,i,j) == K.value(xs,result(xs,ys,i,j)) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +first = Model.query1(n,P.record(xs,ys),S.word(i))
  Equal.trans(S.Value,Model.run(xs,ys,i,j),onward(first,j),K.value(xs,result(xs,ys,i,j)),{==},
    %Equal.sym(S.Value,first,K.value(xs,K.result(xs,ys,i)),model(n,xs,ys,i)) : {onward(_,j) == K.value(xs,result(xs,ys,i,j)) : S.Value}
    answered(K.result(xs,ys,i),xs,j))

# Both calls with their bodies left open. A checked call keeps the test
# in front of its body.
def over(t: G.Expr, a: G.Expr) -> G.Expr:
  match t:
    case G.If{test,_,stop}: G.If{test,G.Block{a},stop}
    case _: G.Block{a}

def put(t: G.Expr, a: G.Expr, b: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.Return{G.Let{s,G.Share{G.Call{f,G.Let{h,i,G.Let{j,k,x}}}},G.Let{c,d,G.If{e,g,G.Call{l,G.Let{m,n,G.Let{o,p,y}}}}}}}}:
      G.Block{G.Return{G.Let{s,G.Share{G.Call{f,G.Let{h,i,G.Let{j,k,over(x,a)}}}},G.Let{c,d,G.If{e,g,G.Call{l,G.Let{m,n,G.Let{o,p,over(y,b)}}}}}}}}
    case _: G.Abort{}

def part(checked: Bool, depth: Nat, links: Nat) -> G.Expr:
  G.descend(depth,links,P.tree(checked))

def rows(k: Nat, v: S.Value) -> Nat:
  S.visits(S.member(S.second(v),k))

# The first answer also fixes the budget of the second call.
def sizes(+checked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) -> S.Value:
  first = P.run(1n+S.rows(ys),1n+S.rows(xs),checked,P.scope(xs,ys,S.word(i),C.inputs(xs,ys,i,j)),S.Modulo{0n})
  P.gate(checked,S.Modulo{0n},xs,ys,S.word(i),first)

def prepared(+checked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {G.prepare(P.whole(checked),C.inputs(xs,ys,i,j)) ==
   put(P.whole(checked),part(checked,1n+S.rows(ys),1n+S.rows(xs)),
     part(checked,rows(1n,sizes(checked,xs,ys,i,j)),rows(0n,sizes(checked,xs,ys,i,j)))) : G.Expr}:
  match checked:
    case True{}: {==}
    case False{}: {==}

def allowed(p: S.Policy, +q: S.Value, v: S.Value) -> S.Value:
  +p = p
  S.binary(S.And{},p,S.binary(S.And{},p,S.earlier(S.member(q,1n),0n,False{}),S.earlier(S.member(q,0n),1n,False{})),
    S.binary(S.And{},p,S.binary(S.Le{},p,S.length(S.member(q,1n)),S.length(S.member(q,0n))),S.binary(S.Lt{},p,v,S.length(S.member(q,1n)))))

def gate(checked: Bool, p: S.Policy, q: S.Value, v: S.Value, +x: S.Value) -> S.Value:
  Bool.pick(S.Value,checked,S.choose(allowed(p,q,v),x,S.Fault{}),x)

def below(+w: S.Value, +q: S.Value, +j: Nat, env: G.Env) -> G.Env:
  G.Bind{4n,S.word(j),G.Bind{3n,q,G.Bind{0n,q,G.Bind{16n,w,env}}}}

def follow(+checked: Bool, +p: S.Policy, +b: G.Expr, +j: Nat, +env: G.Env, v: S.Value) -> S.Value:
  S.chain(v,+w => S.bind(S.second(w),+q => S.choose(S.first(w),S.apply(~S.pair,S.bit(True{}),q),
    S.seq(q,S.seq(S.word(j),gate(checked,p,q,S.word(j),G.execute(b,below(w,q,j,env),p)))))))

def opened(+checked: Bool, +p: S.Policy, +a: G.Expr, +b: G.Expr, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {G.execute(put(P.whole(checked),a,b),C.inputs(xs,ys,i,j),p) ==
   follow(checked,p,b,j,C.inputs(xs,ys,i,j),
     P.gate(checked,p,xs,ys,S.word(i),G.execute(a,P.scope(xs,ys,S.word(i),C.inputs(xs,ys,i,j)),p))) : S.Value}:
  match checked:
    case True{}: {==}
    case False{}: {==}

def asked(+checked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> K.Reply:
  P.limited(checked,P.fits(xs,ys,i),P.asked(1n+S.rows(ys),P.gated(P.tree(checked)),xs,ys,i))

def both(+checked: Bool, r: K.Reply, +xs: List<&2,List<&2,Nat>>, +j: Nat) -> K.Reply:
  match r:
    case K.Failed{}: K.Failed{}
    case K.Found{True{},ys}: K.Found{True{},ys}
    case K.Found{False{},+ys}: asked(checked,xs,ys,j)

# One checked or unchecked call of the recursion.
def call(+checked: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +env: G.Env) ->
  {P.gate(checked,p,xs,ys,S.word(i),G.execute(part(checked,1n+S.rows(ys),1n+S.rows(xs)),P.scope(xs,ys,S.word(i),env),p)) ==
   K.value(xs,asked(checked,xs,ys,i)) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  P.gates(checked,p,xs,ys,i,G.execute(part(checked,n,links),P.scope(xs,ys,S.word(i),env),p),P.asked(n,P.gated(P.tree(checked)),xs,ys,i),
    P.calls(n,links,checked,xs,ys,i,env,p))

def second(+checked: Bool, +p: S.Policy, r: K.Reply, +xs: List<&2,List<&2,Nat>>, +j: Nat, +env: G.Env) ->
  {follow(checked,p,part(checked,rows(1n,K.value(xs,r)),rows(0n,K.value(xs,r))),j,env,K.value(xs,r)) == K.value(xs,both(checked,r,xs,j)) : S.Value}:
  match r:
    case K.Failed{}: {==}
    case K.Found{True{},+ys}: {==}
    case K.Found{False{},+ys}:
      call(checked,p,xs,ys,j,G.Bind{0n,P.record(xs,ys),G.Bind{16n,K.value(xs,K.Found{False{},ys}),env}})

def source(+checked: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {G.eval(P.whole(checked),C.inputs(xs,ys,i,j),p) == K.value(xs,both(checked,asked(checked,xs,ys,i),xs,j)) : S.Value}:
  +env = C.inputs(xs,ys,i,j)
  +r = asked(checked,xs,ys,i)
  +size = sizes(checked,xs,ys,i,j)
  +a = part(checked,1n+S.rows(ys),1n+S.rows(xs))
  +b = part(checked,rows(1n,K.value(xs,r)),rows(0n,K.value(xs,r)))
  +out = K.value(xs,both(checked,r,xs,j))
  %Equal.sym(G.Expr,G.prepare(P.whole(checked),env),put(P.whole(checked),a,part(checked,rows(1n,size),rows(0n,size))),prepared(checked,xs,ys,i,j)) :
    {G.execute(_,env,p) == out : S.Value}
  %Equal.sym(S.Value,size,K.value(xs,r),call(checked,S.Modulo{0n},xs,ys,i,env)) :
    {G.execute(put(P.whole(checked),a,part(checked,rows(1n,_),rows(0n,_))),env,p) == out : S.Value}
  Equal.trans(S.Value,G.execute(put(P.whole(checked),a,b),env,p),
    follow(checked,p,b,j,env,P.gate(checked,p,xs,ys,S.word(i),G.execute(a,P.scope(xs,ys,S.word(i),env),p))),out,
    opened(checked,p,a,b,xs,ys,i,j),
    %Equal.sym(S.Value,P.gate(checked,p,xs,ys,S.word(i),G.execute(a,P.scope(xs,ys,S.word(i),env),p)),K.value(xs,r),call(checked,p,xs,ys,i,env)) :
      {follow(checked,p,b,j,env,_) == out : S.Value}
    second(checked,p,r,xs,j,env))

def plain(+xs: List<&2,List<&2,Nat>>, r: K.Reply, +j: Nat) -> {both(False{},r,xs,j) == again(r,xs,j) : K.Reply}:
  match r:
    case K.Failed{}: {==}
    case K.Found{True{},+ys}: {==}
    case K.Found{False{},+ys}: P.free(1n+S.rows(ys),xs,ys,j)

def unchecked(+p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i,j),p) == K.value(xs,result(xs,ys,i,j)) : S.Value}:
  +r = asked(False{},xs,ys,i)
  %P.free(1n+S.rows(ys),xs,ys,i) : {G.eval(C.tree(),C.inputs(xs,ys,i,j),p) == K.value(xs,again(_,xs,j)) : S.Value}
  %plain(xs,r,j) : {G.eval(C.tree(),C.inputs(xs,ys,i,j),p) == K.value(xs,_) : S.Value}
  source(False{},p,xs,ys,i,j)

# The links of the returned rows are the links of the given rows.
def Linked(r: K.Reply, +b: Bool) -> Type:
  match r:
    case K.Failed{}: Unit
    case K.Found{_,ys}: {S.descending(ys,0n,0n,False{}) == b : Bool}

def head(row: List<&2,Nat>, +v: Nat) -> {S.cell(S.set_cell(row,1n,v),0n) == S.cell(row,0n) : Nat}:
  match row:
    case Nil{}: {==}
    case h <> t: {==}

def edited(ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +n: Nat) ->
  {S.descending(S.replaced(ys,i,1n,v),n,0n,False{}) == S.descending(ys,n,0n,False{}) : Bool}:
  match ys i:
    case Nil{} _: {==}
    case +h <> +t 0n:
      %head(h,v) : {Bool.and(S.prior(S.link(False{},S.cell(S.set_cell(h,1n,v),0n)),n),S.descending(t,1n+n,0n,False{})) ==
        Bool.and(S.prior(S.link(False{},_),n),S.descending(t,1n+n,0n,False{})) : Bool}
      {==}
    case +h <> +t 1n+ +m:
      %edited(t,m,v,1n+n) : {S.descending(h <> S.replaced(t,m,1n,v),n,0n,False{}) == Bool.and(S.prior(S.link(False{},S.cell(h,0n)),n),_) : Bool}
      {==}

def cached(r: K.Reply, +j: Nat, +b: Bool, same: Linked(r,b)) -> Linked(K.publish(r,j),b):
  match r:
    case K.Failed{}: Unit{}
    case K.Found{+v,+ys}:
      Equal.trans(Bool,S.descending(S.replaced(ys,j,1n,K.code(v)),0n,0n,False{}),S.descending(ys,0n,0n,False{}),b,edited(ys,j,K.code(v),0n),same)

def rounded(+b: Bool, +fresh: Bool, +hit: K.Reply, +first: Bool, +none: K.Reply, +a: Bool, +second: Bool, +empty: K.Reply,
            +tail: K.Reply, +j: Nat, +v: Bool, x: Linked(hit,v), y: Linked(none,v), z: Linked(empty,v), w: Linked(tail,v)) ->
  Linked(K.round(b,fresh,hit,first,none,a,second,empty,tail,j),v):
  match b fresh first a second:
    case False{} _ _ _ _: Unit{}
    case True{} False{} _ _ _: x
    case True{} True{} True{} _ _: y
    case True{} True{} False{} False{} _: Unit{}
    case True{} True{} False{} True{} True{}: cached(empty,j,v,z)
    case True{} True{} False{} True{} False{}: cached(tail,j,v,w)

def linked(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> Linked(K.search(n,xs,ys,j),S.descending(ys,0n,0n,False{})):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +old = K.cell(ys,j,1n)
      +node = K.cell(ys,j,0n)
      +next = K.cell(xs,node,1n)
      +v = S.descending(ys,0n,0n,False{})
      rounded(Nat.is_lt(j,S.rows(ys)),Nat.is_eq(old,0n),K.Found{Nat.is_eq(old,2n),ys},Cmp.is_lt(Z.compare(node,0n)),
        K.cached(True{},ys,j),Nat.is_lt(node,S.rows(xs)),Cmp.is_lt(Z.compare(next,0n)),K.Found{True{},ys},
        K.search(k,xs,ys,next),j,v,{==},cached(K.Found{True{},ys},j,v,{==}),{==},linked(k,xs,ys,next))

# Under the entry condition every inner test passes.
def replaced(+b: Bool, +fresh: Bool, +hit: K.Reply, first: Bool, +none: K.Reply, +a: Bool, second: Bool, +empty: K.Reply, +x: K.Reply, +y: K.Reply, +i: Nat,
             same: {first == False{} : Bool} -> {second == False{} : Bool} -> {x == y : K.Reply}) ->
  {K.round(b,fresh,hit,first,none,a,second,empty,x,i) == K.round(b,fresh,hit,first,none,a,second,empty,y,i) : K.Reply}:
  match first second:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}:
      %same({==},{==}) : {K.round(b,fresh,hit,False{},none,a,False{},empty,x,i) == K.round(b,fresh,hit,False{},none,a,False{},empty,_,i) : K.Reply}
      {==}

def fitting(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
            keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool}, links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
            le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool}, inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {P.fits(xs,ys,i) == True{} : Bool}:
  %Equal.sym(Bool,S.descending(ys,0n,0n,False{}),True{},keys) : {Bool.and(Bool.and(_,S.descending(xs,0n,1n,False{})),
    Bool.and(Nat.is_le(S.rows(ys),S.rows(xs)),Nat.is_lt(i,S.rows(ys)))) == True{} : Bool}
  %Equal.sym(Bool,S.descending(xs,0n,1n,False{}),True{},links) : {Bool.and(Bool.and(True{},_),
    Bool.and(Nat.is_le(S.rows(ys),S.rows(xs)),Nat.is_lt(i,S.rows(ys)))) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_le(S.rows(ys),S.rows(xs)),True{},le) : {Bool.and(True{},Bool.and(_,Nat.is_lt(i,S.rows(ys)))) == True{} : Bool}
  inside

def passed(+g: Bool, +ok: Bool, +x: K.Reply, +y: K.Reply, a: {ok == True{} : Bool}, b: {x == y : K.Reply}) -> {P.limited(g,ok,x) == y : K.Reply}:
  match g:
    case True{}: %Equal.sym(Bool,ok,True{},a) : {P.limited(True{},_,x) == y : K.Reply} b
    case False{}: b

def inner(+k: Nat, +h: Bool, +g: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool}, links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
          le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool}, same: {P.asked(k,g,xs,ys,i) == K.search(k,xs,ys,i) : K.Reply}) ->
  {P.limited(h,P.fits(xs,ys,i),P.asked(k,g,xs,ys,i)) == K.search(k,xs,ys,i) : K.Reply}:
  passed(h,P.fits(xs,ys,i),P.asked(k,g,xs,ys,i),K.search(k,xs,ys,i),fitting(xs,ys,i,keys,links,le,inside),same)

def agree(n: Nat, +g: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          +keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool}, +links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
          +le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool}) -> {P.asked(n,g,xs,ys,i) == K.search(n,xs,ys,i) : K.Reply}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +node = K.cell(ys,i,0n)
      +next = K.cell(xs,node,1n)
      replaced(Nat.is_lt(i,S.rows(ys)),Nat.is_eq(K.cell(ys,i,1n),0n),K.Found{Nat.is_eq(K.cell(ys,i,1n),2n),ys},Cmp.is_lt(Z.compare(node,0n)),
        K.cached(True{},ys,i),Nat.is_lt(node,S.rows(xs)),Cmp.is_lt(Z.compare(next,0n)),K.Found{True{},ys},
        P.limited(g,P.fits(xs,ys,next),P.asked(k,g,xs,ys,next)),K.search(k,xs,ys,next),i,
        +first => +second => inner(k,g,g,xs,ys,next,K.before(next,i,S.rows(ys),K.tail(xs,ys,i,inside,keys,links,le,first,second),inside),keys,links,le,
          agree(k,g,xs,ys,next,K.before(next,i,S.rows(ys),K.tail(xs,ys,i,inside,keys,links,le,first,second),inside),keys,links,le)))

# Everything a second call needs still holds for the returned rows.
def later(+checked: Bool, r: K.Reply, +xs: List<&2,List<&2,Nat>>, +j: Nat, +size: Nat, +links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
          +le: {Nat.is_le(size,S.rows(xs)) == True{} : Bool}, +inside: {Nat.is_lt(j,size) == True{} : Bool},
          rows: P.Sized(r,size), keys: Linked(r,True{})) -> {both(checked,r,xs,j) == again(r,xs,j) : K.Reply}:
  match r:
    case K.Failed{}: {==}
    case K.Found{True{},+ys}: {==}
    case K.Found{False{},+ys}:
      +rows : {S.rows(ys) == size : Nat} = rows
      +keys : {S.descending(ys,0n,0n,False{}) == True{} : Bool} = keys
      +le : {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool} = %Equal.sym(Nat,S.rows(ys),size,rows) : {Nat.is_le(_,S.rows(xs)) == True{} : Bool} le
      +inside : {Nat.is_lt(j,S.rows(ys)) == True{} : Bool} = %Equal.sym(Nat,S.rows(ys),size,rows) : {Nat.is_lt(j,_) == True{} : Bool} inside
      inner(1n+S.rows(ys),checked,P.gated(P.tree(checked)),xs,ys,j,inside,keys,links,le,
        agree(1n+S.rows(ys),P.gated(P.tree(checked)),xs,ys,j,inside,keys,links,le))

def moved(r: K.Reply, +a: Bool, +b: Bool, same: {a == b : Bool}, ok: Linked(r,a)) -> Linked(r,b):
  %same : Linked(r,_)
  ok

def checked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) -> S.Value:
  G.eval(P.whole(True{}),C.inputs(xs,ys,i,j),S.Exact{})

def guarded(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
            +keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool}, +links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
            +le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool}, +first: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            +second: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool}) ->
  {checked(xs,ys,i,j) == G.eval(C.tree(),C.inputs(xs,ys,i,j),S.Exact{}) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +r = K.result(xs,ys,i)
  +whole = checked(xs,ys,i,j)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i,j),S.Exact{}),K.value(xs,again(r,xs,j)),unchecked(S.Exact{},xs,ys,i,j)) : {whole == _ : S.Value}
  %later(True{},r,xs,j,S.rows(ys),links,le,second,P.kept(n,xs,ys,i),moved(r,S.descending(ys,0n,0n,False{}),True{},keys,linked(n,xs,ys,i))) :
    {whole == K.value(xs,_) : S.Value}
  %inner(n,True{},P.gated(P.tree(True{})),xs,ys,i,first,keys,links,le,agree(n,P.gated(P.tree(True{})),xs,ys,i,first,keys,links,le)) :
    {whole == K.value(xs,both(True{},_,xs,j)) : S.Value}
  source(True{},S.Exact{},xs,ys,i,j)

def finite(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool},
           +links: {S.descending(xs,0n,1n,False{}) == True{} : Bool}, +le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool},
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) -> K.Ok(K.result(xs,ys,i)):
  K.finite(1n+S.rows(ys),xs,ys,i,K.proved(Nat.is_lt(i,1n+S.rows(ys)),K.later(i,S.rows(ys),K.truth(Nat.is_lt(i,S.rows(ys)),inside))),inside,keys,links,le)

def safe(r: K.Reply, +xs: List<&2,List<&2,Nat>>, +j: Nat, +size: Nat, +links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
         +le: {Nat.is_le(size,S.rows(xs)) == True{} : Bool}, +inside: {Nat.is_lt(j,size) == True{} : Bool},
         rows: P.Sized(r,size), keys: Linked(r,True{}), ok: K.Ok(r)) -> K.Ok(again(r,xs,j)):
  match r:
    case K.Failed{}: ok
    case K.Found{True{},+ys}: Unit{}
    case K.Found{False{},+ys}:
      +rows : {S.rows(ys) == size : Nat} = rows
      +keys : {S.descending(ys,0n,0n,False{}) == True{} : Bool} = keys
      +le : {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool} = %Equal.sym(Nat,S.rows(ys),size,rows) : {Nat.is_le(_,S.rows(xs)) == True{} : Bool} le
      +inside : {Nat.is_lt(j,S.rows(ys)) == True{} : Bool} = %Equal.sym(Nat,S.rows(ys),size,rows) : {Nat.is_lt(j,_) == True{} : Bool} inside
      finite(xs,ys,j,keys,links,le,inside)

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
          +keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool}, +links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
          +le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool}, +first: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          +second: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool}) -> K.Ok(result(xs,ys,i,j)):
  +n : Nat = 1n+S.rows(ys)
  +r = K.result(xs,ys,i)
  safe(r,xs,j,S.rows(ys),links,le,second,P.kept(n,xs,ys,i),moved(r,S.descending(ys,0n,0n,False{}),True{},keys,linked(n,xs,ys,i)),
    finite(xs,ys,i,keys,links,le,first))

# The entry condition repeats the condition of each call.
def entry(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},K.entry(a,b,c,d),K.entry(a,b,c,e))

def facts(-P: Type, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, ok: {entry(a,b,c,d,e) == S.bit(True{}) : S.Value},
          f: {a == True{} : Bool} -> {b == True{} : Bool} -> {c == True{} : Bool} -> {d == True{} : Bool} -> {e == True{} : Bool} -> P) -> P:
  match a b c d e:
    case True{} True{} True{} True{} True{}: f({==},{==},{==},{==},{==})
    case False{} _ _ _ _: Empty.absurd(P,T.yes(S.bit(False{}),ok))
    case True{} False{} _ _ _: Empty.absurd(P,T.yes(S.bit(False{}),ok))
    case True{} True{} False{} _ _: Empty.absurd(P,T.yes(S.bit(False{}),ok))
    case True{} True{} True{} False{} _: Empty.absurd(P,T.yes(S.bit(False{}),ok))
    case True{} True{} True{} True{} False{}: Empty.absurd(P,T.yes(S.bit(False{}),ok))
