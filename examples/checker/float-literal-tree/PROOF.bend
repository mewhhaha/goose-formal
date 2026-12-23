import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Q
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./FloatTree.bend as F
import ./FloatLiteralTree.bend as T
import ./RowWalk.bend as Walk
import ./NumericRange.bend as NR
import ./Signed.bend as Z
import ./Visits.bend as V
import ./FloatLiteralResult.bend as R
import ./Safety.bend as Safety
import ./LAWS.bend as Laws

# The numeric type query runs inside a call, with its record and type in
# bindings 5 and 6.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{x}: loop(x)
    case G.If{c,y,n}: loop(n)
    case G.Let{s,x,t}: loop(t)
    case _: t

def code(k: Nat) -> G.Expr:
  Walk.part(loop(C.body2()),k)

def push(v: S.Value,e: G.Env) -> G.Env:
  G.Bind{9n,v,e}

# The loop runs in the model or in the captured tree. A call in an operand
# sits in the part of the body that takes the next recursive call.
type Form is Data:
  Modelled{}
  Plain{}
  Within{child: G.Expr}

def looped(n: Nat) -> G.Expr:
  G.walk(n,9n,code(0n),code(1n),code(2n),code(3n),code(4n))

def trace(form: Form,n: Nat,+e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  match form:
    case Plain{}: G.execute(looped(n),push(v,e),p)
    case Within{child}: G.execute(G.plug(looped(n),0n,child),push(v,e),p)
    case Modelled{}: M.scan3(n,G.lookup(e,5n),G.lookup(e,6n),G.lookup(e,7n),S.word(2n),G.lookup(e,8n),v)

def policy(form: Form,p: S.Policy) -> S.Policy:
  match form:
    case Modelled{}: S.Exact{}
    case _: p

def table(e: G.Env) -> S.Value:
  S.member(G.lookup(e,5n),5n)

def width(e: G.Env) -> S.Value:
  S.member(G.lookup(e,7n),2n)

def step(+form: Form,+k: Nat,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(form,1n+k,e,v,p) ==
   NR.turn(table(e),G.lookup(e,6n),width(e),G.lookup(e,8n),v,policy(form,p),trace(form,k,push(v,e),NR.step(v,policy(form,p)),p)) : S.Value}:
  match form:
    case Modelled{}: {==}
    case Plain{}: {==}
    case Within{+child}: {==}

def walk(+n: Nat,+form: Form,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(form,n,e,v,p) == NR.run(n,table(e),G.lookup(e,6n),width(e),G.lookup(e,8n),v,policy(form,p)) : S.Value}:
  match n:
    case 0n:
      match form:
        case Modelled{}: {==}
        case Plain{}: {==}
        case Within{+child}: {==}
    case 1n+ +k:
      +q = policy(form,p)
      ih = walk(k,form,push(v,e),NR.step(v,q),p)
      %ih : {trace(form,1n+k,e,v,p) == NR.turn(table(e),G.lookup(e,6n),width(e),G.lookup(e,8n),v,q,_) : S.Value}
      step(form,k,e,v,p)

# The parts of the query before its loop.
def lookups(+r: S.Value,+id: S.Value,+e: G.Env,+p: S.Policy) -> G.Env:
  +v = L.row(r,5n,id)
  G.Bind{8n,F.first(v,p),G.Bind{8n,S.word(2n),G.Bind{7n,v,G.Bind{6n,id,G.Bind{5n,r,e}}}}}

# With checks, every call to another planned query first tests its entry
# condition.
def under(on: Bool,p: S.Policy) -> S.Policy:
  match on:
    case False{}: p
    case True{}: S.Exact{}

def enforced(on: Bool,+e: G.Expr) -> G.Expr:
  match on:
    case False{}: e
    case True{}: K.enforce(e,Q.rules())

def strip(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.Limited{_,_,x}}: x
    case _: G.Abort{}

def rule(rules: K.Rules,+id: Nat) -> G.Expr:
  match rules:
    case K.CheckCall{+target,pre,rest}: Bool.pick(G.Expr,Nat.is_eq(target,id),pre,rule(rest,id))
    case _: G.Abort{}

def admitted(on: Bool,+id: Nat,e: G.Expr) -> G.Expr:
  match on:
    case False{}: e
    case True{}: G.If{rule(Q.rules(),id),e,G.Abort{}}

def integers(+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> G.Env:
  G.Bind{16n,d,G.Bind{15n,i,G.Bind{14n,r,e}}}

def literal(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> S.Value:
  S.seq(r,S.seq(i,S.seq(d,G.execute(admitted(on,3n,G.descend(n,0n,strip(enforced(on,C.body3())))),integers(r,i,d,e),p))))

def LiteralStep(+on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Type:
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f : G.Env = G.Bind{17n,v,integers(r,i,d,e)}
  +g : G.Env = G.Bind{18n,s,f}
  +x = L.child(v,7n)
  +y = L.child(v,8n)
  +z = S.widen32(L.column(r,s,8n))
  {literal(on,1n+k,p,r,i,d,e) == L.turned(on,p,r,i,d,literal(on,k,p,r,x,t,f),literal(on,k,p,r,y,t,f),literal(on,k,p,r,z,t,g)) : S.Value}

def literal_step(on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> LiteralStep(on,k,under(on,p),r,i,d,e):
  match on:
    case False{}: {==}
    case True{}: {==}

def literal_end(on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {literal(on,0n,under(on,p),r,i,d,e) == L.trial(on,0n,under(on,p),r,i,d) : S.Value}:
  match on:
    case False{}: {==}
    case True{}: {==}

def literal_raw(+on: Bool,n: Nat,+q: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {literal(on,n,under(on,q),r,i,d,e) == L.trial(on,n,under(on,q),r,i,d) : S.Value}:
  match n:
    case 0n: literal_end(on,q,r,i,d,e)
    case 1n+ +k:
      +p = under(on,q)
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +f : G.Env = G.Bind{17n,v,integers(r,i,d,e)}
      +g : G.Env = G.Bind{18n,s,f}
      +x = L.child(v,7n)
      +y = L.child(v,8n)
      +z = S.widen32(L.column(r,s,8n))
      +a = literal(on,1n+k,p,r,i,d,e)
      %literal_raw(on,k,q,r,x,t,f) : {a == L.turned(on,p,r,i,d,_,L.trial(on,k,p,r,y,t),L.trial(on,k,p,r,z,t)) : S.Value}
      %literal_raw(on,k,q,r,y,t,f) : {a == L.turned(on,p,r,i,d,literal(on,k,p,r,x,t,f),_,L.trial(on,k,p,r,z,t)) : S.Value}
      %literal_raw(on,k,q,r,z,t,g) : {a == L.turned(on,p,r,i,d,literal(on,k,p,r,x,t,f),literal(on,k,p,r,y,t,f),_) : S.Value}
      literal_step(on,k,q,r,i,d,e)

def literal_model(n: Nat,+r: S.Value,+i: S.Value,+d: S.Value) ->
  {M.deep2(n,r,i,d) == L.walk(n,S.Exact{},r,i,d) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +x = L.child(v,7n)
      +y = L.child(v,8n)
      +z = S.widen32(L.column(r,s,8n))
      %literal_model(k,r,x,t) : {M.deep2(1n+k,r,i,d) == L.turn(p,r,i,d,_,L.walk(k,p,r,y,t),L.walk(k,p,r,z,t)) : S.Value}
      %literal_model(k,r,y,t) : {M.deep2(1n+k,r,i,d) == L.turn(p,r,i,d,M.deep2(k,r,x,t),_,L.walk(k,p,r,z,t)) : S.Value}
      %literal_model(k,r,z,t) : {M.deep2(1n+k,r,i,d) == L.turn(p,r,i,d,M.deep2(k,r,x,t),M.deep2(k,r,y,t),_) : S.Value}
      {==}

# The type query, whose loop is still in captured form.
def typed(+on: Bool,+form: Form,+p: S.Policy,+r: S.Value,+id: S.Value,+e: G.Env) -> S.Value:
  +u = L.row(r,5n,id)
  S.seq(r,S.seq(id,L.guard(on,F.known(p,r,id),
    F.tests(p,id,u,trace(form,S.visits(S.member(r,5n)),lookups(r,id,e,p),F.first(u,p),p)))))

def plain(+on: Bool,+p: S.Policy,+r: S.Value,+id: S.Value,+e: G.Env) -> {typed(on,Plain{},p,r,id,e) == F.asked(on,p,r,id) : S.Value}:
  +u = L.row(r,5n,id)
  %walk(S.visits(S.member(r,5n)),Plain{},lookups(r,id,e,p),F.first(u,p),p) :
    {typed(on,Plain{},p,r,id,e) == S.seq(r,S.seq(id,L.guard(on,F.known(p,r,id),F.tests(p,id,u,_)))) : S.Value}
  {==}

def within(+on: Bool,+x: G.Expr,+p: S.Policy,+r: S.Value,+id: S.Value,+e: G.Env) -> {typed(on,Within{x},p,r,id,e) == F.asked(on,p,r,id) : S.Value}:
  +u = L.row(r,5n,id)
  %walk(S.visits(S.member(r,5n)),Within{x},lookups(r,id,e,p),F.first(u,p),p) :
    {typed(on,Within{x},p,r,id,e) == S.seq(r,S.seq(id,L.guard(on,F.known(p,r,id),F.tests(p,id,u,_)))) : S.Value}
  {==}

def env(+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> G.Env:
  G.Bind{2n,d,G.Bind{1n,i,G.Bind{0n,r,e}}}

# The body with its loops and the integer check expanded. The first node
# sizes the integer check, which has the same number of calls for any node.
def body(+on: Bool,+r: S.Value,+a: S.Value,+b: S.Value) -> G.Expr:
  G.expand(strip(enforced(on,C.tree())),env(r,a,b,G.EmptyEnv{}))

def limit(+i: S.Value) -> Nat:
  S.allowed(64n,i)

def rec(+on: Bool,+a: S.Value,+b: S.Value,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> S.Value:
  S.seq(r,S.seq(i,S.seq(d,G.execute(G.descend(n,0n,body(on,r,a,b)),env(r,i,d,e),p))))

def walked(+on: Bool,+m: Nat,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  T.trial(F.Check{on,False{}},m,n,p,r,i,d)

# The bindings at the end of the body, and those inside arithmetic.
def under_row(+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> G.Env:
  G.Bind{3n,L.row(r,4n,i),env(r,i,d,e)}

def under_name(+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> G.Env:
  +s = L.row(r,11n,L.child(L.row(r,4n,i),11n))
  G.Bind{11n,S.member(s,2n),G.Bind{10n,s,under_row(p,r,i,d,e)}}

def under_types(+r: S.Value,+v: S.Value,+e: G.Env) -> G.Env:
  G.Bind{13n,T.kind_of(r,L.child(v,8n)),G.Bind{12n,T.kind_of(r,L.child(v,7n)),e}}

def types(+on: Bool,+form: Form,+p: S.Policy,+r: S.Value,+v: S.Value,+e: G.Env) -> T.Types:
  T.Asked{typed(on,Plain{},p,r,L.child(v,10n),e),typed(on,form,p,r,S.widen32(T.kind_of(r,L.child(v,7n))),e),typed(on,form,p,r,S.widen32(T.kind_of(r,L.child(v,8n))),e)}

def answers(+on: Bool,+a: S.Value,+b: S.Value,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+t: S.Value,+v: S.Value,+e: G.Env,+f: G.Env) -> T.Answers:
  T.Of{rec(on,a,b,k,p,r,L.child(v,5n),t,e),rec(on,a,b,k,p,r,L.child(v,8n),t,e),rec(on,a,b,k,p,r,L.child(v,9n),t,e),rec(on,a,b,k,p,r,L.child(v,7n),t,e),
    rec(on,a,b,k,p,r,L.child(v,7n),t,f),rec(on,a,b,k,p,r,L.child(v,8n),t,f),literal(on,limit(a),p,r,i,t,f)}

# One call, with the calls that it makes still in captured form.
def Unrolled(+on: Bool,+a: S.Value,+b: S.Value,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Type:
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f = under_row(p,r,i,d,e)
  +g = under_name(p,r,i,d,e)
  +ff = under_types(r,v,f)
  +gg = under_types(r,v,g)
  +form : Form = Within{G.descend(k,0n,body(on,r,a,b))}
  {rec(on,a,b,1n+k,p,r,i,d,e) ==
   T.turned(False{},p,r,i,d,typed(on,Plain{},p,r,L.child(v,10n),f),rec(on,a,b,k,p,r,S.widen32(L.column(r,s,8n)),t,g),
     types(on,form,p,r,v,gg),answers(on,a,b,k,p,r,i,t,v,g,gg),types(on,form,p,r,v,ff),answers(on,a,b,k,p,r,i,t,v,f,ff)) : S.Value}

def unrolled(on: Bool,+a: S.Value,+b: S.Value,+k: Nat,+q: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Unrolled(on,a,b,k,under(on,q),r,i,d,e):
  match on:
    case False{}: {==}
    case True{}: {==}

# Equal answers of the calls give equal answers of the whole.
def same_types(+a: S.Value,+b: S.Value,+c: S.Value,+x: S.Value,+y: S.Value,+z: S.Value,
               ea: {a == x : S.Value},eb: {b == y : S.Value},ec: {c == z : S.Value}) -> {T.Asked{a,b,c} == T.Asked{x,y,z} : T.Types}:
  %ea : {T.Asked{a,b,c} == T.Asked{_,y,z} : T.Types}
  %eb : {T.Asked{a,b,c} == T.Asked{a,_,z} : T.Types}
  %ec : {T.Asked{a,b,c} == T.Asked{a,b,_} : T.Types}
  {==}

def same_answers(+a: S.Value,+b: S.Value,+c: S.Value,+d: S.Value,+e: S.Value,+f: S.Value,+g: S.Value,
                 +t: S.Value,+u: S.Value,+v: S.Value,+w: S.Value,+x: S.Value,+y: S.Value,+z: S.Value,
                 ea: {a == t : S.Value},eb: {b == u : S.Value},ec: {c == v : S.Value},ed: {d == w : S.Value},
                 ee: {e == x : S.Value},ef: {f == y : S.Value},eg: {g == z : S.Value}) ->
  {T.Of{a,b,c,d,e,f,g} == T.Of{t,u,v,w,x,y,z} : T.Answers}:
  +q : T.Answers = T.Of{a,b,c,d,e,f,g}
  %ea : {q == T.Of{_,u,v,w,x,y,z} : T.Answers}
  %eb : {q == T.Of{a,_,v,w,x,y,z} : T.Answers}
  %ec : {q == T.Of{a,b,_,w,x,y,z} : T.Answers}
  %ed : {q == T.Of{a,b,c,_,x,y,z} : T.Answers}
  %ee : {q == T.Of{a,b,c,d,_,y,z} : T.Answers}
  %ef : {q == T.Of{a,b,c,d,e,_,z} : T.Answers}
  %eg : {q == T.Of{a,b,c,d,e,f,_} : T.Answers}
  {==}

def same_turn(+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+t: S.Value,+x: S.Value,+u: T.Types,+a: T.Answers,+w: T.Types,+b: T.Answers,
              +own: S.Value,+value: S.Value,+ty: T.Types,+an: T.Answers,
              et: {t == own : S.Value},ex: {x == value : S.Value},eu: {u == ty : T.Types},ea: {a == an : T.Answers},ew: {w == ty : T.Types},eb: {b == an : T.Answers}) ->
  {T.turned(False{},p,r,i,d,t,x,u,a,w,b) == T.turned(False{},p,r,i,d,own,value,ty,an,ty,an) : S.Value}:
  +q = T.turned(False{},p,r,i,d,t,x,u,a,w,b)
  %et : {q == T.turned(False{},p,r,i,d,_,value,ty,an,ty,an) : S.Value}
  %ex : {q == T.turned(False{},p,r,i,d,t,_,ty,an,ty,an) : S.Value}
  %eu : {q == T.turned(False{},p,r,i,d,t,x,_,an,ty,an) : S.Value}
  %ea : {q == T.turned(False{},p,r,i,d,t,x,u,_,ty,an) : S.Value}
  %ew : {q == T.turned(False{},p,r,i,d,t,x,u,a,_,an) : S.Value}
  %eb : {q == T.turned(False{},p,r,i,d,t,x,u,a,w,_) : S.Value}
  {==}

def types_raw(+on: Bool,+x: G.Expr,+p: S.Policy,+r: S.Value,+v: S.Value,+e: G.Env) ->
  {types(on,Within{x},p,r,v,e) == T.asks(F.Check{on,False{}},p,r,v) : T.Types}:
  +o = L.child(v,10n)
  +y = S.widen32(T.kind_of(r,L.child(v,7n)))
  +z = S.widen32(T.kind_of(r,L.child(v,8n)))
  same_types(typed(on,Plain{},p,r,o,e),typed(on,Within{x},p,r,y,e),typed(on,Within{x},p,r,z,e),
    F.asked(on,p,r,o),F.asked(on,p,r,y),F.asked(on,p,r,z),plain(on,p,r,o,e),within(on,x,p,r,y,e),within(on,x,p,r,z,e))

def ended(on: Bool,+a: S.Value,+b: S.Value,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {rec(on,a,b,0n,p,r,i,d,e) == walked(on,limit(a),0n,p,r,i,d) : S.Value}:
  match on:
    case False{}: {==}
    case True{}: {==}

def raw(+on: Bool,+a: S.Value,+b: S.Value,n: Nat,+q: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {rec(on,a,b,n,under(on,q),r,i,d,e) == walked(on,limit(a),n,under(on,q),r,i,d) : S.Value}:
  match n:
    case 0n: ended(on,a,b,under(on,q),r,i,d,e)
    case 1n+ +k:
      +p = under(on,q)
      +m = limit(a)
      +c : F.Checks = F.Check{on,False{}}
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +f = under_row(p,r,i,d,e)
      +g = under_name(p,r,i,d,e)
      +ff = under_types(r,v,f)
      +gg = under_types(r,v,g)
      +x = G.descend(k,0n,body(on,r,a,b))
      +o = L.child(v,10n)
      +z = S.widen32(L.column(r,s,8n))
      +x5 = L.child(v,5n)
      +x7 = L.child(v,7n)
      +x8 = L.child(v,8n)
      +x9 = L.child(v,9n)
      +w5 = walked(on,m,k,p,r,x5,t)
      +w7 = walked(on,m,k,p,r,x7,t)
      +w8 = walked(on,m,k,p,r,x8,t)
      +w9 = walked(on,m,k,p,r,x9,t)
      +wl = L.trial(on,m,p,r,i,t)
      +an : T.Answers = T.Of{w5,w8,w9,w7,w7,w8,wl}
      Equal.trans(S.Value,rec(on,a,b,1n+k,p,r,i,d,e),
        T.turned(False{},p,r,i,d,typed(on,Plain{},p,r,o,f),rec(on,a,b,k,p,r,z,t,g),
          types(on,Within{x},p,r,v,gg),answers(on,a,b,k,p,r,i,t,v,g,gg),types(on,Within{x},p,r,v,ff),answers(on,a,b,k,p,r,i,t,v,f,ff)),
        walked(on,m,1n+k,p,r,i,d),
        unrolled(on,a,b,k,q,r,i,d,e),
        same_turn(p,r,i,d,typed(on,Plain{},p,r,o,f),rec(on,a,b,k,p,r,z,t,g),
          types(on,Within{x},p,r,v,gg),answers(on,a,b,k,p,r,i,t,v,g,gg),types(on,Within{x},p,r,v,ff),answers(on,a,b,k,p,r,i,t,v,f,ff),
          F.asked(on,p,r,o),walked(on,m,k,p,r,z,t),T.asks(c,p,r,v),an,
          plain(on,p,r,o,f),raw(on,a,b,k,q,r,z,t,g),types_raw(on,x,p,r,v,gg),
          same_answers(rec(on,a,b,k,p,r,x5,t,g),rec(on,a,b,k,p,r,x8,t,g),rec(on,a,b,k,p,r,x9,t,g),rec(on,a,b,k,p,r,x7,t,g),
            rec(on,a,b,k,p,r,x7,t,gg),rec(on,a,b,k,p,r,x8,t,gg),literal(on,m,p,r,i,t,gg),w5,w8,w9,w7,w7,w8,wl,
            raw(on,a,b,k,q,r,x5,t,g),raw(on,a,b,k,q,r,x8,t,g),raw(on,a,b,k,q,r,x9,t,g),raw(on,a,b,k,q,r,x7,t,g),
            raw(on,a,b,k,q,r,x7,t,gg),raw(on,a,b,k,q,r,x8,t,gg),literal_raw(on,m,q,r,i,t,gg)),
          types_raw(on,x,p,r,v,ff),
          same_answers(rec(on,a,b,k,p,r,x5,t,f),rec(on,a,b,k,p,r,x8,t,f),rec(on,a,b,k,p,r,x9,t,f),rec(on,a,b,k,p,r,x7,t,f),
            rec(on,a,b,k,p,r,x7,t,ff),rec(on,a,b,k,p,r,x8,t,ff),literal(on,m,p,r,i,t,ff),w5,w8,w9,w7,w7,w8,wl,
            raw(on,a,b,k,q,r,x5,t,f),raw(on,a,b,k,q,r,x8,t,f),raw(on,a,b,k,q,r,x9,t,f),raw(on,a,b,k,q,r,x7,t,f),
            raw(on,a,b,k,q,r,x7,t,ff),raw(on,a,b,k,q,r,x8,t,ff),literal_raw(on,m,q,r,i,t,ff))))

# The model makes the same calls.
def asked_model(+r: S.Value,+id: S.Value) -> {M.callee1(r,id) == F.asked(False{},S.Exact{},r,id) : S.Value}:
  +p : S.Policy = S.Exact{}
  +u = L.row(r,5n,id)
  %walk(S.visits(S.member(r,5n)),Modelled{},lookups(r,id,G.EmptyEnv{},p),F.first(u,p),p) :
    {M.callee1(r,id) == S.seq(r,S.seq(id,F.tests(p,id,u,_))) : S.Value}
  {==}

# The integer check gets the same number of calls for any node.
def limited(v: S.Value,+m: Nat,size: {66n == m : Nat}) -> {m == S.allowed(64n,v) : Nat}:
  match v:
    case S.Good{S.Word{+i}}:
      %size : {_ == S.allowed(64n,S.Good{S.Word{i}}) : Nat}
      LR.waited(i,66n)
    case S.Fault{}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Bit{_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Limit{_,_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Power{_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Flags{_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Int{_,_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Float{_,_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.View{_,_,_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Pair{_,_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Buffer{_,_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Table{_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Row{_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.PendingRow{_}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.EmptyRecord{}}: Equal.sym(Nat,66n,m,size)
    case S.Good{S.Field{_,_,_}}: Equal.sym(Nat,66n,m,size)

def whole_model(+m: Nat,size: {66n == m : Nat},+r: S.Value,+i: S.Value,+d: S.Value) -> {M.callee2(r,i,d) == L.trial(False{},m,S.Exact{},r,i,d) : S.Value}:
  %Equal.sym(Nat,m,S.allowed(64n,i),limited(i,m,size)) : {M.callee2(r,i,d) == L.trial(False{},_,S.Exact{},r,i,d) : S.Value}
  literal_model(S.allowed(64n,i),r,i,d)

def model_types(+r: S.Value,+v: S.Value) -> T.Types:
  T.Asked{M.callee1(r,L.child(v,10n)),M.callee1(r,S.widen32(T.kind_of(r,L.child(v,7n)))),M.callee1(r,S.widen32(T.kind_of(r,L.child(v,8n))))}

def model_answers(+k: Nat,+r: S.Value,+i: S.Value,+t: S.Value,+v: S.Value) -> T.Answers:
  +x = M.deep0(k,r,L.child(v,7n),t)
  +y = M.deep0(k,r,L.child(v,8n),t)
  T.Of{M.deep0(k,r,L.child(v,5n),t),y,M.deep0(k,r,L.child(v,9n),t),x,x,y,M.callee2(r,i,t)}

def model_step(+k: Nat,+r: S.Value,+i: S.Value,+d: S.Value) ->
  {M.deep0(1n+k,r,i,d) == T.turned(False{},S.Exact{},r,i,d,M.callee1(r,L.child(L.row(r,4n,i),10n)),
     M.deep0(k,r,S.widen32(L.column(r,L.row(r,11n,L.child(L.row(r,4n,i),11n)),8n)),L.next(d,S.Exact{})),
     model_types(r,L.row(r,4n,i)),model_answers(k,r,i,L.next(d,S.Exact{}),L.row(r,4n,i)),
     model_types(r,L.row(r,4n,i)),model_answers(k,r,i,L.next(d,S.Exact{}),L.row(r,4n,i))) : S.Value}:
  {==}

def model(+m: Nat,+size: {66n == m : Nat},n: Nat,+r: S.Value,+i: S.Value,+d: S.Value) ->
  {M.deep0(n,r,i,d) == walked(False{},m,n,S.Exact{},r,i,d) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +z = S.widen32(L.column(r,L.row(r,11n,L.child(v,11n)),8n))
      +o = L.child(v,10n)
      +x5 = L.child(v,5n)
      +x7 = L.child(v,7n)
      +x8 = L.child(v,8n)
      +x9 = L.child(v,9n)
      +y7 = S.widen32(T.kind_of(r,x7))
      +y8 = S.widen32(T.kind_of(r,x8))
      +w5 = walked(False{},m,k,p,r,x5,t)
      +w7 = walked(False{},m,k,p,r,x7,t)
      +w8 = walked(False{},m,k,p,r,x8,t)
      +w9 = walked(False{},m,k,p,r,x9,t)
      +wl = L.trial(False{},m,p,r,i,t)
      +an : T.Answers = T.Of{w5,w8,w9,w7,w7,w8,wl}
      +d5 = M.deep0(k,r,x5,t)
      +d7 = M.deep0(k,r,x7,t)
      +d8 = M.deep0(k,r,x8,t)
      +d9 = M.deep0(k,r,x9,t)
      +dl = M.callee2(r,i,t)
      +ty = T.asks(F.none(),p,r,v)
      +et = same_types(M.callee1(r,o),M.callee1(r,y7),M.callee1(r,y8),F.asked(False{},p,r,o),F.asked(False{},p,r,y7),F.asked(False{},p,r,y8),
        asked_model(r,o),asked_model(r,y7),asked_model(r,y8))
      +i7 = model(m,size,k,r,x7,t)
      +i8 = model(m,size,k,r,x8,t)
      +ea = same_answers(d5,d8,d9,d7,d7,d8,dl,w5,w8,w9,w7,w7,w8,wl,model(m,size,k,r,x5,t),i8,model(m,size,k,r,x9,t),i7,i7,i8,whole_model(m,size,r,i,t))
      Equal.trans(S.Value,M.deep0(1n+k,r,i,d),
        T.turned(False{},p,r,i,d,M.callee1(r,o),M.deep0(k,r,z,t),model_types(r,v),model_answers(k,r,i,t,v),model_types(r,v),model_answers(k,r,i,t,v)),
        walked(False{},m,1n+k,p,r,i,d),model_step(k,r,i,d),
        same_turn(p,r,i,d,M.callee1(r,o),M.deep0(k,r,z,t),model_types(r,v),model_answers(k,r,i,t,v),model_types(r,v),model_answers(k,r,i,t,v),
          F.asked(False{},p,r,o),walked(False{},m,k,p,r,z,t),ty,an,
          asked_model(r,o),model(m,size,k,r,z,t),et,ea,et,ea))

def Laws.answered(xs,ts,ys,node,depth,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +ok = ok
  +i = S.bits64(node)
  +d = S.bits64(depth)
  +r = R.record(xs,ts,ys)
  +n = S.allowed(64n,S.word(i))
  +answer = S.bit(T.number(Nat.sub(65n,d),xs,ts,ys,i))
  +want : Maybe<&2,Bool> = Some{T.number(Nat.sub(65n,d),xs,ts,ys,i)}
  +deep = Cmp.is_ge(Z.compare(d,0n))
  +sound = S.walked(True{},Nat.sub(65n,d),T.routes(),T.routes(),r,S.enter(S.table(xs),i))
  +size = LR.counted(i)
  %Equal.sym(S.Value,M.deep0(n,r,S.word(i),S.word(d)),walked(False{},n,n,S.Exact{},r,S.word(i),S.word(d)),model(n,size,n,r,S.word(i),S.word(d))) :
    {S.predicate(_) == want : Maybe<&2,Bool>}
  %Equal.sym(S.Value,walked(False{},n,n,S.Exact{},r,S.word(i),S.word(d)),answer,
    R.anywhere(F.none(),n,size,Nat.is_lt(d,65n),xs,ts,ys,d,i,n,size,{==},V.deep(deep,sound,ok),V.visited(deep,sound,ok))) :
    {S.predicate(_) == want : Maybe<&2,Bool>}
  {==}

# The two captures agree because both are the same walk.
def translation(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+node: Nat,+depth: Nat) ->
  {M.run(xs,ts,ys,node,depth) == S.predicate(G.eval(C.tree(),C.inputs(xs,ts,ys,node,depth),S.Exact{})) : Maybe<&2,Bool>}:
  +i = S.word64(node)
  +d = S.word64(depth)
  +r = R.record(xs,ts,ys)
  +n = S.allowed(64n,i)
  +p : S.Policy = S.Exact{}
  +e : G.Env = G.EmptyEnv{}
  %Equal.sym(S.Value,M.deep0(n,r,i,d),walked(False{},n,n,p,r,i,d),model(n,LR.counted(S.bits64(node)),n,r,i,d)) :
    {S.predicate(_) == S.predicate(rec(False{},i,d,n,p,r,i,d,e)) : Maybe<&2,Bool>}
  %Equal.sym(S.Value,rec(False{},i,d,n,p,r,i,d,e),walked(False{},n,n,p,r,i,d),raw(False{},i,d,n,p,r,i,d,e)) :
    {S.predicate(walked(False{},n,n,p,r,i,d)) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,ts,ys,node,depth,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +node = node
  +depth = depth
  (T.number(Nat.sub(65n,S.bits64(depth)),xs,ts,ys,S.bits64(node)),Laws.answered(xs,ts,ys,node,depth,ok))

# One node, one type and one symbol, whose links all select row zero.
def Safety.satisfiable():
  ([Nil{}],([Nil{}],([Nil{}],(0n,(0n,{==})))))

# Every node that a query reaches has a type in range and reaches only
# nodes that the integer check accepts, so the conditions of both hold.
def Safety.calls(xs,ts,ys,node,depth,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +ok = ok
  +i = S.bits64(node)
  +d = S.bits64(depth)
  +r = R.record(xs,ts,ys)
  +k = Nat.sub(65n,d)
  +n = S.allowed(64n,S.word(i))
  +want = S.bit(T.number(k,xs,ts,ys,i))
  +deep = Cmp.is_ge(Z.compare(d,0n))
  +sound = S.walked(True{},k,T.routes(),T.routes(),r,S.enter(S.table(xs),i))
  +at = V.deep(deep,sound,ok)
  +sel = V.visited(deep,sound,ok)
  +size = LR.counted(i)
  +a = S.word(i)
  +b = S.word(d)
  +p : S.Policy = S.Exact{}
  +e : G.Env = G.EmptyEnv{}
  %Equal.sym(S.Value,rec(True{},a,b,n,p,r,a,b,e),walked(True{},n,n,p,r,a,b),raw(True{},a,b,n,p,r,a,b,e)) :
    {_ == rec(False{},a,b,n,p,r,a,b,e) : S.Value}
  %Equal.sym(S.Value,rec(False{},a,b,n,p,r,a,b,e),walked(False{},n,n,p,r,a,b),raw(False{},a,b,n,p,r,a,b,e)) :
    {walked(True{},n,n,p,r,a,b) == _ : S.Value}
  %Equal.sym(S.Value,walked(True{},n,n,p,r,a,b),want,
    R.anywhere(F.Check{True{},False{}},n,size,Nat.is_lt(d,65n),xs,ts,ys,d,i,n,size,{==},at,sel)) : {_ == walked(False{},n,n,p,r,a,b) : S.Value}
  Equal.sym(S.Value,walked(False{},n,n,p,r,a,b),want,
    R.anywhere(F.none(),n,size,Nat.is_lt(d,65n),xs,ts,ys,d,i,n,size,{==},at,sel))
