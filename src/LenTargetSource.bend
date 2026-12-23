import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Contracts.bend as E
import ./Capture.bend as C
import ./Requires.bend as R
import ./Model.bend as M
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./IndexKey.bend as K
import ./ArrayPath.bend as A
import ./ArrayPathValue.bend as V
import ./TokenWindow.bend as X
import ./Token.bend as T
import ./Window.bend as W
import ./LenTarget.bend as Spec
import ./LenTargetPath.bend as P
import ./LenTargetName.bend as N

# Replace the two array path queries by the names 64 and 65 and the
# token comparison by the name 66.
def cut(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{neg,miss,G.Let{u,x,G.Let{v,y,G.If{call,_,G.If{G.Binary{op,shape,_},_,no}}}}}}:
      G.Block{G.If{neg,miss,G.Let{u,x,G.Let{v,y,G.If{call,G.Return{G.Name{64n}},G.If{G.Binary{op,shape,G.Name{66n}},G.Return{G.Name{65n}},no}}}}}}
    case _: G.Abort{}

def scope(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value) -> G.Env:
  G.Bind{3n,w,G.Bind{2n,k,G.Bind{1n,s,G.Bind{0n,r,G.EmptyEnv{}}}}}

def caller(env: G.Env, x: S.Value, y: S.Value, t: S.Value) -> S.Value:
  G.execute(cut(C.tree()),G.Bind{66n,t,G.Bind{65n,y,G.Bind{64n,x,env}}},S.Exact{})

def cell(+r: S.Value, +w: S.Value, +k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,w,S.word(k)))

# The scope of every call, which holds the node's kind and symbol.
def inner(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value) -> G.Env:
  G.Bind{5n,cell(r,w,11n),G.Bind{4n,cell(r,w,2n),scope(r,s,k,w)}}

# The entry condition of a call, or a condition that always holds.
def rule(rules: E.Rules, +id: Nat) -> G.Expr:
  match rules:
    case E.CheckCall{target,pre,rest}: Bool.pick(G.Expr,Nat.is_eq(target,id),pre,rule(rest,id))
    case _: G.Abort{}

def path(q: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +v: S.Value, +env: G.Env, +p: S.Policy) -> S.Value:
  match q:
    case False{}: S.seq(r,S.seq(s,S.seq(k,S.seq(v,G.eval(C.body4(),P.scope(r,s,k,v,env),p)))))
    case True{}: S.seq(r,S.seq(s,S.seq(k,S.seq(v,S.choose(G.eval(rule(R.rules(),4n),P.scope(r,s,k,v,env),p),
      G.eval(P.body(True{}),P.scope(r,s,k,v,env),p),S.Fault{})))))

def len() -> S.Value:
  S.view([108n,101n,110n])

def token(q: Bool, +r: S.Value, +v: S.Value, +env: G.Env, +p: S.Policy) -> S.Value:
  match q:
    case False{}: S.seq(r,S.seq(v,G.eval(C.body1(),N.scope(r,v,len(),env),p)))
    case True{}: S.seq(r,S.seq(v,S.choose(G.eval(rule(R.rules(),1n),N.scope(r,v,len(),env),p),
      G.eval(C.body1(),N.scope(r,v,len(),env),p),S.Fault{})))

# The tree with other expressions in the place of the three calls.
def fill(t: G.Expr, h: G.Expr, o: G.Expr, n: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{neg,miss,G.Let{u,x,G.Let{v,y,G.If{call,_,G.If{G.Binary{op,shape,_},_,no}}}}}}:
      G.Block{G.If{neg,miss,G.Let{u,x,G.Let{v,y,G.If{call,G.Return{h},G.If{G.Binary{op,shape,n},G.Return{o},no}}}}}}
    case _: G.Abort{}

type Site is Data:
  First{}
  Left{}
  Name{}

def site(t: G.Expr, s: Site) -> G.Expr:
  match t:
    case G.Block{G.If{neg,miss,G.Let{u,x,G.Let{v,y,G.If{call,G.Return{h},G.If{G.Binary{op,shape,n},G.Return{o},no}}}}}}:
      match s:
        case First{}: h
        case Left{}: o
        case Name{}: n
    case _: G.Abort{}

def whole(checked: Bool) -> G.Expr:
  match checked:
    case False{}: C.tree()
    case True{}: E.enforce(C.tree(),R.rules())

# The loops of a call are sized in the scope that surrounds the call.
def sizes(+env: G.Env) -> G.Env:
  +kind : G.Expr = G.Column{G.Member{0n,4n},G.Pair{G.Name{3n},G.Integer{2n}}}
  +symbol : G.Expr = G.Column{G.Member{0n,4n},G.Pair{G.Name{3n},G.Integer{11n}}}
  G.extend_scope(5n,symbol,G.extend_scope(4n,kind,env))

def frame(checked: Bool, s: Site, +env: G.Env) -> G.Expr:
  G.expand(site(whole(checked),s),sizes(env))

def prepared(+q: Bool, +env: G.Env) ->
  {G.prepare(whole(q),env) == fill(C.tree(),frame(q,First{},env),frame(q,Left{},env),frame(q,Name{},env)) : G.Expr}:
  match q:
    case False{}: {==}
    case True{}: {==}

def run(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +h: G.Expr, +o: G.Expr, +n: G.Expr, p: S.Policy) ->
  {G.execute(fill(C.tree(),h,o,n),scope(r,s,k,w),p) ==
   caller(scope(r,s,k,w),G.execute(h,inner(r,s,k,w),p),G.execute(o,inner(r,s,k,w),p),G.execute(n,inner(r,s,k,w),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

# The query's frame around any prepared body.
def argument(left: Bool) -> G.Expr:
  G.Widen32{G.Column{G.Member{0n,4n},G.Pair{G.Name{3n},G.Integer{Bool.pick(Nat,left,7n,4n)}}}}

def within(checked: Bool, body: G.Expr) -> G.Expr:
  match checked:
    case False{}: body
    case True{}: G.If{rule(R.rules(),4n),body,G.Abort{}}

def bound(q: Bool, left: Bool, body: G.Expr) -> G.Expr:
  G.Call{4n,G.Let{18n,G.Name{0n},G.Let{19n,G.Name{1n},G.Let{20n,G.Name{2n},G.Let{21n,argument(left),within(q,body)}}}}}

def framed(+q: Bool, +left: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value) ->
  {frame(q,Bool.pick(Site,left,Left{},First{}),scope(r,s,k,w)) ==
   bound(q,left,G.prepare(P.body(q),P.scope(r,s,k,S.widen32(cell(r,w,Bool.pick(Nat,left,7n,4n))),inner(r,s,k,w)))) : G.Expr}:
  match q left:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# What a call does with its arguments, for any body.
def entered(q: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +v: S.Value, +env: G.Env, +b: G.Expr, +p: S.Policy) -> S.Value:
  match q:
    case False{}: S.seq(r,S.seq(s,S.seq(k,S.seq(v,G.execute(b,P.scope(r,s,k,v,env),p)))))
    case True{}: S.seq(r,S.seq(s,S.seq(k,S.seq(v,S.choose(G.eval(rule(R.rules(),4n),P.scope(r,s,k,v,env),p),
      G.execute(b,P.scope(r,s,k,v,env),p),S.Fault{})))))

def opening(+q: Bool, +left: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +b: G.Expr, +p: S.Policy) ->
  {G.execute(bound(q,left,b),inner(r,s,k,w),p) == entered(q,r,s,k,S.widen32(cell(r,w,Bool.pick(Nat,left,7n,4n))),inner(r,s,k,w),b,p) : S.Value}:
  match q left:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def entering(+q: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +v: S.Value, +env: G.Env, +p: S.Policy) ->
  {entered(q,r,s,k,v,env,G.prepare(P.body(q),P.scope(r,s,k,v,env)),p) == path(q,r,s,k,v,env,p) : S.Value}:
  match q:
    case False{}: {==}
    case True{}: {==}

def queried(+q: Bool, +left: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +p: S.Policy) ->
  {G.execute(frame(q,Bool.pick(Site,left,Left{},First{}),scope(r,s,k,w)),inner(r,s,k,w),p) ==
   path(q,r,s,k,S.widen32(cell(r,w,Bool.pick(Nat,left,7n,4n))),inner(r,s,k,w),p) : S.Value}:
  +v = S.widen32(cell(r,w,Bool.pick(Nat,left,7n,4n)))
  +env = inner(r,s,k,w)
  +b = G.prepare(P.body(q),P.scope(r,s,k,v,env))
  +out = path(q,r,s,k,v,env,p)
  %Equal.sym(G.Expr,frame(q,Bool.pick(Site,left,Left{},First{}),scope(r,s,k,w)),bound(q,left,b),framed(q,left,r,s,k,w)) : {G.execute(_,env,p) == out : S.Value}
  %entering(q,r,s,k,v,env,p) : {G.execute(bound(q,left,b),env,p) == _ : S.Value}
  opening(q,left,r,s,k,w,b,p)

def spelled(+q: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +p: S.Policy) ->
  {G.execute(frame(q,Name{},scope(r,s,k,w)),inner(r,s,k,w),p) == token(q,r,S.widen32(cell(r,w,3n)),inner(r,s,k,w),p) : S.Value}:
  match q:
    case False{}: {==}
    case True{}: {==}

# Either tree with its three calls named.
def named(+q: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +p: S.Policy) ->
  {G.eval(whole(q),scope(r,s,k,w),p) ==
   caller(scope(r,s,k,w),path(q,r,s,k,S.widen32(cell(r,w,4n)),inner(r,s,k,w),p),path(q,r,s,k,S.widen32(cell(r,w,7n)),inner(r,s,k,w),p),
     token(q,r,S.widen32(cell(r,w,3n)),inner(r,s,k,w),p)) : S.Value}:
  +env = scope(r,s,k,w)
  +here = inner(r,s,k,w)
  +h = frame(q,First{},env)
  +o = frame(q,Left{},env)
  +n = frame(q,Name{},env)
  +x = path(q,r,s,k,S.widen32(cell(r,w,4n)),here,p)
  +y = path(q,r,s,k,S.widen32(cell(r,w,7n)),here,p)
  +t = token(q,r,S.widen32(cell(r,w,3n)),here,p)
  %Equal.sym(G.Expr,G.prepare(whole(q),env),fill(C.tree(),h,o,n),prepared(q,env)) : {G.execute(_,env,p) == caller(env,x,y,t) : S.Value}
  %queried(q,False{},r,s,k,w,p) : {G.execute(fill(C.tree(),h,o,n),env,p) == caller(env,_,y,t) : S.Value}
  %queried(q,True{},r,s,k,w,p) : {G.execute(fill(C.tree(),h,o,n),env,p) == caller(env,G.execute(h,here,p),_,t) : S.Value}
  %spelled(q,r,s,k,w,p) : {G.execute(fill(C.tree(),h,o,n),env,p) == caller(env,G.execute(h,here,p),G.execute(o,here,p),_) : S.Value}
  run(r,s,k,w,h,o,n,p)

# A call reads its argument from the node's row.
def row(+inside: Bool, +v: Nat) -> S.Value:
  S.widen32(S.within(inside,S.word(v)))

def pathed(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +inside: Bool, +v: Nat, +env: G.Env, +p: S.Policy) ->
  {path(False{},P.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),row(inside,v),env,p) == S.within(inside,A.result(xs,ys,zs,fs,b,c,D.wide(v))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: P.source(text,tokens,xs,ys,zs,fs,a,b,c,D.wide(v),env,p)

def compared(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +inside: Bool, +v: Nat, +env: G.Env, +p: S.Policy) ->
  {token(False{},P.program(text,tokens,xs,ys,zs),row(inside,v),env,p) == S.within(inside,X.same(text,tokens,D.wide(v),[108n,101n,110n])) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: N.source(p,env,text,tokens,xs,ys,zs,D.wide(v),[108n,101n,110n])

def modeled(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +inside: Bool, +v: Nat) ->
  {M.callee0(P.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),row(inside,v)) == S.within(inside,A.result(xs,ys,zs,fs,b,c,D.wide(v))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: P.model(text,tokens,xs,ys,zs,fs,a,b,c,D.wide(v))

def matched(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +inside: Bool, +v: Nat) ->
  {M.callee1(P.program(text,tokens,xs,ys,zs),row(inside,v),len()) == S.within(inside,X.same(text,tokens,D.wide(v),[108n,101n,110n])) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: N.model(text,tokens,xs,ys,zs,D.wide(v),[108n,101n,110n])

def both(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},x,y)

def taken(+kind: Bool, +sym: Cmp, +have: Bool, +flag: Bool, +index: Bool, +first: Bool, +stored: Bool, +single: Bool, +hit: S.Value, +no: S.Value) ->
  {S.choose(both(both(both(both(both(S.bit(kind),S.bit(Cmp.is_ge(sym))),S.within(have,S.bit(flag))),S.within(have,S.bit(index))),S.bit(first)),S.within(stored,S.bit(single))),hit,no) ==
   Spec.called(kind,Cmp.is_ge(sym),have,flag,index,first,stored,single,hit,no) : S.Value}:
  match kind sym have flag index first stored single:
    case False{} _ _ _ _ _ _ _: {==}
    case True{} LT{} _ _ _ _ _ _: {==}
    case True{} EQ{} False{} _ _ _ _ _: {==}
    case True{} EQ{} True{} False{} _ _ _ _: {==}
    case True{} EQ{} True{} True{} False{} _ _ _: {==}
    case True{} EQ{} True{} True{} True{} False{} _ _: {==}
    case True{} EQ{} True{} True{} True{} True{} False{} _: {==}
    case True{} EQ{} True{} True{} True{} True{} True{} True{}: {==}
    case True{} EQ{} True{} True{} True{} True{} True{} False{}: {==}
    case True{} GT{} False{} _ _ _ _ _: {==}
    case True{} GT{} True{} False{} _ _ _ _: {==}
    case True{} GT{} True{} True{} False{} _ _ _: {==}
    case True{} GT{} True{} True{} True{} False{} _ _: {==}
    case True{} GT{} True{} True{} True{} True{} False{} _: {==}
    case True{} GT{} True{} True{} True{} True{} True{} True{}: {==}
    case True{} GT{} True{} True{} True{} True{} True{} False{}: {==}

# The tests of a call read the symbol's row only after the first two.
def tests(kind: Bool, sym: Cmp, flag: S.Value, index: S.Value, first: Bool, single: S.Value, hit: S.Value, no: S.Value) -> S.Value:
  S.choose(both(both(both(both(both(S.bit(kind),S.bit(Cmp.is_ge(sym))),flag),index),S.bit(first)),single),hit,no)

def builtin(have: Bool, flags: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(have,S.word(flags)),S.word(64n)),S.word(0n))

def length(have: Bool, index: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.within(have,S.word(index)),S.word(21n))

def last(stored: Bool, next: Nat) -> S.Value:
  S.binary(S.SignedLt32{},S.Exact{},S.within(stored,S.word(next)),S.word(0n))

def flagged(+have: Bool, +flags: Nat) -> {builtin(have,flags) == S.within(have,S.bit(Bool.not(K.clear(64n,flags,64n)))) : S.Value}:
  match have:
    case False{}: {==}
    case True{}: {==}

def indexed(+have: Bool, +index: Nat) -> {length(have,index) == S.within(have,S.bit(Nat.is_eq(index,21n))) : S.Value}:
  match have:
    case False{}: {==}
    case True{}: {==}

def ended(+stored: Bool, +next: Nat) -> {last(stored,next) == S.within(stored,S.bit(Cmp.is_lt(Z.compare32(next,0n)))) : S.Value}:
  match stored:
    case False{}: {==}
    case True{}: {==}

def called(+kind: Bool, +sym: Cmp, +have: Bool, +flags: Nat, +index: Nat, +first: Bool, +stored: Bool, +next: Nat, +hit: S.Value, +x: S.Value, +y: S.Value, same: {x == y : S.Value}) ->
  {tests(kind,sym,builtin(have,flags),length(have,index),first,last(stored,next),hit,x) ==
   Spec.called(kind,Cmp.is_ge(sym),have,Bool.not(K.clear(64n,flags,64n)),Nat.is_eq(index,21n),first,stored,Cmp.is_lt(Z.compare32(next,0n)),hit,y) : S.Value}:
  +f = Bool.not(K.clear(64n,flags,64n))
  +g = Nat.is_eq(index,21n)
  +e = Cmp.is_lt(Z.compare32(next,0n))
  +out = Spec.called(kind,Cmp.is_ge(sym),have,f,g,first,stored,e,hit,y)
  %Equal.sym(S.Value,builtin(have,flags),S.within(have,S.bit(f)),flagged(have,flags)) : {tests(kind,sym,_,length(have,index),first,last(stored,next),hit,x) == out : S.Value}
  %Equal.sym(S.Value,length(have,index),S.within(have,S.bit(g)),indexed(have,index)) : {tests(kind,sym,S.within(have,S.bit(f)),_,first,last(stored,next),hit,x) == out : S.Value}
  %Equal.sym(S.Value,last(stored,next),S.within(stored,S.bit(e)),ended(stored,next)) : {tests(kind,sym,S.within(have,S.bit(f)),S.within(have,S.bit(g)),first,_,hit,x) == out : S.Value}
  %same : {tests(kind,sym,S.within(have,S.bit(f)),S.within(have,S.bit(g)),first,S.within(stored,S.bit(e)),hit,x) == Spec.called(kind,Cmp.is_ge(sym),have,f,g,first,stored,e,hit,_) : S.Value}
  taken(kind,sym,have,f,g,first,stored,e,hit,x)

def member(+kind: Bool, +sym: Bool, +valid: Bool, +same: Bool, +hit: S.Value, +no: S.Value) ->
  {S.choose(both(both(S.bit(kind),S.bit(sym)),S.within(valid,S.bit(same))),hit,no) ==
   Bool.pick(S.Value,Bool.and(kind,sym),S.choose(S.within(valid,S.bit(same)),hit,no),no) : S.Value}:
  match kind sym valid same:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def col(+t: List<&2,List<&2,Nat>>, +i: S.Value, +k: Nat) -> S.Value:
  S.apply(~S.column,S.table(t),S.apply(~S.pair,i,S.word(k)))

# The function after its first two reads, with the calls named.
def chosen(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +k: S.Value, +u: S.Value, +first: S.Value, hit: S.Value, other: S.Value, same: S.Value, +no: S.Value) -> S.Value:
  S.choose(both(both(both(both(both(S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(20n)),S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n))),
      S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},col(zs,S.widen32(u),5n),S.word(64n)),S.word(0n))),
      S.binary(S.Eq{},S.Exact{},col(zs,S.widen32(u),9n),S.word(21n))),S.binary(S.SignedGe32{},S.Exact{},first,S.word(0n))),
      S.binary(S.SignedLt32{},S.Exact{},col(xs,S.widen32(first),6n),S.word(0n))),hit,
    S.choose(both(both(S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(21n)),S.binary(S.SignedLt32{},S.Exact{},u,S.word(0n))),same),other,no))

def opened(sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +kind: Nat, +sym: Nat, +first: Nat, +hit: S.Value, +other: S.Value, +same: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),no,S.bind(S.within(inside,S.word(kind)),+k => S.bind(S.within(inside,S.word(sym)),+u =>
    chosen(xs,zs,k,u,S.within(inside,S.word(first)),S.within(inside,hit),S.within(inside,other),S.within(inside,same),no))))

def decided(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +kind: Nat, +sym: Nat, +first: Nat, +hit: S.Value, +other: S.Value, +valid: Bool, +same: Bool, +no: S.Value) ->
  {opened(sign,inside,xs,zs,kind,sym,first,hit,other,S.within(valid,S.bit(same)),no) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(inside,Spec.called(Nat.is_eq(D.wide(kind),20n),Cmp.is_ge(Z.compare32(sym,0n)),Nat.is_lt(D.wide(sym),S.rows(zs)),
     Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)),Nat.is_eq(D.value(zs,D.wide(sym),9n),21n),Cmp.is_ge(Z.compare32(first,0n)),
     Nat.is_lt(D.wide(first),S.rows(xs)),Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)),hit,
     Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(kind),21n),Cmp.is_lt(Z.compare32(sym,0n))),S.choose(S.within(valid,S.bit(same)),other,no),no)))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: called(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n),D.value(zs,D.wide(sym),9n),
      Cmp.is_ge(Z.compare32(first,0n)),Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n),hit,
      S.choose(both(both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),S.within(valid,S.bit(same))),other,no),
      Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(kind),21n),Cmp.is_lt(Z.compare32(sym,0n))),S.choose(S.within(valid,S.bit(same)),other,no),no),
      member(Nat.is_eq(D.wide(kind),21n),Cmp.is_lt(Z.compare32(sym,0n)),valid,same,other,no))
    case GT{} True{}: called(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n),D.value(zs,D.wide(sym),9n),
      Cmp.is_ge(Z.compare32(first,0n)),Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n),hit,
      S.choose(both(both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),S.within(valid,S.bit(same))),other,no),
      Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(kind),21n),Cmp.is_lt(Z.compare32(sym,0n))),S.choose(S.within(valid,S.bit(same)),other,no),no),
      member(Nat.is_eq(D.wide(kind),21n),Cmp.is_lt(Z.compare32(sym,0n)),valid,same,other,no))

# The three calls have their specified results at a row that exists.
def finished(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {caller(scope(P.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i)),S.within(Nat.is_lt(i,S.rows(xs)),A.result(xs,ys,zs,fs,b,c,D.wide(D.value(xs,i,4n)))),
     S.within(Nat.is_lt(i,S.rows(xs)),A.result(xs,ys,zs,fs,b,c,D.wide(D.value(xs,i,7n)))),S.within(Nat.is_lt(i,S.rows(xs)),X.same(text,tokens,D.wide(D.value(xs,i,3n)),[108n,101n,110n]))) ==
   Spec.result(text,tokens,xs,ys,zs,fs,b,c,i) : S.Value}:
  +t = D.wide(D.value(xs,i,3n))
  decided(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,zs,D.value(xs,i,2n),D.value(xs,i,11n),D.value(xs,i,4n),A.result(xs,ys,zs,fs,b,c,D.wide(D.value(xs,i,4n))),
    A.result(xs,ys,zs,fs,b,c,D.wide(D.value(xs,i,7n))),T.valid(text,tokens,t),W.same(X.selected(text,tokens,t),W.whole([108n,101n,110n])),A.miss(b,c))

# Replace the three calls by equal values.
def linked(+env: G.Env, +all: S.Value, +x: S.Value, +y: S.Value, +t: S.Value, +u: S.Value, +v: S.Value, +w: S.Value, +out: S.Value,
           open: {all == caller(env,x,y,t) : S.Value}, one: {x == u : S.Value}, two: {y == v : S.Value}, three: {t == w : S.Value},
           last: {caller(env,u,v,w) == out : S.Value}) -> {all == out : S.Value}:
  %last : {all == _ : S.Value}
  %one : {all == caller(env,_,v,w) : S.Value}
  %two : {all == caller(env,x,_,w) : S.Value}
  %three : {all == caller(env,x,y,_) : S.Value}
  open

def inputs(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {scope(P.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i)) == C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i) : G.Env}:
  {==}

# Keep the record and the arguments abstract while the calls are replaced.
def resulted(+q: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +p: S.Policy, +v1: S.Value, +v2: S.Value, +v3: S.Value, +x: S.Value, +y: S.Value, +t: S.Value, +out: S.Value,
             a1: {S.widen32(cell(r,w,4n)) == v1 : S.Value}, a2: {S.widen32(cell(r,w,7n)) == v2 : S.Value}, a3: {S.widen32(cell(r,w,3n)) == v3 : S.Value},
             one: {path(q,r,s,k,v1,inner(r,s,k,w),p) == x : S.Value}, two: {path(q,r,s,k,v2,inner(r,s,k,w),p) == y : S.Value}, three: {token(q,r,v3,inner(r,s,k,w),p) == t : S.Value},
             last: {caller(scope(r,s,k,w),x,y,t) == out : S.Value}) -> {G.eval(whole(q),scope(r,s,k,w),p) == out : S.Value}:
  +env = inner(r,s,k,w)
  +all = G.eval(whole(q),scope(r,s,k,w),p)
  linked(scope(r,s,k,w),all,path(q,r,s,k,v1,env,p),path(q,r,s,k,v2,env,p),token(q,r,v3,env,p),x,y,t,out,
    (%a1 : {all == caller(scope(r,s,k,w),path(q,r,s,k,_,env,p),path(q,r,s,k,v2,env,p),token(q,r,v3,env,p)) : S.Value}
     %a2 : {all == caller(scope(r,s,k,w),path(q,r,s,k,S.widen32(cell(r,w,4n)),env,p),path(q,r,s,k,_,env,p),token(q,r,v3,env,p)) : S.Value}
     %a3 : {all == caller(scope(r,s,k,w),path(q,r,s,k,S.widen32(cell(r,w,4n)),env,p),path(q,r,s,k,S.widen32(cell(r,w,7n)),env,p),token(q,r,_,env,p)) : S.Value}
     named(q,r,s,k,w,p)),one,two,three,last)

def plain() -> {whole(False{}) == C.tree() : G.Expr}:
  {==}

def guarded() -> {whole(True{}) == E.enforce(C.tree(),R.rules()) : G.Expr}:
  {==}

def source(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),p) == Spec.result(text,tokens,xs,ys,zs,fs,b,c,i) : S.Value}:
  +r = P.program(text,tokens,xs,ys,zs)
  +s = V.facts(fs)
  +k = V.state(a,b,c)
  +w = S.word(i)
  +in = Nat.is_lt(i,S.rows(xs))
  +env = inner(r,s,k,w)
  +first = D.value(xs,i,4n)
  +left = D.value(xs,i,7n)
  +word = D.value(xs,i,3n)
  +out = Spec.result(text,tokens,xs,ys,zs,fs,b,c,i)
  %inputs(text,tokens,xs,ys,zs,fs,a,b,c,i) : {G.eval(C.tree(),_,p) == out : S.Value}
  %plain() : {G.eval(_,scope(r,s,k,w),p) == out : S.Value}
  resulted(False{},r,s,k,w,p,row(in,first),row(in,left),row(in,word),S.within(in,A.result(xs,ys,zs,fs,b,c,D.wide(first))),S.within(in,A.result(xs,ys,zs,fs,b,c,D.wide(left))),
    S.within(in,X.same(text,tokens,D.wide(word),[108n,101n,110n])),out,{==},{==},{==},
    pathed(text,tokens,xs,ys,zs,fs,a,b,c,in,first,env,p),pathed(text,tokens,xs,ys,zs,fs,a,b,c,in,left,env,p),compared(text,tokens,xs,ys,zs,in,word,env,p),finished(text,tokens,xs,ys,zs,fs,a,b,c,i))

def agreement(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.run(text,tokens,xs,ys,zs,fs,a,b,c,i) == Spec.result(text,tokens,xs,ys,zs,fs,b,c,i) : S.Value}:
  +r = P.program(text,tokens,xs,ys,zs)
  +s = V.facts(fs)
  +k = V.state(a,b,c)
  +in = Nat.is_lt(i,S.rows(xs))
  +first = D.value(xs,i,4n)
  +left = D.value(xs,i,7n)
  +word = D.value(xs,i,3n)
  linked(scope(r,s,k,S.word(i)),M.run(text,tokens,xs,ys,zs,fs,a,b,c,i),M.callee0(r,s,k,row(in,first)),M.callee0(r,s,k,row(in,left)),M.callee1(r,row(in,word),len()),
    S.within(in,A.result(xs,ys,zs,fs,b,c,D.wide(first))),S.within(in,A.result(xs,ys,zs,fs,b,c,D.wide(left))),S.within(in,X.same(text,tokens,D.wide(word),[108n,101n,110n])),
    Spec.result(text,tokens,xs,ys,zs,fs,b,c,i),{==},modeled(text,tokens,xs,ys,zs,fs,a,b,c,in,first),modeled(text,tokens,xs,ys,zs,fs,a,b,c,in,left),matched(text,tokens,xs,ys,zs,in,word),finished(text,tokens,xs,ys,zs,fs,a,b,c,i))
