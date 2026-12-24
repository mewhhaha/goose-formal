import Base
import ./BINDINGS.bend as N
import ./ArrayRef.bend as A
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as I
import ./SearchCounter.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

# The generated model of the first writer.
def chained(+v: S.Value,f: @+v:S.Value -> S.Value,+a: S.Atom,+goal: S.Value,one: {v == S.Good{a} : S.Value},two: {f(S.Good{a}) == goal : S.Value}) ->
  {S.chain(v,f) == goal : S.Value}:
  %Equal.sym(S.Value,v,S.Good{a},one) : {S.chain(_,f) == goal : S.Value}
  two

def named(+bytes: List<&2,Nat>,+y: Nat,+ys: List<&2,Nat>,+os: List<&2,Nat>,fit: {B.low(64n,y) == y : Nat}) ->
  {N.id_model(P.result(os,ys),S.view(bytes),S.word(y)) == P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value}:
  P.named(os,ys,bytes,y,fit)

def copied(+bytes: List<&2,Nat>,+ys: List<&2,Nat>,+os: List<&2,Nat>) ->
  {N.text_model(P.result(os,ys),S.view(bytes)) == P.result(os,S.concat(ys,bytes)) : S.Value}:
  P.placed(os,ys,bytes)

def begins(+w: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>) -> S.Value:
  S.bind(S.update(w,Q.entry(os,n,t),9n),+v0 => S.bind(S.member(v0,0n),+v => S.chain(N.id_model(v,S.view(Q.front()),S.word(n)),
    +a => S.chain(N.text_model(a,S.view(A.zero())),+b => S.apply(~S.pair,S.word(n),S.update(b,v0,0n))))))

def closes(+f: S.Value,+x: Nat,+p: S.Atom) -> S.Value:
  S.bind(S.second(f),+r => S.bind(S.first(f),+y => S.bind(S.member(r,0n),+v => S.chain(N.set_model(S.update(v,r,0n),y),+a => S.chain(N.text_model(a,S.view(A.opening())),
    +b => S.chain(N.id_model(b,S.view(Q.value()),S.word(x)),+c => S.chain(N.text_model(c,S.view(A.base())),+d => S.apply(~S.pair,y,S.apply(~S.pair,S.Good{p},S.update(d,r,0n))))))))))

def counted(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+fn: {B.low(64n,n) == n : Nat}) -> {begins(S.word(S.sum(64n,n,1n)),os,n,t) == S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)}} : S.Value}:
  chained(N.id_model(P.result(os,Nil{}),S.view(Q.front()),S.word(n)),+a => S.chain(N.text_model(a,S.view(A.zero())),+b => S.apply(~S.pair,S.word(n),S.update(b,S.Good{Q.body(os,Nil{},S.sum(64n,n,1n),t)},0n))),S.Buffer{os,A.text1(n)},S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)}},
      named(Q.front(),n,Nil{},os,fn),
      chained(N.text_model(P.result(os,A.text1(n)),S.view(A.zero())),+b => S.apply(~S.pair,S.word(n),S.update(b,S.Good{Q.body(os,Nil{},S.sum(64n,n,1n),t)},0n)),S.Buffer{os,A.text2(n)},S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)}},
      copied(A.zero(),A.text1(n),os),
      {==}))

def set(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+fn: {B.low(64n,n) == n : Nat}) -> {N.set_model(S.Good{Q.body(os,A.text2(n),S.sum(64n,n,1n),t)},S.word(n)) == P.result(os,A.text4(n)) : S.Value}:
  chained(N.id_model(P.result(os,A.text2(n)),S.view(Q.value()),S.word(n)),+a => N.text_model(a,S.view(Q.equals())),S.Buffer{os,A.text3(n)},P.result(os,A.text4(n)),
      named(Q.value(),n,A.text2(n),os,fn),
      copied(Q.equals(),A.text3(n),os))

def closed(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+p: S.Atom,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) -> {closes(S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)}},x,p) == S.Good{A.answer(p,os,n,t,x)} : S.Value}:
  chained(N.set_model(S.Good{Q.body(os,A.text2(n),S.sum(64n,n,1n),t)},S.word(n)),+a => S.chain(N.text_model(a,S.view(A.opening())),+b => S.chain(N.id_model(b,S.view(Q.value()),S.word(x)),+c => S.chain(N.text_model(c,S.view(A.base())),+d => S.apply(~S.pair,S.word(n),S.apply(~S.pair,S.Good{p},S.update(d,S.Good{Q.body(os,A.text2(n),S.sum(64n,n,1n),t)},0n)))))),S.Buffer{os,A.text4(n)},S.Good{A.answer(p,os,n,t,x)},
      set(os,n,t,fn),
      chained(N.text_model(P.result(os,A.text4(n)),S.view(A.opening())),+b => S.chain(N.id_model(b,S.view(Q.value()),S.word(x)),+c => S.chain(N.text_model(c,S.view(A.base())),+d => S.apply(~S.pair,S.word(n),S.apply(~S.pair,S.Good{p},S.update(d,S.Good{Q.body(os,A.text2(n),S.sum(64n,n,1n),t)},0n))))),S.Buffer{os,A.text5(n)},S.Good{A.answer(p,os,n,t,x)},
      copied(A.opening(),A.text4(n),os),
      chained(N.id_model(P.result(os,A.text5(n)),S.view(Q.value()),S.word(x)),+c => S.chain(N.text_model(c,S.view(A.base())),+d => S.apply(~S.pair,S.word(n),S.apply(~S.pair,S.Good{p},S.update(d,S.Good{Q.body(os,A.text2(n),S.sum(64n,n,1n),t)},0n)))),S.Buffer{os,A.text6(n,x)},S.Good{A.answer(p,os,n,t,x)},
      named(Q.value(),x,A.text5(n),os,fx),
      chained(N.text_model(P.result(os,A.text6(n,x)),S.view(A.base())),+d => S.apply(~S.pair,S.word(n),S.apply(~S.pair,S.Good{p},S.update(d,S.Good{Q.body(os,A.text2(n),S.sum(64n,n,1n),t)},0n))),S.Buffer{os,A.text7(n,x)},S.Good{A.answer(p,os,n,t,x)},
      copied(A.base(),A.text6(n,x),os),
      {==}))))

def writes(+w: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+p: S.Atom) -> S.Value:
  S.bind(begins(w,os,n,t),+f => closes(f,x,p))

def total(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+p: S.Atom,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) -> {writes(S.word(S.sum(64n,n,1n)),os,n,t,x,p) == S.Good{A.answer(p,os,n,t,x)} : S.Value}:
  %Equal.sym(S.Value,begins(S.word(S.sum(64n,n,1n)),os,n,t),S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)}},counted(os,n,t,fn)) : {S.bind(_,+f => closes(f,x,p)) == S.Good{A.answer(p,os,n,t,x)} : S.Value}
  closed(os,n,t,x,p,fn,fx)

def settled(b: Bool,+k: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+p: S.Atom,+a: S.Atom,same: {writes(S.word(k),os,n,t,x,p) == S.Good{a} : S.Value}) ->
  {writes(S.checked(b,k),os,n,t,x,p) == A.fits(b,a) : S.Value}:
  match b:
    case True{}: same
    case False{}: {==}

def first(+f: S.Value,+x: S.Value,+p: S.Value) -> S.Value:
  S.bind(N.start_model(f),+f => S.bind(S.second(f),+r => S.bind(S.first(f),+y => S.bind(S.member(r,0n),+v => S.chain(N.set_model(S.update(v,r,0n),y),+a => S.chain(N.text_model(a,S.view(A.opening())),
    +b => S.chain(N.id_model(b,S.view(Q.value()),x),+c => S.chain(N.text_model(c,S.view(A.base())),+d => S.apply(~S.pair,y,S.apply(~S.pair,p,S.update(d,r,0n)))))))))))

def opened(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+p: S.Atom) -> {first(Q.entry(os,n,t),S.word(x),S.Good{p}) == writes(S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),os,n,t,x,p) : S.Value}:
  {==}

def exact(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+p: S.Atom,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {first(Q.entry(os,n,t),S.word(x),S.Good{p}) == A.fits(S.safe(S.Plus{},63n,n,1n),A.answer(p,os,n,t,x)) : S.Value}:
  %Equal.sym(S.Value,first(Q.entry(os,n,t),S.word(x),S.Good{p}),writes(S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),os,n,t,x,p),opened(os,n,t,x,p)) :
    {_ == A.fits(S.safe(S.Plus{},63n,n,1n),A.answer(p,os,n,t,x)) : S.Value}
  settled(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n),os,n,t,x,p,A.answer(p,os,n,t,x),total(os,n,t,x,p,fn,fx))

# The generated model of the whole function, with its query as a value.
def after(+v: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Value:
  S.bind(v,+v => S.bind(S.second(v),+p => S.choose(S.first(v),first(Q.entry(os,n,t),S.word(x),p),A.beside(p,N.answer(Q.entry(os,n,t),S.word(x))))))

def fitted(b: Bool,+p: S.Atom,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {A.fits(b,A.answer(p,os,n,t,x)) == A.beside(S.Good{p},A.fits(b,A.stored(os,n,t,x))) : S.Value}:
  match b:
    case True{}:
      %A.whole(n,x) : {S.Good{A.answer(p,os,n,t,x)} == S.Good{S.Pair{S.Word{n},S.Pair{p,Q.body(os,_,S.sum(64n,n,1n),t)}}} : S.Value}
      {==}
    case False{}: {==}

def chosen(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {after(X.value(xs,r),os,n,t,x) == A.selected(r,xs,A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x))) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},+zs}:
      Equal.trans(S.Value,first(Q.entry(os,n,t),S.word(x),S.Good{D.record(xs,zs)}),A.fits(S.safe(S.Plus{},63n,n,1n),A.answer(D.record(xs,zs),os,n,t,x)),A.beside(S.Good{D.record(xs,zs)},A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x))),
        exact(os,n,t,x,D.record(xs,zs),fn,fx),fitted(S.safe(S.Plus{},63n,n,1n),D.record(xs,zs),os,n,t,x))
    case X.Flagged{False{},+zs}: {==}

def model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {after(N.model(xs,ys,id),os,n,t,x) == A.selected(X.run(S.Exact{},xs,ys,S.bits64(id)),xs,A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x))) : S.Value}:
  %Equal.sym(S.Value,N.model(xs,ys,id),X.value(xs,X.run(S.Exact{},xs,ys,S.bits64(id))),I.model(xs,ys,id)) :
    {after(_,os,n,t,x) == A.selected(X.run(S.Exact{},xs,ys,S.bits64(id)),xs,A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x))) : S.Value}
  chosen(X.run(S.Exact{},xs,ys,S.bits64(id)),xs,os,n,t,x,fn,fx)
