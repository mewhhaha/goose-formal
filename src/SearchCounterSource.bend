import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./Refine.bend as R
import ./RowChoice.bend as Ch
import ./SearchCounter.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z

# The source under the policy of the machine.
def env(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) -> G.Env:
  G.Bind{N.ref_wanted(),S.word(x),G.Bind{N.ref_record(),Q.entry(xs,n,t),up}}

def wrapping() -> G.Expr:
  G.Binary{S.WrapAdd{64n},G.Member{N.ref_counted(),9n},G.Integer{1n}}

def checked() -> G.Expr:
  G.Compute{S.Plus{},False{},G.Member{N.ref_counted(),9n},G.Integer{1n}}

def counter(+next: G.Expr,+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Block{G.Let{N.ref_old(),G.Member{N.ref_counted(),9n},G.Let{N.ref_counted(),G.Update{N.ref_counted(),9n,next},G.Let{N.ref_text(),G.Member{N.ref_counted(),0n},
    G.Let{N.ref_text(),G.Call{N.ref_name_index(),G.Let{N.ref_name_text(),G.Name{N.ref_text()},G.Let{N.ref_name_bytes(),G.Literal{Q.front()},G.Let{N.ref_name_number(),G.Name{N.ref_old()},name}}}},
    G.Let{N.ref_text(),G.Call{N.ref_copy_index(),G.Let{N.ref_copy_text(),G.Name{N.ref_text()},G.Let{N.ref_copy_bytes(),G.Literal{Q.equals()},copy}}},
    G.Return{G.Pair{G.Name{N.ref_old()},G.Update{N.ref_counted(),0n,G.Name{N.ref_text()}}}}}}}}}}

def later(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{N.ref_record(),G.Second{G.Name{N.ref_pair()}},G.Let{N.ref_number(),G.First{G.Name{N.ref_pair()}},G.Let{N.ref_whole(),G.Member{N.ref_record(),0n},
    G.Let{N.ref_whole(),G.Call{N.ref_copy_index(),G.Let{N.ref_copy_text(),G.Name{N.ref_whole()},G.Let{N.ref_copy_bytes(),G.Literal{Q.address()},copy}}},
    G.Let{N.ref_whole(),G.Call{N.ref_name_index(),G.Let{N.ref_name_text(),G.Name{N.ref_whole()},G.Let{N.ref_name_bytes(),G.Literal{Q.value()},G.Let{N.ref_name_number(),G.Name{N.ref_wanted()},name}}}},
    G.Let{N.ref_whole(),G.Call{N.ref_copy_index(),G.Let{N.ref_copy_text(),G.Name{N.ref_whole()},G.Let{N.ref_copy_bytes(),G.Literal{Q.closing()},copy}}},
    G.Return{G.Pair{G.Name{N.ref_number()},G.Update{N.ref_record(),0n,G.Name{N.ref_whole()}}}}}}}}}}

def tail(+next: G.Expr,+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{N.ref_pair(),G.Call{N.ref_count_index(),G.Let{N.ref_counted(),G.Name{N.ref_record()},counter(next,name,copy)}},later(name,copy)}

def name(+e: G.Env) -> G.Expr:
  G.expand(N.naming(),e)

def copy(+e: G.Env) -> G.Expr:
  G.expand(N.copying(),e)

def program(+scan: G.Expr,+rest: G.Expr) -> G.Expr:
  G.Block{G.Let{N.ref_found(),G.Call{N.ref_search_index(),G.Let{N.ref_owner(),G.Name{N.ref_record()},G.Let{N.ref_key(),G.Name{N.ref_wanted()},scan}}},
    G.If{G.Binary{S.SignedGe{},G.Name{N.ref_found()},G.Integer{0n}},G.Block{G.Return{G.Pair{G.Name{N.ref_found()},G.Name{N.ref_record()}}}},rest}}}

def lookup(+t: List<&2,List<&2,Nat>>) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{},G.Name{N.ref_key()},G.Integer{0n}},G.Block{G.Return{G.Boundary{True{},0n}}},
    G.Let{N.ref_at(),G.Integer{0n},G.walk(1n+S.rows(t),N.ref_at(),Q.test(),Q.stop(),Q.hit(),Q.next(),Q.last())}}}

def prepared(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.prepare(N.refer(),env(xs,n,t,x,up)) == program(lookup(t),
     tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)))) : G.Expr}:
  {==}

# The checked count only faults under the exact policy.
def wraps(+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value,+m: Nat) ->
  {G.execute(tail(checked(),name,copy),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Modulo{m}) ==
   G.execute(tail(wrapping(),name,copy),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Modulo{m}) : S.Value}:
  {==}

# One append of either called body, whatever the other locals hold.
def naming(+at: G.Env,+bytes: List<&2,Nat>,+y: Nat,+ys: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.execute(name(env(xs,n,t,x,up)),G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(xs,ys),at}}},S.Exact{}) ==
   P.name(P.result(xs,ys),bytes,y) : S.Value}:
  {==}

def copying(+at: G.Env,+bytes: List<&2,Nat>,+ys: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.execute(copy(env(xs,n,t,x,up)),G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(xs,ys),at}},S.Exact{}) ==
   P.put(P.result(xs,ys),bytes) : S.Value}:
  {==}

# The locals of the inner writer and of the rest of the outer one.
def inner(+at: G.Env,+xs: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{N.ref_text(),P.result(xs,Nil{}),G.Bind{N.ref_counted(),S.Good{Q.body(xs,Nil{},next,t)},G.Bind{N.ref_old(),S.word(n),G.Bind{N.ref_counted(),Q.entry(xs,n,t),at}}}}

def outer(+at: G.Env,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{N.ref_whole(),P.result(xs,ys),G.Bind{N.ref_number(),S.word(n),G.Bind{N.ref_record(),S.Good{Q.body(xs,ys,next,t)},
    G.Bind{N.ref_pair(),S.Good{S.Pair{S.Word{n},Q.body(xs,ys,next,t)}},at}}}}

# Neither called body is evaluated here, only its result is used.
def takes(+at: G.Env,+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+a: List<&2,Nat>,+b: List<&2,Nat>,
          one: {G.execute(name,G.Bind{N.ref_name_number(),S.word(n),G.Bind{N.ref_name_bytes(),S.view(Q.front()),G.Bind{N.ref_name_text(),P.result(xs,Nil{}),inner(at,xs,n,S.sum(64n,n,1n),t)}}},S.Exact{}) == P.result(xs,a) : S.Value},
          two: {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.equals()),G.Bind{N.ref_copy_text(),P.result(xs,a),G.Bind{N.ref_text(),P.result(xs,a),inner(at,xs,n,S.sum(64n,n,1n),t)}}},S.Exact{}) == P.result(xs,b) : S.Value}) ->
  {G.execute(counter(wrapping(),name,copy),G.Bind{N.ref_counted(),Q.entry(xs,n,t),at},S.Exact{}) == S.Good{S.Pair{S.Word{n},Q.body(xs,b,S.sum(64n,n,1n),t)}} : S.Value}:
  +next = S.sum(64n,n,1n)
  +e = inner(at,xs,n,next,t)
  +old : S.Value = S.Good{Q.body(xs,Nil{},next,t)}
  +goal : S.Value = S.Good{S.Pair{S.Word{n},Q.body(xs,b,next,t)}}
  %Equal.sym(S.Value,G.execute(name,G.Bind{N.ref_name_number(),S.word(n),G.Bind{N.ref_name_bytes(),S.view(Q.front()),G.Bind{N.ref_name_text(),P.result(xs,Nil{}),e}}},S.Exact{}),P.result(xs,a),one) :
    {S.chain(_,+v => S.chain(S.seq(v,G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.equals()),G.Bind{N.ref_copy_text(),v,G.Bind{N.ref_text(),v,e}}},S.Exact{})),
       +u => S.apply(~S.pair,S.word(n),S.update(u,old,0n)))) == goal : S.Value}
  %Equal.sym(S.Value,G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.equals()),G.Bind{N.ref_copy_text(),P.result(xs,a),G.Bind{N.ref_text(),P.result(xs,a),e}}},S.Exact{}),P.result(xs,b),two) :
    {S.chain(_,+u => S.apply(~S.pair,S.word(n),S.update(u,old,0n))) == goal : S.Value}
  {==}

def finishes(+v: S.Value,+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n0: Nat,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,
             +ys: List<&2,Nat>,+a: List<&2,Nat>,+b: List<&2,Nat>,+c: List<&2,Nat>,
             one: {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.address()),G.Bind{N.ref_copy_text(),P.result(xs,ys),outer(G.Bind{N.ref_found(),v,env(xs,n0,t,x,up)},xs,ys,n,next,t)}},S.Exact{}) == P.result(xs,a) : S.Value},
             two: {G.execute(name,G.Bind{N.ref_name_number(),S.word(x),G.Bind{N.ref_name_bytes(),S.view(Q.value()),G.Bind{N.ref_name_text(),P.result(xs,a),G.Bind{N.ref_whole(),P.result(xs,a),outer(G.Bind{N.ref_found(),v,env(xs,n0,t,x,up)},xs,ys,n,next,t)}}}},S.Exact{}) == P.result(xs,b) : S.Value},
             three: {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.closing()),G.Bind{N.ref_copy_text(),P.result(xs,b),G.Bind{N.ref_whole(),P.result(xs,b),G.Bind{N.ref_whole(),P.result(xs,a),outer(G.Bind{N.ref_found(),v,env(xs,n0,t,x,up)},xs,ys,n,next,t)}}}},S.Exact{}) == P.result(xs,c) : S.Value}) ->
  {G.execute(later(name,copy),G.Bind{N.ref_pair(),S.Good{S.Pair{S.Word{n},Q.body(xs,ys,next,t)}},G.Bind{N.ref_found(),v,env(xs,n0,t,x,up)}},S.Exact{}) ==
   S.Good{S.Pair{S.Word{n},Q.body(xs,c,next,t)}} : S.Value}:
  +e = outer(G.Bind{N.ref_found(),v,env(xs,n0,t,x,up)},xs,ys,n,next,t)
  +old : S.Value = S.Good{Q.body(xs,ys,next,t)}
  +goal : S.Value = S.Good{S.Pair{S.Word{n},Q.body(xs,c,next,t)}}
  %Equal.sym(S.Value,G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.address()),G.Bind{N.ref_copy_text(),P.result(xs,ys),e}},S.Exact{}),P.result(xs,a),one) :
    {S.chain(_,+v => S.chain(S.seq(v,G.execute(name,G.Bind{N.ref_name_number(),S.word(x),G.Bind{N.ref_name_bytes(),S.view(Q.value()),G.Bind{N.ref_name_text(),v,G.Bind{N.ref_whole(),v,e}}}},S.Exact{})),
       +w => S.chain(S.seq(w,G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.closing()),G.Bind{N.ref_copy_text(),w,G.Bind{N.ref_whole(),w,G.Bind{N.ref_whole(),v,e}}}},S.Exact{})),
         +u => S.apply(~S.pair,S.word(n),S.update(u,old,0n))))) == goal : S.Value}
  %Equal.sym(S.Value,G.execute(name,G.Bind{N.ref_name_number(),S.word(x),G.Bind{N.ref_name_bytes(),S.view(Q.value()),G.Bind{N.ref_name_text(),P.result(xs,a),G.Bind{N.ref_whole(),P.result(xs,a),e}}}},S.Exact{}),P.result(xs,b),two) :
    {S.chain(_,+w => S.chain(S.seq(w,G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.closing()),G.Bind{N.ref_copy_text(),w,G.Bind{N.ref_whole(),w,G.Bind{N.ref_whole(),P.result(xs,a),e}}}},S.Exact{})),
         +u => S.apply(~S.pair,S.word(n),S.update(u,old,0n)))) == goal : S.Value}
  %Equal.sym(S.Value,G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.closing()),G.Bind{N.ref_copy_text(),P.result(xs,b),G.Bind{N.ref_whole(),P.result(xs,b),G.Bind{N.ref_whole(),P.result(xs,a),e}}}},S.Exact{}),P.result(xs,c),three) :
    {S.chain(_,+u => S.apply(~S.pair,S.word(n),S.update(u,old,0n))) == goal : S.Value}
  {==}

# The inner writer first, then the rest with its pair.
def combined(+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value,+got: S.Atom,+goal: S.Value,
             one: {G.execute(counter(wrapping(),name,copy),G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}) == S.Good{got} : S.Value},
             two: {G.execute(later(name,copy),G.Bind{N.ref_pair(),S.Good{got},G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}) == goal : S.Value}) ->
  {G.execute(tail(wrapping(),name,copy),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) == goal : S.Value}:
  %Equal.sym(S.Value,G.execute(counter(wrapping(),name,copy),G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}),S.Good{got},one) :
    {S.bind(_,+w => G.execute(later(name,copy),G.Bind{N.ref_pair(),w,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{})) == goal : S.Value}
  two

# All five appends in a row, with every text and body still a variable.
def chained(+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value,
            +ys: List<&2,Nat>,+zs: List<&2,Nat>,+a: List<&2,Nat>,+b: List<&2,Nat>,+c: List<&2,Nat>,
            one: {G.execute(name,G.Bind{N.ref_name_number(),S.word(n),G.Bind{N.ref_name_bytes(),S.view(Q.front()),G.Bind{N.ref_name_text(),P.result(xs,Nil{}),inner(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,n,S.sum(64n,n,1n),t)}}},S.Exact{}) == P.result(xs,ys) : S.Value},
            two: {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.equals()),G.Bind{N.ref_copy_text(),P.result(xs,ys),G.Bind{N.ref_text(),P.result(xs,ys),inner(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,n,S.sum(64n,n,1n),t)}}},S.Exact{}) == P.result(xs,zs) : S.Value},
            three: {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.address()),G.Bind{N.ref_copy_text(),P.result(xs,zs),outer(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,zs,n,S.sum(64n,n,1n),t)}},S.Exact{}) == P.result(xs,a) : S.Value},
            four: {G.execute(name,G.Bind{N.ref_name_number(),S.word(x),G.Bind{N.ref_name_bytes(),S.view(Q.value()),G.Bind{N.ref_name_text(),P.result(xs,a),G.Bind{N.ref_whole(),P.result(xs,a),outer(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,zs,n,S.sum(64n,n,1n),t)}}}},S.Exact{}) == P.result(xs,b) : S.Value},
            five: {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(Q.closing()),G.Bind{N.ref_copy_text(),P.result(xs,b),G.Bind{N.ref_whole(),P.result(xs,b),G.Bind{N.ref_whole(),P.result(xs,a),outer(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,zs,n,S.sum(64n,n,1n),t)}}}},S.Exact{}) == P.result(xs,c) : S.Value}) ->
  {G.execute(tail(wrapping(),name,copy),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) == S.Good{S.Pair{S.Word{n},Q.body(xs,c,S.sum(64n,n,1n),t)}} : S.Value}:
  +next = S.sum(64n,n,1n)
  +at : G.Env = G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}
  combined(name,copy,xs,n,t,x,up,v,S.Pair{S.Word{n},Q.body(xs,zs,next,t)},S.Good{S.Pair{S.Word{n},Q.body(xs,c,next,t)}},
    takes(at,name,copy,xs,n,t,ys,zs,one,two),finishes(v,name,copy,xs,n,n,next,t,x,up,zs,a,b,c,three,four,five))

def names(+at: G.Env,+bytes: List<&2,Nat>,+y: Nat,+ys: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,
          fit: {B.low(64n,y) == y : Nat}) ->
  {G.execute(name(env(xs,n,t,x,up)),G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(xs,ys),at}}},S.Exact{}) ==
   P.result(xs,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value}:
  Equal.trans(S.Value,G.execute(name(env(xs,n,t,x,up)),G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(xs,ys),at}}},S.Exact{}),
    P.name(P.result(xs,ys),bytes,y),P.result(xs,S.concat(ys,S.concat(bytes,S.signed_digits(y)))),naming(at,bytes,y,ys,xs,n,t,x,up),P.named(xs,ys,bytes,y,fit))

def copies(+at: G.Env,+bytes: List<&2,Nat>,+ys: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.execute(copy(env(xs,n,t,x,up)),G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(xs,ys),at}},S.Exact{}) ==
   P.result(xs,S.concat(ys,bytes)) : S.Value}:
  Equal.trans(S.Value,G.execute(copy(env(xs,n,t,x,up)),G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(xs,ys),at}},S.Exact{}),
    P.put(P.result(xs,ys),bytes),P.result(xs,S.concat(ys,bytes)),copying(at,bytes,ys,xs,n,t,x,up),P.placed(xs,ys,bytes))

# The text after each of the five appends.
def text1(+n: Nat) -> List<&2,Nat>:
  S.concat(Nil{},S.concat(Q.front(),S.signed_digits(n)))

def text2(+n: Nat) -> List<&2,Nat>:
  S.concat(text1(n),Q.equals())

def text3(+n: Nat) -> List<&2,Nat>:
  S.concat(text2(n),Q.address())

def text4(+n: Nat,+x: Nat) -> List<&2,Nat>:
  S.concat(text3(n),S.concat(Q.value(),S.signed_digits(x)))

def text5(+n: Nat,+x: Nat) -> List<&2,Nat>:
  S.concat(text4(n,x),Q.closing())

def texts(+n: Nat,+x: Nat,+next: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>) ->
  {S.Good{S.Pair{S.Word{n},Q.body(xs,text5(n,x),next,t)}} == S.Good{Q.written(xs,n,next,t,x)} : S.Value}:
  %Q.whole(n,x) : {S.Good{S.Pair{S.Word{n},Q.body(xs,text5(n,x),next,t)}} == S.Good{S.Pair{S.Word{n},Q.body(xs,_,next,t)}} : S.Value}
  {==}

# Every argument is spelled out, because a local name makes the kernel
# run the program to compare two types.
def appended(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value,
             fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {G.execute(tail(wrapping(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) == S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)} : S.Value}:
  Equal.trans(S.Value,G.execute(tail(wrapping(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),
    S.Good{S.Pair{S.Word{n},Q.body(xs,text5(n,x),S.sum(64n,n,1n),t)}},S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)},
    chained(name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)),xs,n,t,x,up,v,text1(n),text2(n),text3(n),text4(n,x),text5(n,x),
      names(inner(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,n,S.sum(64n,n,1n),t),Q.front(),n,Nil{},xs,n,t,x,up,fn),
      copies(G.Bind{N.ref_text(),P.result(xs,text1(n)),inner(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,n,S.sum(64n,n,1n),t)},Q.equals(),text1(n),xs,n,t,x,up),
      copies(outer(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,text2(n),n,S.sum(64n,n,1n),t),Q.address(),text2(n),xs,n,t,x,up),
      names(G.Bind{N.ref_whole(),P.result(xs,text3(n)),outer(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,text2(n),n,S.sum(64n,n,1n),t)},Q.value(),x,text3(n),xs,n,t,x,up,fx),
      copies(G.Bind{N.ref_whole(),P.result(xs,text4(n,x)),G.Bind{N.ref_whole(),P.result(xs,text3(n)),outer(G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},xs,text2(n),n,S.sum(64n,n,1n),t)}},Q.closing(),text4(n,x),xs,n,t,x,up)),
    texts(n,x,S.sum(64n,n,1n),xs,t))

def returned(+e: G.Expr,+at: G.Env,+m: Nat,+a: S.Atom,done: {G.execute(e,at,S.Exact{}) == S.Good{a} : S.Value}) ->
  {G.execute(e,at,S.Modulo{m}) == S.Good{a} : S.Value}:
  Equal.sym(S.Value,S.Good{a},G.execute(e,at,S.Modulo{m}),
    %done : R.Refines(_,G.execute(e,at,S.Modulo{m}))
    R.execute_simulation(e,at,m))

def rest(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value,+m: Nat) -> S.Value:
  G.execute(tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Modulo{m})

def declares(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value,+m: Nat,
             fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {rest(xs,n,t,x,up,v,m) == S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)} : S.Value}:
  Equal.trans(S.Value,rest(xs,n,t,x,up,v,m),G.execute(tail(wrapping(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Modulo{m}),S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)},
    wraps(name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)),xs,n,t,x,up,v,m),
    returned(tail(wrapping(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},m,Q.written(xs,n,S.sum(64n,n,1n),t,x),appended(xs,n,t,x,up,v,fn,fx)))

# The source with its search as a value.
def follows(+v: S.Value,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+m: Nat) -> S.Value:
  S.seq(v,S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.apply(~S.pair,v,Q.entry(xs,n,t)),rest(xs,n,t,x,up,v,m)))

def chosen(hit: Bool,+y: Nat,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+later: S.Value,
           done: {later == S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)} : S.Value}) ->
  {S.seq(S.Good{Q.given(hit,y)},S.choose(S.binary(S.SignedGe{},S.Exact{},S.Good{Q.given(hit,y)},S.word(0n)),
     S.apply(~S.pair,S.Good{Q.given(hit,y)},Q.entry(xs,n,t)),later)) == S.Good{Q.outcome(Q.given(hit,y),xs,n,t,x)} : S.Value}:
  match hit:
    case True{}:
      %Equal.sym(S.Value,later,S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)},done) :
        {S.choose(S.bit(Cmp.is_ge(Z.compare(y,0n))),S.Good{S.Pair{S.Word{y},Q.body(xs,Nil{},n,t)}},_) == S.Good{Q.outcome(S.Word{y},xs,n,t,x)} : S.Value}
      Q.leaves(Z.compare(y,0n),S.Pair{S.Word{y},Q.body(xs,Nil{},n,t)},Q.written(xs,n,S.sum(64n,n,1n),t,x))
    case False{}: done

def answered(+hit: Bool,+y: Nat,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+m: Nat,fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {follows(S.Good{Q.given(hit,y)},xs,n,t,x,up,m) == S.Good{Q.outcome(Q.given(hit,y),xs,n,t,x)} : S.Value}:
  chosen(hit,y,xs,n,t,x,rest(xs,n,t,x,up,S.Good{Q.given(hit,y)},m),declares(xs,n,t,x,up,S.Good{Q.given(hit,y)},m,fn,fx))

def scan(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+m: Nat) -> S.Value:
  Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Modulo{m}))

def staged(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+m: Nat,+later: G.Expr) ->
  {G.execute(program(lookup(t),later),env(xs,n,t,x,up),S.Modulo{m}) ==
   S.bind(scan(xs,n,t,x,up,m),+w => S.choose(S.binary(S.SignedGe{},S.Exact{},w,S.word(0n)),S.apply(~S.pair,w,Q.entry(xs,n,t)),
     G.execute(later,G.Bind{N.ref_found(),w,env(xs,n,t,x,up)},S.Modulo{m}))) : S.Value}:
  {==}

# The writes only read their own names, so the names of the caller do not
# matter. The search value and both runs are variables.
def replaced(+v: S.Value,+q: S.Value,+a: S.Value,+b: S.Value,same: {a == b : S.Value}) ->
  {S.seq(v,S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.apply(~S.pair,v,q),a)) ==
   S.seq(v,S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.apply(~S.pair,v,q),b)) : S.Value}:
  %same : {S.seq(v,S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.apply(~S.pair,v,q),a)) ==
   S.seq(v,S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.apply(~S.pair,v,q),_)) : S.Value}
  {==}

def anywhere(+v: S.Value,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+at: G.Env,+m: Nat,
             +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {follows(v,xs,n,t,x,up,m) == follows(v,xs,n,t,x,at,m) : S.Value}:
  replaced(v,Q.entry(xs,n,t),rest(xs,n,t,x,up,v,m),rest(xs,n,t,x,at,v,m),
    Equal.trans(S.Value,rest(xs,n,t,x,up,v,m),S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)},rest(xs,n,t,x,at,v,m),declares(xs,n,t,x,up,v,m,fn,fx),
      Equal.sym(S.Value,rest(xs,n,t,x,at,v,m),S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)},declares(xs,n,t,x,at,v,m,fn,fx))))

def sources(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+m: Nat) ->
  {scan(xs,n,t,x,up,m) == Q.search(S.Modulo{m},t,x) : S.Value}:
  +e : G.Env = G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}}
  +size : Nat = 1n+S.rows(t)
  %Q.walked(size,S.Modulo{m},xs,n,t,x,0n,e,{==},{==}) : {scan(xs,n,t,x,up,m) == Ch.reject(Q.negative(x),Q.query(x),_) : S.Value}
  {==}

# The programs stay closed while the facts of both sides are joined.
def evaluated(+e: G.Expr,+f: G.Expr,+at: G.Env,+p: S.Policy,+v: S.Value,same: {G.prepare(e,at) == f : G.Expr},
              run: {G.execute(f,at,p) == v : S.Value}) -> {G.eval(e,at,p) == v : S.Value}:
  %Equal.sym(G.Expr,G.prepare(e,at),f,same) : {G.execute(_,at,p) == v : S.Value}
  run

def source(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+m: Nat) ->
  {G.eval(N.refer(),env(xs,n,t,x,up),S.Modulo{m}) == follows(Q.search(S.Modulo{m},t,x),xs,n,t,x,up,m) : S.Value}:
  +later = tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)))
  %sources(xs,n,t,x,up,m) : {G.eval(N.refer(),env(xs,n,t,x,up),S.Modulo{m}) == follows(_,xs,n,t,x,up,m) : S.Value}
  evaluated(N.refer(),program(lookup(t),later),env(xs,n,t,x,up),S.Modulo{m},follows(scan(xs,n,t,x,up,m),xs,n,t,x,up,m),
    prepared(xs,n,t,x,up),staged(xs,n,t,x,up,m,later))

# The count under the exact policy, with the counted field as a value.
def after(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Block{G.Let{N.ref_text(),G.Member{N.ref_counted(),0n},
    G.Let{N.ref_text(),G.Call{N.ref_name_index(),G.Let{N.ref_name_text(),G.Name{N.ref_text()},G.Let{N.ref_name_bytes(),G.Literal{Q.front()},G.Let{N.ref_name_number(),G.Name{N.ref_old()},name}}}},
    G.Let{N.ref_text(),G.Call{N.ref_copy_index(),G.Let{N.ref_copy_text(),G.Name{N.ref_text()},G.Let{N.ref_copy_bytes(),G.Literal{Q.equals()},copy}}},
    G.Return{G.Pair{G.Name{N.ref_old()},G.Update{N.ref_counted(),0n,G.Name{N.ref_text()}}}}}}}}

def moved(+w: S.Value,+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+at: G.Env) -> S.Value:
  S.seq(S.update(w,Q.entry(xs,n,t),9n),G.execute(after(name,copy),
    G.Bind{N.ref_counted(),S.update(w,Q.entry(xs,n,t),9n),G.Bind{N.ref_old(),S.word(n),G.Bind{N.ref_counted(),Q.entry(xs,n,t),at}}},S.Exact{}))

def ends(+w: S.Value,+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+at: G.Env) -> S.Value:
  S.seq(moved(w,name,copy,xs,n,t,at),G.execute(later(name,copy),G.Bind{N.ref_pair(),moved(w,name,copy,xs,n,t,at),at},S.Exact{}))

def strict(+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value) ->
  {G.execute(tail(checked(),name,copy),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) ==
   ends(S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),name,copy,xs,n,t,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}) : S.Value}:
  {==}

def loose(+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value) ->
  {G.execute(tail(wrapping(),name,copy),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) ==
   ends(S.word(S.sum(64n,n,1n)),name,copy,xs,n,t,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}) : S.Value}:
  {==}

# A count that does not fit is a fault on both sides.
def settled(b: Bool,+m: Nat,+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+at: G.Env,
            same: {ends(S.word(m),name,copy,xs,n,t,at) == Q.missed(S.word(m),xs,n,t,x) : S.Value}) ->
  {ends(S.checked(b,m),name,copy,xs,n,t,at) == Q.missed(S.checked(b,m),xs,n,t,x) : S.Value}:
  match b:
    case True{}: same
    case False{}: {==}

def misses(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.execute(tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) == Q.missed(S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x) : S.Value}:
  Equal.trans(S.Value,G.execute(tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),ends(S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)),xs,n,t,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}),Q.missed(S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x),
    strict(name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)),xs,n,t,x,up,v),
    settled(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)),xs,n,t,x,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},
      Equal.trans(S.Value,ends(S.word(S.sum(64n,n,1n)),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)),xs,n,t,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}),G.execute(tail(wrapping(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),Q.missed(S.word(S.sum(64n,n,1n)),xs,n,t,x),
        Equal.sym(S.Value,G.execute(tail(wrapping(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),ends(S.word(S.sum(64n,n,1n)),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)),xs,n,t,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}),loose(name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)),xs,n,t,x,up,v)),
        Equal.trans(S.Value,G.execute(tail(wrapping(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)},Q.missed(S.word(S.sum(64n,n,1n)),xs,n,t,x),
          appended(xs,n,t,x,up,v,fn,fx),
          Equal.sym(S.Value,Q.missed(S.word(S.sum(64n,n,1n)),xs,n,t,x),S.Good{Q.written(xs,n,S.sum(64n,n,1n),t,x)},Q.declared(xs,n,S.sum(64n,n,1n),t,x,fn,fx))))))

# The two calls of the program, with each called body still a variable.
def joined(+v: S.Value,+later: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) -> S.Value:
  S.seq(v,S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.apply(~S.pair,v,Q.entry(xs,n,t)),
    G.execute(later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{})))

def placed(+scan: G.Expr,+later: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.execute(program(scan,later),env(xs,n,t,x,up),S.Exact{}) ==
   joined(G.execute(scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),later,xs,n,t,x,up) : S.Value}:
  {==}

def looked(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.execute(lookup(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}) == Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Exact{})) : S.Value}:
  {==}

def continues(+v: S.Value,+later: G.Expr,+next: S.Value,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,
              same: {G.execute(later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) == Q.missed(next,xs,n,t,x) : S.Value}) ->
  {joined(v,later,xs,n,t,x,up) == Q.continued(v,next,xs,n,t,x) : S.Value}:
  %Equal.sym(S.Value,G.execute(later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),Q.missed(next,xs,n,t,x),same) :
    {S.seq(v,S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.apply(~S.pair,v,Q.entry(xs,n,t)),_)) == Q.continued(v,next,xs,n,t,x) : S.Value}
  {==}

def begun(+v: S.Value,+w: S.Value,+later: G.Expr,+goal: S.Value,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,same: {v == w : S.Value},
          run: {joined(w,later,xs,n,t,x,up) == goal : S.Value}) -> {joined(v,later,xs,n,t,x,up) == goal : S.Value}:
  %Equal.sym(S.Value,v,w,same) : {joined(_,later,xs,n,t,x,up) == goal : S.Value}
  run

# The source under the exact policy.
def exact(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.eval(N.refer(),env(xs,n,t,x,up),S.Exact{}) == Q.continued(Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Exact{})),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x) : S.Value}:
  evaluated(N.refer(),program(lookup(t),tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)))),env(xs,n,t,x,up),S.Exact{},Q.continued(Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Exact{})),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x),
    prepared(xs,n,t,x,up),
    Equal.trans(S.Value,G.execute(program(lookup(t),tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up)))),env(xs,n,t,x,up),S.Exact{}),
      joined(G.execute(lookup(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),xs,n,t,x,up),Q.continued(Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Exact{})),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x),
      placed(lookup(t),tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),xs,n,t,x,up),
      begun(G.execute(lookup(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Exact{})),tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),Q.continued(Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Exact{})),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x),xs,n,t,x,up,
        looked(xs,n,t,x,up),
        continues(Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Exact{})),tail(checked(),name(env(xs,n,t,x,up)),copy(env(xs,n,t,x,up))),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x,up,misses(xs,n,t,x,up,Ch.reject(Q.negative(x),Q.query(x),Q.walk(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.word(0n),S.Exact{})),fn,fx)))))

# A condition that holds lets its call run as if it were not there.
def guard(+c: G.Expr,+e: G.Expr) -> G.Expr:
  G.If{c,e,G.Abort{}}

def opens(+c: G.Expr,+e: G.Expr,+at: G.Env,yes: {G.execute(c,at,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(guard(c,e),at,S.Exact{}) == G.execute(e,at,S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.execute(c,at,S.Exact{}),S.bit(True{}),yes) : {S.choose(_,G.execute(e,at,S.Exact{}),S.Fault{}) == G.execute(e,at,S.Exact{}) : S.Value}
  {==}

def calling(+body: G.Expr,+later: G.Expr) -> G.Expr:
  G.Let{N.ref_pair(),G.Call{N.ref_count_index(),G.Let{N.ref_counted(),G.Name{N.ref_record()},body}},later}

def answering(+v: S.Value,+later: G.Expr,+at: G.Env) -> S.Value:
  S.seq(v,G.execute(later,G.Bind{N.ref_pair(),v,at},S.Exact{}))

def called(+body: G.Expr,+later: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value) ->
  {G.execute(calling(body,later),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) ==
   answering(G.execute(body,G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}),later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}) : S.Value}:
  {==}

def replies(+v: S.Value,+w: S.Value,+later: G.Expr,+at: G.Env,same: {v == w : S.Value}) -> {answering(v,later,at) == answering(w,later,at) : S.Value}:
  %Equal.sym(S.Value,v,w,same) : {answering(_,later,at) == answering(w,later,at) : S.Value}
  {==}

def counts(+c: G.Expr,+body: G.Expr,+later: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+v: S.Value,
           yes: {G.execute(c,G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(calling(guard(c,body),later),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) == G.execute(calling(body,later),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) : S.Value}:
  Equal.trans(S.Value,G.execute(calling(guard(c,body),later),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),
    answering(G.execute(guard(c,body),G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}),later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}),
    G.execute(calling(body,later),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),
    called(guard(c,body),later,xs,n,t,x,up,v),
    Equal.trans(S.Value,answering(G.execute(guard(c,body),G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}),later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}),
      answering(G.execute(body,G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}),later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}),
      G.execute(calling(body,later),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),
      replies(G.execute(guard(c,body),G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}),G.execute(body,G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}),later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},
        opens(c,body,G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},yes)),
      Equal.sym(S.Value,G.execute(calling(body,later),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),
        answering(G.execute(body,G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}},S.Exact{}),later,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)}),called(body,later,xs,n,t,x,up,v))))

def swapped(+v: S.Value,+e: G.Expr,+f: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,
            same: {G.execute(e,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) == G.execute(f,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}) : S.Value}) ->
  {joined(v,e,xs,n,t,x,up) == joined(v,f,xs,n,t,x,up) : S.Value}:
  %Equal.sym(S.Value,G.execute(e,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),G.execute(f,G.Bind{N.ref_found(),v,env(xs,n,t,x,up)},S.Exact{}),same) :
    {S.seq(v,S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.apply(~S.pair,v,Q.entry(xs,n,t)),_)) == joined(v,f,xs,n,t,x,up) : S.Value}
  {==}

def allows(+a: G.Expr,+b: G.Expr,+scan: G.Expr,+body: G.Expr,+later: G.Expr,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,
           one: {G.execute(a,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}) == S.bit(True{}) : S.Value},
           two: {G.execute(b,G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),G.execute(scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),env(xs,n,t,x,up)}},S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(program(guard(a,scan),calling(guard(b,body),later)),env(xs,n,t,x,up),S.Exact{}) ==
   G.execute(program(scan,calling(body,later)),env(xs,n,t,x,up),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,G.execute(program(guard(a,scan),calling(guard(b,body),later)),env(xs,n,t,x,up),S.Exact{}),
    joined(G.execute(guard(a,scan),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),calling(guard(b,body),later),xs,n,t,x,up),
    G.execute(program(scan,calling(body,later)),env(xs,n,t,x,up),S.Exact{}),
    placed(guard(a,scan),calling(guard(b,body),later),xs,n,t,x,up),
    begun(G.execute(guard(a,scan),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),G.execute(scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),calling(guard(b,body),later),
      G.execute(program(scan,calling(body,later)),env(xs,n,t,x,up),S.Exact{}),xs,n,t,x,up,opens(a,scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},one),
      Equal.trans(S.Value,joined(G.execute(scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),calling(guard(b,body),later),xs,n,t,x,up),
        joined(G.execute(scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),calling(body,later),xs,n,t,x,up),
        G.execute(program(scan,calling(body,later)),env(xs,n,t,x,up),S.Exact{}),
        swapped(G.execute(scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),calling(guard(b,body),later),calling(body,later),xs,n,t,x,up,
          counts(b,body,later,xs,n,t,x,up,G.execute(scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),two)),
        Equal.sym(S.Value,G.execute(program(scan,calling(body,later)),env(xs,n,t,x,up),S.Exact{}),
          joined(G.execute(scan,G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),env(xs,n,t,x,up)}},S.Exact{}),calling(body,later),xs,n,t,x,up),placed(scan,calling(body,later),xs,n,t,x,up)))))
