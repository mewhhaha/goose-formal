import Base
import ./BINDINGS.bend as N
import ./ArrayRef.bend as A
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./SearchCounter.bend as Q
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S

# The first writer of cc_array_value_ref: cc_ref_temp and cc_set, then
# three appends of its own. The bodies of the two append functions stay
# variables while the program runs over them.
def naming(+slot: Nat,+bytes: List<&2,Nat>,+at: Nat,+name: G.Expr) -> G.Expr:
  G.Call{N.ref_name_index(),G.Let{N.ref_name_text(),G.Name{slot},G.Let{N.ref_name_bytes(),G.Literal{bytes},G.Let{N.ref_name_number(),G.Name{at},name}}}}

def copying(+slot: Nat,+bytes: List<&2,Nat>,+copy: G.Expr) -> G.Expr:
  G.Call{N.ref_copy_index(),G.Let{N.ref_copy_text(),G.Name{slot},G.Let{N.ref_copy_bytes(),G.Literal{bytes},copy}}}

def wrapping() -> G.Expr:
  G.Binary{S.WrapAdd{64n},G.Member{43n,9n},G.Integer{1n}}

def checked() -> G.Expr:
  G.Compute{S.Plus{},False{},G.Member{43n,9n},G.Integer{1n}}

# cc_ref_temp after its number was counted up.
def after3() -> G.Expr:
  G.Return{G.Pair{G.Name{44n},G.Update{43n,0n,G.Name{45n}}}}

def after2(+copy: G.Expr) -> G.Expr:
  G.Let{45n,copying(45n,A.zero(),copy),after3()}

def after1(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{45n,naming(45n,Q.front(),44n,name),after2(copy)}

def after(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{45n,G.Member{43n,0n},after1(name,copy)}

def counter(+next: G.Expr,+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Block{G.Let{44n,G.Member{43n,9n},G.Let{43n,G.Update{43n,9n,next},after(name,copy)}}}

# cc_set.
def setting(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{62n,naming(62n,Q.value(),61n,name),copying(62n,Q.equals(),copy)}

def set(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Call{13n,G.Let{60n,G.Update{1n,0n,G.Name{59n}},G.Let{61n,G.Name{58n},G.Block{G.Let{62n,G.Member{60n,0n},setting(name,copy)}}}}}

def last4() -> G.Expr:
  G.Return{G.Pair{G.Name{58n},G.Pair{G.Name{0n},G.Update{1n,0n,G.Name{59n}}}}}

def last3(+copy: G.Expr) -> G.Expr:
  G.Let{59n,copying(59n,A.base(),copy),last4()}

def last2(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{59n,naming(59n,Q.value(),2n,name),last3(copy)}

def last1(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{59n,copying(59n,A.opening(),copy),last2(name,copy)}

def last(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{59n,set(name,copy),last1(name,copy)}

def later(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Let{1n,G.Second{G.Name{57n}},G.Let{58n,G.First{G.Name{57n}},G.Let{59n,G.Member{1n,0n},last(name,copy)}}}

def writer(+next: G.Expr,+name: G.Expr,+copy: G.Expr) -> G.Expr:
  G.Block{G.Let{57n,G.Call{9n,G.Let{43n,G.Name{1n},counter(next,name,copy)}},later(name,copy)}}

# The called bodies after their loops are unrolled.
def name() -> G.Expr:
  G.expand(N.naming(),G.EmptyEnv{})

def copy() -> G.Expr:
  G.expand(N.copying(),G.EmptyEnv{})

def named(+at: G.Env,+bytes: List<&2,Nat>,+y: Nat,+ys: List<&2,Nat>,+os: List<&2,Nat>,fit: {B.low(64n,y) == y : Nat}) ->
  {G.execute(name(),G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}) ==
   P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value}:
  Equal.trans(S.Value,G.execute(name(),G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}),
    P.name(P.result(os,ys),bytes,y),P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))),{==},P.named(os,ys,bytes,y,fit))

def copied(+at: G.Env,+bytes: List<&2,Nat>,+ys: List<&2,Nat>,+os: List<&2,Nat>) ->
  {G.execute(copy(),G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value}:
  Equal.trans(S.Value,G.execute(copy(),G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}),
    P.put(P.result(os,ys),bytes),P.result(os,S.concat(ys,bytes)),{==},P.placed(os,ys,bytes))

# Run one let whose value is known.
def bound(b: Bool,+a: S.Atom,+slot: Nat,+rest: G.Expr,+at: G.Env,+p: S.Policy) ->
  {S.stage(b,S.Good{a},+v => G.execute(rest,G.Bind{slot,v,at},p)) == G.execute(rest,G.Bind{slot,S.Good{a},at},p) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def step(+slot: Nat,+e: G.Expr,+rest: G.Expr,+at: G.Env,+p: S.Policy,+a: S.Atom,+goal: S.Value,
         one: {G.execute(e,at,p) == S.Good{a} : S.Value},two: {G.execute(rest,G.Bind{slot,S.Good{a},at},p) == goal : S.Value}) ->
  {G.execute(G.Let{slot,e,rest},at,p) == goal : S.Value}:
  %Equal.sym(S.Value,G.execute(e,at,p),S.Good{a},one) :
    {S.stage(G.replaces(slot,e),_,+v => G.execute(rest,G.Bind{slot,v,at},p)) == goal : S.Value}
  %Equal.sym(S.Value,S.stage(G.replaces(slot,e),S.Good{a},+v => G.execute(rest,G.Bind{slot,v,at},p)),G.execute(rest,G.Bind{slot,S.Good{a},at},p),
     bound(G.replaces(slot,e),a,slot,rest,at,p)) : {_ == goal : S.Value}
  two

# The slots of cc_ref_temp and of its caller.
def inside(+at: G.Env,+os: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{43n,S.Good{Q.body(os,Nil{},next,t)},G.Bind{44n,S.word(n),G.Bind{43n,Q.entry(os,n,t),at}}}

def outside(+at: G.Env,+os: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{58n,S.word(n),G.Bind{1n,S.Good{Q.body(os,A.text2(n),next,t)},G.Bind{57n,S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),next,t)}},at}}}

def within(+at: G.Env,+os: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{61n,S.word(n),G.Bind{60n,S.Good{Q.body(os,A.text2(n),next,t)},G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)}}}

# The bodies of the two append functions are variables here. Each use of
# one gets its own proof of what it appends.
def counts(+name: G.Expr,+copy: G.Expr,+at: G.Env,+os: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>,
   say1: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+y: Nat -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> -> @fit: {B.low(64n,y) == y : Nat} ->
     {G.execute(name,G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}) == P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value},
   put1: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   +fn: {B.low(64n,n) == n : Nat}) ->
  {G.execute(after(name,copy),inside(at,os,n,next,t),S.Exact{}) == S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),next,t)}} : S.Value}:
  step(45n,G.Member{43n,0n},after1(name,copy),inside(at,os,n,next,t),S.Exact{},S.Buffer{os,Nil{}},S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),next,t)}},{==},
    step(45n,naming(45n,Q.front(),44n,name),after2(copy),G.Bind{45n,P.result(os,Nil{}),inside(at,os,n,next,t)},S.Exact{},S.Buffer{os,A.text1(n)},S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),next,t)}},
      say1(G.Bind{45n,P.result(os,Nil{}),inside(at,os,n,next,t)},Q.front(),n,Nil{},os,fn),
      step(45n,copying(45n,A.zero(),copy),after3(),G.Bind{45n,P.result(os,A.text1(n)),G.Bind{45n,P.result(os,Nil{}),inside(at,os,n,next,t)}},S.Exact{},S.Buffer{os,A.text2(n)},S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),next,t)}},
        put1(G.Bind{45n,P.result(os,A.text1(n)),G.Bind{45n,P.result(os,Nil{}),inside(at,os,n,next,t)}},A.zero(),A.text1(n),os),{==})))

def sets(+name: G.Expr,+copy: G.Expr,+at: G.Env,+os: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>,
   say1: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+y: Nat -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> -> @fit: {B.low(64n,y) == y : Nat} ->
     {G.execute(name,G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}) == P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value},
   put1: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   +fn: {B.low(64n,n) == n : Nat}) ->
  {G.execute(set(name,copy),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)},S.Exact{}) == P.result(os,A.text4(n)) : S.Value}:
  step(62n,G.Member{60n,0n},setting(name,copy),within(at,os,n,next,t),S.Exact{},S.Buffer{os,A.text2(n)},P.result(os,A.text4(n)),{==},
    step(62n,naming(62n,Q.value(),61n,name),copying(62n,Q.equals(),copy),G.Bind{62n,P.result(os,A.text2(n)),within(at,os,n,next,t)},S.Exact{},S.Buffer{os,A.text3(n)},P.result(os,A.text4(n)),
      say1(G.Bind{62n,P.result(os,A.text2(n)),within(at,os,n,next,t)},Q.value(),n,A.text2(n),os,fn),
      put1(G.Bind{62n,P.result(os,A.text3(n)),G.Bind{62n,P.result(os,A.text2(n)),within(at,os,n,next,t)}},Q.equals(),A.text3(n),os)))

def finishes(+name: G.Expr,+copy: G.Expr,+at: G.Env,+os: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+p: S.Atom,
             three: {G.lookup(at,2n) == S.word(x) : S.Value},zero: {G.lookup(at,0n) == S.Good{p} : S.Value},
   say1: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+y: Nat -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> -> @fit: {B.low(64n,y) == y : Nat} ->
     {G.execute(name,G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}) == P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value},
   say2: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+y: Nat -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> -> @fit: {B.low(64n,y) == y : Nat} ->
     {G.execute(name,G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}) == P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value},
   put1: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   put2: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   put3: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.execute(later(name,copy),G.Bind{57n,S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),next,t)}},at},S.Exact{}) == S.Good{S.Pair{S.Word{n},S.Pair{p,Q.body(os,A.text7(n,x),next,t)}}} : S.Value}:
  step(59n,set(name,copy),last1(name,copy),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)},S.Exact{},S.Buffer{os,A.text4(n)},S.Good{S.Pair{S.Word{n},S.Pair{p,Q.body(os,A.text7(n,x),next,t)}}},sets(name,copy,at,os,n,next,t,say1,put1,fn),
    step(59n,copying(59n,A.opening(),copy),last2(name,copy),G.Bind{59n,P.result(os,A.text4(n)),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)}},S.Exact{},S.Buffer{os,A.text5(n)},S.Good{S.Pair{S.Word{n},S.Pair{p,Q.body(os,A.text7(n,x),next,t)}}},
      put2(G.Bind{59n,P.result(os,A.text4(n)),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)}},A.opening(),A.text4(n),os),
      step(59n,naming(59n,Q.value(),2n,name),last3(copy),G.Bind{59n,P.result(os,A.text5(n)),G.Bind{59n,P.result(os,A.text4(n)),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)}}},S.Exact{},S.Buffer{os,A.text6(n,x)},S.Good{S.Pair{S.Word{n},S.Pair{p,Q.body(os,A.text7(n,x),next,t)}}},
        (%Equal.sym(S.Value,G.lookup(at,2n),S.word(x),three) : {S.seq(_,G.execute(name,G.Bind{N.ref_name_number(),_,G.Bind{N.ref_name_bytes(),S.view(Q.value()),G.Bind{N.ref_name_text(),P.result(os,A.text5(n)),G.Bind{59n,P.result(os,A.text5(n)),G.Bind{59n,P.result(os,A.text4(n)),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)}}}}}},S.Exact{})) == P.result(os,A.text6(n,x)) : S.Value}
          say2(G.Bind{59n,P.result(os,A.text5(n)),G.Bind{59n,P.result(os,A.text4(n)),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)}}},Q.value(),x,A.text5(n),os,fx)),
        step(59n,copying(59n,A.base(),copy),last4(),G.Bind{59n,P.result(os,A.text6(n,x)),G.Bind{59n,P.result(os,A.text5(n)),G.Bind{59n,P.result(os,A.text4(n)),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)}}}},S.Exact{},S.Buffer{os,A.text7(n,x)},S.Good{S.Pair{S.Word{n},S.Pair{p,Q.body(os,A.text7(n,x),next,t)}}},
          put3(G.Bind{59n,P.result(os,A.text6(n,x)),G.Bind{59n,P.result(os,A.text5(n)),G.Bind{59n,P.result(os,A.text4(n)),G.Bind{59n,P.result(os,A.text2(n)),outside(at,os,n,next,t)}}}},A.base(),A.text6(n,x),os),
          (%Equal.sym(S.Value,G.lookup(at,0n),S.Good{p},zero) : {S.apply(~S.pair,S.word(n),S.apply(~S.pair,_,S.Good{Q.body(os,A.text7(n,x),next,t)})) == S.Good{S.Pair{S.Word{n},S.Pair{p,Q.body(os,A.text7(n,x),next,t)}}} : S.Value}
            {==})))))

# The slots of the caller after its query.
def scope(+p: S.Atom,+r: S.Value,+i: Nat,+old: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> G.Env:
  G.Bind{0n,S.Good{p},G.Bind{42n,r,G.Bind{3n,S.word(i),G.Bind{2n,S.word(x),G.Bind{1n,Q.entry(os,n,t),G.Bind{0n,old,G.EmptyEnv{}}}}}}}

def written(+name: G.Expr,+copy: G.Expr,+p: S.Atom,+r: S.Value,+i: Nat,+old: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
   say1: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+y: Nat -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> -> @fit: {B.low(64n,y) == y : Nat} ->
     {G.execute(name,G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}) == P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value},
   say2: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+y: Nat -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> -> @fit: {B.low(64n,y) == y : Nat} ->
     {G.execute(name,G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}) == P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value},
   say3: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+y: Nat -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> -> @fit: {B.low(64n,y) == y : Nat} ->
     {G.execute(name,G.Bind{N.ref_name_number(),S.word(y),G.Bind{N.ref_name_bytes(),S.view(bytes),G.Bind{N.ref_name_text(),P.result(os,ys),at}}},S.Exact{}) == P.result(os,S.concat(ys,S.concat(bytes,S.signed_digits(y)))) : S.Value},
   put1: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   put2: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   put3: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   put4: @+at: G.Env -> @+bytes: List<&2,Nat> -> @+ys: List<&2,Nat> -> @+os: List<&2,Nat> ->
     {G.execute(copy,G.Bind{N.ref_copy_bytes(),S.view(bytes),G.Bind{N.ref_copy_text(),P.result(os,ys),at}},S.Exact{}) == P.result(os,S.concat(ys,bytes)) : S.Value},
   +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.execute(writer(wrapping(),name,copy),scope(p,r,i,old,os,n,t,x),S.Exact{}) == S.Good{A.answer(p,os,n,t,x)} : S.Value}:
  step(57n,G.Call{9n,G.Let{43n,G.Name{1n},counter(wrapping(),name,copy)}},later(name,copy),scope(p,r,i,old,os,n,t,x),S.Exact{},S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)},S.Good{A.answer(p,os,n,t,x)},
    step(43n,G.Name{1n},counter(wrapping(),name,copy),scope(p,r,i,old,os,n,t,x),S.Exact{},Q.body(os,Nil{},n,t),S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)}},{==},
      step(44n,G.Member{43n,9n},G.Let{43n,G.Update{43n,9n,wrapping()},after(name,copy)},G.Bind{43n,Q.entry(os,n,t),scope(p,r,i,old,os,n,t,x)},S.Exact{},S.Word{n},S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)}},{==},
        step(43n,G.Update{43n,9n,wrapping()},after(name,copy),G.Bind{44n,S.word(n),G.Bind{43n,Q.entry(os,n,t),scope(p,r,i,old,os,n,t,x)}},S.Exact{},Q.body(os,Nil{},S.sum(64n,n,1n),t),S.Good{S.Pair{S.Word{n},Q.body(os,A.text2(n),S.sum(64n,n,1n),t)}},{==},
          counts(name,copy,scope(p,r,i,old,os,n,t,x),os,n,S.sum(64n,n,1n),t,say1,put1,fn)))),
    finishes(name,copy,scope(p,r,i,old,os,n,t,x),os,n,S.sum(64n,n,1n),t,x,p,{==},{==},say2,say3,put2,put3,put4,fn,fx))

# The checked count only faults under the exact policy.
def wraps(+name: G.Expr,+copy: G.Expr,+p: S.Atom,+r: S.Value,+i: Nat,+old: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+m: Nat) ->
  {G.execute(writer(checked(),name,copy),scope(p,r,i,old,os,n,t,x),S.Modulo{m}) == G.execute(writer(wrapping(),name,copy),scope(p,r,i,old,os,n,t,x),S.Modulo{m}) : S.Value}:
  {==}

def machine(+p: S.Atom,+r: S.Value,+i: Nat,+old: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+m: Nat,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.execute(writer(checked(),name(),copy()),scope(p,r,i,old,os,n,t,x),S.Modulo{m}) == S.Good{A.answer(p,os,n,t,x)} : S.Value}:
  Equal.trans(S.Value,G.execute(writer(checked(),name(),copy()),scope(p,r,i,old,os,n,t,x),S.Modulo{m}),G.execute(writer(wrapping(),name(),copy()),scope(p,r,i,old,os,n,t,x),S.Modulo{m}),S.Good{A.answer(p,os,n,t,x)},
    wraps(name(),copy(),p,r,i,old,os,n,t,x,m),E.returned(writer(wrapping(),name(),copy()),scope(p,r,i,old,os,n,t,x),m,A.answer(p,os,n,t,x),written(name(),copy(),p,r,i,old,os,n,t,x,named,named,named,copied,copied,copied,copied,fn,fx)))

# The exact count as a value. It is a fault when it does not fit.
def moved(+w: S.Value,+name: G.Expr,+copy: G.Expr,+at: G.Env,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>) -> S.Value:
  S.seq(S.update(w,Q.entry(os,n,t),9n),G.execute(after(name,copy),G.Bind{43n,S.update(w,Q.entry(os,n,t),9n),G.Bind{44n,S.word(n),G.Bind{43n,Q.entry(os,n,t),at}}},S.Exact{}))

def ends(+w: S.Value,+name: G.Expr,+copy: G.Expr,+at: G.Env,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>) -> S.Value:
  S.seq(moved(w,name,copy,at,os,n,t),G.execute(later(name,copy),G.Bind{57n,moved(w,name,copy,at,os,n,t),at},S.Exact{}))

def strict(+name: G.Expr,+copy: G.Expr,+p: S.Atom,+r: S.Value,+i: Nat,+old: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {G.execute(writer(checked(),name,copy),scope(p,r,i,old,os,n,t,x),S.Exact{}) == ends(S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),name,copy,scope(p,r,i,old,os,n,t,x),os,n,t) : S.Value}:
  {==}

def loose(+name: G.Expr,+copy: G.Expr,+p: S.Atom,+r: S.Value,+i: Nat,+old: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {G.execute(writer(wrapping(),name,copy),scope(p,r,i,old,os,n,t,x),S.Exact{}) == ends(S.word(S.sum(64n,n,1n)),name,copy,scope(p,r,i,old,os,n,t,x),os,n,t) : S.Value}:
  {==}

def settled(b: Bool,+k: Nat,+name: G.Expr,+copy: G.Expr,+at: G.Env,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+a: S.Atom,
            same: {ends(S.word(k),name,copy,at,os,n,t) == S.Good{a} : S.Value}) ->
  {ends(S.checked(b,k),name,copy,at,os,n,t) == A.fits(b,a) : S.Value}:
  match b:
    case True{}: same
    case False{}: {==}

def exact(+p: S.Atom,+r: S.Value,+i: Nat,+old: S.Value,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.execute(writer(checked(),name(),copy()),scope(p,r,i,old,os,n,t,x),S.Exact{}) == A.fits(S.safe(S.Plus{},63n,n,1n),A.answer(p,os,n,t,x)) : S.Value}:
  Equal.trans(S.Value,G.execute(writer(checked(),name(),copy()),scope(p,r,i,old,os,n,t,x),S.Exact{}),ends(S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),name(),copy(),scope(p,r,i,old,os,n,t,x),os,n,t),A.fits(S.safe(S.Plus{},63n,n,1n),A.answer(p,os,n,t,x)),
    strict(name(),copy(),p,r,i,old,os,n,t,x),
    settled(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n),name(),copy(),scope(p,r,i,old,os,n,t,x),os,n,t,A.answer(p,os,n,t,x),
      Equal.trans(S.Value,ends(S.word(S.sum(64n,n,1n)),name(),copy(),scope(p,r,i,old,os,n,t,x),os,n,t),G.execute(writer(wrapping(),name(),copy()),scope(p,r,i,old,os,n,t,x),S.Exact{}),S.Good{A.answer(p,os,n,t,x)},
        Equal.sym(S.Value,G.execute(writer(wrapping(),name(),copy()),scope(p,r,i,old,os,n,t,x),S.Exact{}),ends(S.word(S.sum(64n,n,1n)),name(),copy(),scope(p,r,i,old,os,n,t,x),os,n,t),loose(name(),copy(),p,r,i,old,os,n,t,x)),
        written(name(),copy(),p,r,i,old,os,n,t,x,named,named,named,copied,copied,copied,copied,fn,fx))))
