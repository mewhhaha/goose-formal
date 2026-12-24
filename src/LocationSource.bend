import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./LocationTrip.bend as Q
import ./Wasm.bend as W
import ./Residue.bend as R
import ./DecimalAgreement.bend as DA

# The captured loop: its test, its visit and its increment.
def test() -> G.Expr: G.Binary{S.SignedLt{},G.Name{7n},G.Name{8n}}
def visit() -> G.Expr:
  G.Let{5n,G.First{G.Name{9n}},G.Let{6n,G.Second{G.Name{9n}},G.If{G.Binary{S.Eq{},G.Index{G.Member{0n,0n},G.Name{7n}},G.Integer{10n}},
    G.Let{5n,G.Compute{S.Plus{},False{},G.Name{5n},G.Integer{1n}},G.Let{6n,G.Integer{1n},G.Pair{G.Name{5n},G.Name{6n}}}},
    G.Let{6n,G.Compute{S.Plus{},False{},G.Name{6n},G.Integer{1n}},G.Pair{G.Name{5n},G.Name{6n}}}}}}
def next() -> G.Expr: G.Compute{S.Plus{},False{},G.Name{7n},G.Integer{1n}}
def loop(n: Nat) -> G.Expr: G.passes(n,9n,7n,test(),visit(),next())


# One visit on the values of its four names.
def plus(+o: S.Policy,x: S.Value) -> S.Value: S.calculate_at(63n,S.Plus{},False{},o,x,S.Good{S.Word{1n}})

def visited(+o: S.Policy,+text: S.Value,+i: S.Value,+x: S.Value) -> S.Value:
  S.seq(S.first(x),S.seq(S.second(x),S.choose(S.binary_with(S.Eq{},S.Exact{},S.apply(~S.index,text,i),S.Good{S.Word{10n}}),
    S.seq(plus(o,S.first(x)),S.apply(~S.pair,plus(o,S.first(x)),S.Good{S.Word{1n}})),
    S.seq(plus(o,S.second(x)),S.apply(~S.pair,S.first(x),plus(o,S.second(x)))))))

def turn(+n: Nat,+o: S.Policy,+env: G.Env,+text: S.Value,+i: S.Value,+e: S.Value,+x: S.Value) -> S.Value:
  S.choose(S.binary_with(S.SignedLt{},S.Exact{},i,e),S.chain(visited(o,text,i,x),+v => S.seq(plus(o,i),
    G.execute(loop(n),G.Bind{7n,plus(o,i),G.Bind{9n,v,env}},o))),x)

def values(+n: Nat,+env: G.Env,o: S.Policy) ->
  {G.execute(loop(1n+n),env,o) ==
   turn(n,o,env,S.member(G.lookup(env,0n),0n),G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)) : S.Value}:
  match o:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def pair(+l: Nat,+c: Nat) -> S.Value: S.Good{S.Pair{S.Word{l},S.Word{c}}}

def picked(+h: Bool,+line: S.Atom,+on: S.Atom,-go: @+v:S.Value -> S.Value) ->
  {S.chain(S.choose(S.bit(h),S.Good{line},S.Good{on}),go) == Bool.pick(S.Value,h,go(S.Good{line}),go(S.Good{on})) : S.Value}:
  match h:
    case True{}: {==}
    case False{}: {==}

def decide(+o: Cmp,+b: Bool,+y: Nat,+last: S.Value,+line: S.Atom,+on: S.Atom,-go: @+v:S.Value -> S.Value) ->
  {S.choose(S.Good{S.Bit{Cmp.is_lt(o)}},S.chain(S.choose(S.binary_with(S.Eq{},S.Exact{},S.within(b,S.within(b,S.word(y))),S.Good{S.Word{10n}}),
     S.Good{line},S.Good{on}),go),last) ==
   Q.pick(Cmp.is_ge(o),b,Nat.is_eq(y,10n),last,go(S.Good{on}),go(S.Good{line})) : S.Value}:
  match o b:
    case EQ{} _: {==}
    case GT{} _: {==}
    case LT{} False{}: {==}
    case LT{} True{}: picked(Nat.is_eq(y,10n),line,on,go)

def Reads(+env: G.Env,+k: Nat,+v: S.Value) -> Data: {G.lookup(env,k) == v : S.Value}

# The captured loop computes the trip from any environment that holds the
# text, the limit, the cursor and both counters.
def loops(n: Nat,+m: Nat,+env: G.Env,+record: S.Value,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,
          +hr: Reads(env,0n,record),+ht: {S.member(record,0n) == S.view(text) : S.Value},
          +hi: Reads(env,7n,S.word(i)),+he: Reads(env,8n,S.word(e)),+hx: Reads(env,9n,pair(l,c))) ->
  {G.execute(loop(n),env,S.Modulo{m}) == Q.trip(n,63n,text,l,c,i,e) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +want = Q.trip(1n+k,63n,text,l,c,i,e)
      +next = S.sum(64n,i,1n)
      +l1 = S.sum(64n,l,1n)
      +c1 = S.sum(64n,c,1n)
      +o = Z.compare(i,e)
      +b = Nat.is_lt(i,S.count(text))
      +u : G.Env = G.Bind{7n,S.word(next),G.Bind{9n,pair(l,c1),env}}
      +v : G.Env = G.Bind{7n,S.word(next),G.Bind{9n,pair(l1,1n),env}}
      %Equal.sym(S.Value,G.execute(loop(1n+k),env,S.Modulo{m}),
        turn(k,S.Modulo{m},env,S.member(G.lookup(env,0n),0n),G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)),values(k,env,S.Modulo{m})) : {_ == want : S.Value}
      %Equal.sym(S.Value,G.lookup(env,0n),record,hr) :
        {turn(k,S.Modulo{m},env,S.member(_,0n),G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)) == want : S.Value}
      %Equal.sym(S.Value,S.member(record,0n),S.view(text),ht) :
        {turn(k,S.Modulo{m},env,_,G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)) == want : S.Value}
      %Equal.sym(S.Value,G.lookup(env,7n),S.word(i),hi) : {turn(k,S.Modulo{m},env,S.view(text),_,G.lookup(env,8n),G.lookup(env,9n)) == want : S.Value}
      %Equal.sym(S.Value,G.lookup(env,8n),S.word(e),he) : {turn(k,S.Modulo{m},env,S.view(text),S.word(i),_,G.lookup(env,9n)) == want : S.Value}
      %Equal.sym(S.Value,G.lookup(env,9n),pair(l,c),hx) : {turn(k,S.Modulo{m},env,S.view(text),S.word(i),S.word(e),_) == want : S.Value}
      %Equal.sym(S.Value,S.fetch(text,i),S.within(b,S.word(W.byte(text,i))),DA.fetched(text,i)) :
        {S.choose(S.Good{S.Bit{Cmp.is_lt(o)}},S.chain(S.choose(S.binary_with(S.Eq{},S.Exact{},S.within(b,_),S.Good{S.Word{10n}}),
          pair(l1,1n),pair(l,c1)),+v => G.execute(loop(k),G.Bind{7n,S.word(next),G.Bind{9n,v,env}},S.Modulo{m})),pair(l,c)) == want : S.Value}
      %Equal.sym(S.Value,S.choose(S.Good{S.Bit{Cmp.is_lt(o)}},S.chain(S.choose(S.binary_with(S.Eq{},S.Exact{},S.within(b,S.within(b,S.word(W.byte(text,i)))),S.Good{S.Word{10n}}),
          pair(l1,1n),pair(l,c1)),+v => G.execute(loop(k),G.Bind{7n,S.word(next),G.Bind{9n,v,env}},S.Modulo{m})),pair(l,c)),
        Q.pick(Cmp.is_ge(o),b,Q.breaks(text,i),pair(l,c),G.execute(loop(k),u,S.Modulo{m}),G.execute(loop(k),v,S.Modulo{m})),
        decide(o,b,W.byte(text,i),pair(l,c),S.Pair{S.Word{l1},S.Word{1n}},S.Pair{S.Word{l},S.Word{c1}},
          +v => G.execute(loop(k),G.Bind{7n,S.word(next),G.Bind{9n,v,env}},S.Modulo{m}))) : {_ == want : S.Value}
      Q.agree(Cmp.is_ge(o),b,Q.breaks(text,i),pair(l,c),G.execute(loop(k),u,S.Modulo{m}),G.execute(loop(k),v,S.Modulo{m}),
        Q.trip(k,63n,text,l,c1,next,e),Q.trip(k,63n,text,l1,1n,next,e),
        +ok => (loops(k,m,u,record,text,l,c1,next,e,hr,ht,{==},he,{==}),loops(k,m,v,record,text,l1,1n,next,e,hr,ht,{==},he,{==})))
