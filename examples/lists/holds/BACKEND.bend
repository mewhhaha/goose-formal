import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Wasm.bend as W
import ./CallResult.bend as Out
import ./Recursion.bend as Rec
import ./LinkedGuard.bend as Link
import ./Target.bend as T
import ./Capture.bend as C
import ./Guard.bend as H
import ./Countdown.bend as Count
import ./Falling.bend as Falling
import ./LoopFrames.bend as Frames
import ./RowEdit.bend as E
import ./Trailing.bend as Trailing

def enclosing(+r: S.Value, +w: S.Value) -> G.Env:
  G.Bind{2n,S.apply(~S.index,S.member(r,5n),w),G.Bind{1n,w,G.Bind{0n,r,G.EmptyEnv{}}}}

def walk_inputs(+r: S.Value, +w: S.Value) -> G.Env:
  G.Bind{4n,w,G.Bind{3n,r,enclosing(r,w)}}

def tables_in(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank())))

def loop0_1(fuel: Nat, +how: S.Policy, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value) -> S.Value:
  match fuel:
    case 0n:
      S.Fault{}
    case 1n++n:
      S.choose(S.binary(S.Lt{}, how, v6, S.length(v2)), S.bind(S.apply(~S.column, v2, S.apply(~S.pair, v6, S.word(0n))), +v7 => S.choose(S.binary(S.Eq{}, how, v7, S.member(v4, 1n)), S.bind(S.bit(True{}), +v5 => loop0_1(n, how, v0, v1, v2, v3, v4, v5, S.calculate(S.Plus{}, False{}, how, v6, S.word(1n)))), loop0_1(n, how, v0, v1, v2, v3, v4, v5, S.calculate(S.Plus{}, False{}, how, v6, S.word(1n))))), v5)

def loop0_3(fuel: Nat, +how: S.Policy, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value, +v7: S.Value, +v8: S.Value) -> S.Value:
  match fuel:
    case 0n:
      S.Fault{}
    case 1n++n:
      S.choose(S.binary(S.Lt{}, how, v8, S.length(v2)), S.bind(S.apply(~S.column, v2, S.apply(~S.pair, v8, S.word(0n))), +v9 => S.choose(S.binary(S.Eq{}, how, v9, S.widen32(v6)), S.bind(S.bit(True{}), +v7 => loop0_3(n, how, v0, v1, v2, v3, v4, v5, v6, v7, S.calculate(S.Plus{}, False{}, how, v8, S.word(1n)))), loop0_3(n, how, v0, v1, v2, v3, v4, v5, v6, v7, S.calculate(S.Plus{}, False{}, how, v8, S.word(1n))))), v7)

def loop0_2(fuel: Nat, +how: S.Policy, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value) -> S.Value:
  match fuel:
    case 0n:
      S.Fault{}
    case 1n++n:
      S.choose(S.binary(S.SignedGe{}, how, v5, S.word(0n)), S.bind(S.apply(~S.column, S.member(v0, 4n), S.apply(~S.pair, v5, S.word(10n))), +v6 => S.bind(S.binary(S.SignedLt32{}, how, v6, S.word(0n)), +v7 => S.bind(loop0_3(S.visits(S.member(v0, 5n)), how, v0, v1, v2, v3, v4, v5, v6, v7, S.word(0n)), +v8 => S.bind(v8, +v7 => S.choose(S.invert(v7), S.bind(S.apply(~S.push_row, v2, S.apply(~S.row_cell, S.widen32(v6), S.Good{S.PendingRow{Nil{}}})), +v2 => S.bind(S.widen32(S.apply(~S.column, S.member(v0, 4n), S.apply(~S.pair, v5, S.word(6n)))), +v5 => loop0_2(n, how, v0, v1, v2, v3, v4, v5))), S.bind(S.widen32(S.apply(~S.column, S.member(v0, 4n), S.apply(~S.pair, v5, S.word(6n)))), +v5 => loop0_2(n, how, v0, v1, v2, v3, v4, v5))))))), S.apply(~S.pair, v2, v5))

def loop0_0(fuel: Nat, +how: S.Policy, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  match fuel:
    case 0n:
      S.Fault{}
    case 1n++n:
      S.choose(S.binary(S.SignedLt{}, how, v3, S.length(v2)), S.bind(S.apply(~S.index, S.member(v0, 5n), S.apply(~S.column, v2, S.apply(~S.pair, v3, S.word(0n)))), +v4 => S.bind(S.calculate(S.Plus{}, False{}, how, v3, S.word(1n)), +v3 => S.choose(S.binary(S.Or{}, how, S.binary(S.Eq{}, how, S.member(v4, 0n), S.word(6n)), S.binary(S.And{}, how, S.binary(S.Eq{}, how, S.member(v4, 0n), S.word(7n)), S.binary(S.SignedLt{}, how, S.member(v4, 11n), S.word(0n)))), S.bit(True{}), S.choose(S.binary(S.And{}, how, S.binary(S.Eq{}, how, S.member(v4, 0n), S.word(5n)), S.binary(S.SignedGe{}, how, S.member(v4, 1n), S.word(0n))), S.bind(S.bit(False{}), +v5 => S.bind(loop0_1(S.visits(S.member(v0, 5n)), how, v0, v1, v2, v3, v4, v5, S.word(0n)), +v6 => S.bind(v6, +v5 => S.choose(S.invert(v5), S.bind(S.apply(~S.push_row, v2, S.apply(~S.row_cell, S.member(v4, 1n), S.Good{S.PendingRow{Nil{}}})), +v2 => loop0_0(n, how, v0, v1, v2, v3)), loop0_0(n, how, v0, v1, v2, v3))))), S.choose(S.binary(S.Or{}, how, S.binary(S.Or{}, how, S.binary(S.Eq{}, how, S.member(v4, 0n), S.word(8n)), S.binary(S.Eq{}, how, S.member(v4, 0n), S.word(9n))), S.binary(S.Eq{}, how, S.member(v4, 0n), S.word(13n))), S.bind(S.member(v4, 4n), +v5 => S.bind(loop0_2(S.visits(S.member(v0, 4n)), how, v0, v1, v2, v3, v4, v5), +v6 => S.bind(S.first(v6), +v2 => S.bind(S.second(v6), +v5 => loop0_0(n, how, v0, v1, v2, v3))))), loop0_0(n, how, v0, v1, v2, v3)))))), S.bit(False{}))

def scans(+how: S.Policy, +v0: S.Value, +v1: S.Value) -> S.Value:
  S.seq(v0, S.seq(v1, S.bind(S.apply(~S.push_row, S.table(Nil{}), S.apply(~S.row_cell, v1, S.Good{S.PendingRow{Nil{}}})), +v2 => S.bind(S.word(0n), +v3 => loop0_0(S.visits(S.member(v0, 5n)), how, v0, v1, v2, v3)))))

# What the function does with the answer of the loop.
def settled(+how: S.Policy, +r: S.Value, +x: S.Value, +z: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},how,x,S.word(0n)),S.bit(False{}),
    S.choose(S.binary(S.SignedLt{},how,x,S.length(S.member(r,21n))),
      S.bind(S.binary(S.BitAnd{64n},how,S.apply(~S.column,S.member(r,21n),S.apply(~S.pair,x,S.word(0n))),S.word(3n)),+v =>
        S.choose(S.binary(S.Ne{},how,v,S.word(0n)),S.binary(S.Eq{},how,v,S.word(2n)),z)),z))

def ends(+how: S.Policy, +v0: S.Value, +v1: S.Value) -> S.Value:
  S.seq(v0, S.seq(v1, settled(how, v0, v1, scans(how, v0, v1))))

# The source is equal to the model.
# The parts of an expression.
def then(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,_,x}: x
    case G.If{_,x,_}: x
    case G.Expanded{G.Block{x}}: x
    case G.Block{x}: x
    case G.LimitedRows{_,_,x}: x
    case _: G.Abort{}

def else(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,_,x}: x
    case _: G.Abort{}

def given(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,x,_}: x
    case _: G.Abort{}

def asks(e: G.Expr) -> G.Expr:
  match e:
    case G.If{x,_,_}: x
    case _: G.Abort{}

def down(n: Nat, e: G.Expr) -> G.Expr:
  match n:
    case 0n: e
    case 1n+k: down(k,then(e))

def under(c: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.bind(c,f) == S.bind(c,g) : S.Value}:
  match c:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def branch(+c: S.Value, +a: S.Value, +b: S.Value, +x: S.Value, +y: S.Value, one: {a == x : S.Value}, two: {b == y : S.Value}) ->
  {S.choose(c,a,b) == S.choose(c,x,y) : S.Value}:
  %one : {S.choose(c,a,b) == S.choose(c,_,y) : S.Value}
  %two : {S.choose(c,a,b) == S.choose(c,a,_) : S.Value}
  {==}

# Two equal programs run alike. The programs are parameters here, so that a
# check does not have to run them to compare them.
def alike(+how: S.Policy, +a: G.Expr, +b: G.Expr, +m: G.Env, +v: S.Value, same: {a == b : G.Expr}, ok: {G.execute(b,m,how) == v : S.Value}) -> {G.execute(a,m,how) == v : S.Value}:
  %Equal.sym(G.Expr,a,b,same) : {G.execute(_,m,how) == v : S.Value}
  ok

def raw() -> G.Expr:
  down(8n,C.body2())

def sizes(+rec: S.Atom) -> G.Env:
  G.Bind{6n,S.Good{rec},G.EmptyEnv{}}

def test() -> G.Expr:
  else(then(then(then(raw()))))

# The three loops over tables inside one round of the first loop.
def seek() -> G.Expr:
  down(8n,given(then(then(test()))))

def walk() -> G.Expr:
  down(7n,given(then(then(else(test())))))

def scan() -> G.Expr:
  down(10n,given(then(then(then(walk())))))

def base(+r: S.Value, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, e: G.Env) -> G.Env:
  G.Bind{9n,S.Good{at},G.Bind{8n,S.Good{xs},G.Bind{7n,S.Good{ty},G.Bind{6n,r,e}}}}

def next(+how: S.Policy, +i: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},how,i,S.word(1n))

def strict1(+how: S.Policy, +n: Nat, +r: S.Value, +ty: S.Value, +xs: S.Value, +at: S.Value, +t: S.Value, +b: S.Value, i: S.Value) ->
  {S.seq(i,loop0_1(n, how,r,ty,xs,at,t,b,i)) == loop0_1(n, how,r,ty,xs,at,t,b,i) : S.Value}:
  match n i:
    case _ S.Good{+a}: {==}
    case 0n S.Fault{}: {==}
    case 1n+k S.Fault{}: {==}

def round1(+how: S.Policy, +xs: S.Value, +t: S.Value, +b: S.Value, +i: S.Value, +x: S.Value, +y: S.Value) -> S.Value:
  +v = S.apply(~S.column,xs,S.apply(~S.pair,i,S.word(0n)))
  S.choose(S.binary(S.Lt{},how,i,S.length(xs)),S.seq(v,S.choose(S.binary(S.Eq{},how,v,S.member(t,1n)),x,y)),b)

def env1(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +b: S.Atom, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{12n,i,G.Bind{11n,S.Good{b},G.Bind{10n,S.Good{t},base(S.Good{rec},ty,xs,at,e)}}}

def loop1(+how: S.Policy, k: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +b: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,seek()),env1(rec,ty,xs,at,t,b,i,e),how) ==
   loop0_1(k, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{b},i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +r : S.Value = S.Good{rec}
      +j = next(how, i)
      +f : G.Env = G.Bind{13n,S.apply(~S.column,S.Good{xs},S.apply(~S.pair,i,S.word(0n))),env1(rec,ty,xs,at,t,b,i,e)}
      +g : G.Env = G.Bind{11n,S.bit(True{}),f}
      +left = G.execute(G.descend(1n+n,0n,seek()),env1(rec,ty,xs,at,t,b,i,e),how)
      +x = loop0_1(n, how,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.bit(True{}),j)
      +y = loop0_1(n, how,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{b},j)
      %strict1(how, n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.bit(True{}),j) : {left == round1(how, S.Good{xs},S.Good{t},S.Good{b},i,_,y) : S.Value}
      %strict1(how, n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{b},j) : {left == round1(how, S.Good{xs},S.Good{t},S.Good{b},i,S.seq(j,x),_) : S.Value}
      %loop1(how, n,rec,ty,xs,at,t,S.Bit{True{}},j,g) : {left == round1(how, S.Good{xs},S.Good{t},S.Good{b},i,S.seq(j,_),S.seq(j,y)) : S.Value}
      %loop1(how, n,rec,ty,xs,at,t,b,j,f) :
        {left == round1(how, S.Good{xs},S.Good{t},S.Good{b},i,S.seq(j,G.execute(G.descend(n,0n,seek()),env1(rec,ty,xs,at,t,S.Bit{True{}},j,g),how)),S.seq(j,_)) : S.Value}
      {==}

def strict3(+how: S.Policy, +n: Nat, +r: S.Value, +ty: S.Value, +xs: S.Value, +at: S.Value, +t: S.Value, +j: S.Value, +c: S.Value, +b: S.Value, i: S.Value) ->
  {S.seq(i,loop0_3(n, how,r,ty,xs,at,t,j,c,b,i)) == loop0_3(n, how,r,ty,xs,at,t,j,c,b,i) : S.Value}:
  match n i:
    case _ S.Good{+a}: {==}
    case 0n S.Fault{}: {==}
    case 1n+k S.Fault{}: {==}

def round3(+how: S.Policy, +xs: S.Value, +c: S.Value, +b: S.Value, +i: S.Value, +x: S.Value, +y: S.Value) -> S.Value:
  +v = S.apply(~S.column,xs,S.apply(~S.pair,i,S.word(0n)))
  S.choose(S.binary(S.Lt{},how,i,S.length(xs)),S.seq(v,S.choose(S.binary(S.Eq{},how,v,S.widen32(c)),x,y)),b)

def env3(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{18n,i,G.Bind{17n,S.Good{b},G.Bind{16n,S.Good{c},G.Bind{15n,S.Good{j},G.Bind{10n,S.Good{t},base(S.Good{rec},ty,xs,at,e)}}}}}

def loop3(+how: S.Policy, k: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,scan()),env3(rec,ty,xs,at,t,j,c,b,i,e),how) ==
   loop0_3(k, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +r : S.Value = S.Good{rec}
      +o = next(how, i)
      +f : G.Env = G.Bind{19n,S.apply(~S.column,S.Good{xs},S.apply(~S.pair,i,S.word(0n))),env3(rec,ty,xs,at,t,j,c,b,i,e)}
      +g : G.Env = G.Bind{17n,S.bit(True{}),f}
      +left = G.execute(G.descend(1n+n,0n,scan()),env3(rec,ty,xs,at,t,j,c,b,i,e),how)
      +x = loop0_3(n, how,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.bit(True{}),o)
      +y = loop0_3(n, how,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},o)
      %strict3(how, n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.bit(True{}),o) : {left == round3(how, S.Good{xs},S.Good{c},S.Good{b},i,_,y) : S.Value}
      %strict3(how, n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},o) : {left == round3(how, S.Good{xs},S.Good{c},S.Good{b},i,S.seq(o,x),_) : S.Value}
      %loop3(how, n,rec,ty,xs,at,t,j,c,S.Bit{True{}},o,g) : {left == round3(how, S.Good{xs},S.Good{c},S.Good{b},i,S.seq(o,_),S.seq(o,y)) : S.Value}
      %loop3(how, n,rec,ty,xs,at,t,j,c,b,o,f) :
        {left == round3(how, S.Good{xs},S.Good{c},S.Good{b},i,S.seq(o,G.execute(G.descend(n,0n,scan()),env3(rec,ty,xs,at,t,j,c,S.Bit{True{}},o,g),how)),S.seq(o,_)) : S.Value}
      {==}

# The loop over the fields, cut at each of its bindings.
def run(+how: S.Policy, e: G.Expr, child: G.Expr, m: G.Env) -> S.Value:
  G.execute(G.plug(e,0n,child),m,how)

def walks(+rec: S.Atom) -> G.Expr:
  G.unfold(16n,False{},walk(),sizes(rec))

def env2(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Value, e: G.Env) -> G.Env:
  G.Bind{15n,j,G.Bind{10n,S.Good{t},base(S.Good{rec},ty,xs,at,e)}}

def link(+rec: S.Atom, +j: S.Atom) -> S.Value:
  S.widen32(S.apply(~S.column,S.member(S.Good{rec},4n),S.apply(~S.pair,S.Good{j},S.word(6n))))

def onward(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Value, +at: S.Atom, +t: S.Atom, +j: S.Atom) -> S.Value:
  S.bind(link(rec,j),+j => loop0_2(n, how,S.Good{rec},S.Good{ty},xs,S.Good{at},S.Good{t},j))

def decide(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Value) -> S.Value:
  S.choose(S.invert(b),S.bind(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.widen32(S.Good{c}),S.Good{S.PendingRow{Nil{}}})),+w => onward(how, n,rec,ty,w,at,t,j)),
    onward(how, n,rec,ty,S.Good{xs},at,t,j))

def asked(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Value) -> S.Value:
  S.bind(loop0_3(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},b,S.word(0n)),+v => S.bind(v,+v => decide(how, n,rec,ty,xs,at,t,j,c,v)))

# The first bindings of an inner loop repeat the names around it.
def renames(names: List<&2,Nat>, e: G.Expr) -> G.Expr:
  match names:
    case Nil{}: e
    case +x <> rest: G.Let{x,G.Name{x},renames(rest,e)}

def answer() -> G.Expr:
  down(5n,walk())

def ask(e: G.Expr) -> G.Expr:
  G.Let{20n,renames([6n,7n,8n,9n,10n,15n,16n,17n],G.Let{18n,G.Integer{0n},G.Expanded{e}}),down(4n,walk())}

def Again(+how: S.Policy, +d: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +at: S.Atom, +t: S.Atom, +xs: S.Atom, +j: S.Value, +e: G.Env) -> Type:
  {G.execute(d,env2(rec,ty,xs,at,t,j,e),how) ==
   loop0_2(n, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},j) : S.Value}

def seen(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, e: G.Env) -> G.Env:
  G.Bind{17n,S.Good{b},G.Bind{16n,S.Good{c},env2(rec,ty,xs,at,t,S.Good{j},e)}}

# After a search: a push or none, and the next field.
def decides(+how: S.Policy, +d: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +v: S.Atom, +w: S.Atom, +e: G.Env,
             one: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(how, d,n,rec,ty,at,t,xs,S.Good{j},e),
             two: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(how, d,n,rec,ty,at,t,xs,S.Good{j},e)) ->
  {run(how, answer(),d,G.Bind{17n,S.Good{w},G.Bind{20n,S.Good{v},seen(rec,ty,xs,at,t,j,c,b,e)}}) == decide(how, n,rec,ty,xs,at,t,j,c,S.Good{w}) : S.Value}:
  +m : G.Env = G.Bind{17n,S.Good{w},G.Bind{20n,S.Good{v},seen(rec,ty,xs,at,t,j,c,b,e)}}
  +x = answer()
  branch(S.invert(S.Good{w}),run(how, then(x),d,m),run(how, else(x),d,m),
    S.bind(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.widen32(S.Good{c}),S.Good{S.PendingRow{Nil{}}})),+w => onward(how, n,rec,ty,w,at,t,j)),
    onward(how, n,rec,ty,S.Good{xs},at,t,j),
    under(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.widen32(S.Good{c}),S.Good{S.PendingRow{Nil{}}})),
      +p => run(how, then(then(x)),d,G.Bind{8n,p,m}),+w => onward(how, n,rec,ty,w,at,t,j),
      +p => under(link(rec,j),+q => run(how, then(then(then(x))),d,G.Bind{15n,q,G.Bind{8n,S.Good{p},m}}),
        +j => loop0_2(n, how,S.Good{rec},S.Good{ty},S.Good{p},S.Good{at},S.Good{t},j),
        +q => two(p,q,G.Bind{15n,S.Good{q},G.Bind{8n,S.Good{p},m}}))),
    under(link(rec,j),+q => run(how, then(else(x)),d,G.Bind{15n,q,m}),+j => loop0_2(n, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},j),
      +q => one(xs,q,G.Bind{15n,S.Good{q},m})))

def looked(+how: S.Policy, +d: G.Expr, +f: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +e: G.Env,
             same: {G.execute(f,env3(rec,ty,xs,at,t,j,c,b,S.word(0n),seen(rec,ty,xs,at,t,j,c,b,e)),how) ==
               loop0_3(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},S.word(0n)) : S.Value},
             one: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(how, d,n,rec,ty,at,t,xs,S.Good{j},e),
             two: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(how, d,n,rec,ty,at,t,xs,S.Good{j},e)) ->
  {run(how, ask(f),d,seen(rec,ty,xs,at,t,j,c,b,e)) == asked(how, n,rec,ty,xs,at,t,j,c,S.Good{b}) : S.Value}:
  +m = seen(rec,ty,xs,at,t,j,c,b,e)
  +x = ask(f)
  %same : {run(how, x,d,m) == S.bind(_,+v => S.bind(v,+v => decide(how, n,rec,ty,xs,at,t,j,c,v))) : S.Value}
  under(G.execute(f,env3(rec,ty,xs,at,t,j,c,b,S.word(0n),m),how),
    +v => run(how, then(x),d,G.Bind{20n,v,m}),+v => S.bind(v,+v => decide(how, n,rec,ty,xs,at,t,j,c,v)),
    +v => decides(how, d,n,rec,ty,xs,at,t,j,c,b,v,v,e,one,two))

# One round of the loop over the fields.
def field(e: G.Expr) -> G.Expr:
  G.If{asks(walk()),G.Let{16n,given(then(walk())),G.Let{17n,given(down(2n,walk())),ask(e)}},else(walk())}

def chosen(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Value, +b: S.Value) -> S.Value:
  S.bind(loop0_3(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},c,b,S.word(0n)),+v => S.bind(v,+v =>
    S.choose(S.invert(v),S.bind(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.widen32(c),S.Good{S.PendingRow{Nil{}}})),+w => onward(how, n,rec,ty,w,at,t,j)),
      onward(how, n,rec,ty,S.Good{xs},at,t,j))))

def Looks(+how: S.Policy, +f: G.Expr, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +m: G.Env) -> Type:
  {G.execute(f,env3(rec,ty,xs,at,t,j,c,b,S.word(0n),m),how) ==
   loop0_3(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},S.word(0n)) : S.Value}

def level2(+how: S.Policy, +d: G.Expr, +f: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +e: G.Env,
           look: @+c: S.Atom -> @+b: S.Atom -> @+m: G.Env -> Looks(how, f,rec,ty,xs,at,t,j,c,b,m),
           one: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(how, d,n,rec,ty,at,t,xs,S.Good{j},e),
           two: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(how, d,n,rec,ty,at,t,xs,S.Good{j},e)) ->
  {run(how, field(f),d,env2(rec,ty,xs,at,t,S.Good{j},e)) == loop0_2(1n+n, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j}) : S.Value}:
  +m = env2(rec,ty,xs,at,t,S.Good{j},e)
  +x = then(field(f))
  +c = S.apply(~S.column,S.member(S.Good{rec},4n),S.apply(~S.pair,S.Good{j},S.word(10n)))
  branch(S.binary(S.SignedGe{},how,S.Good{j},S.word(0n)),run(how, x,d,m),S.Good{S.Pair{xs,j}},
    S.bind(c,+c => S.bind(S.binary(S.SignedLt32{},how,c,S.word(0n)),+b => chosen(how, n,rec,ty,xs,at,t,j,c,b))),S.Good{S.Pair{xs,j}},
    under(c,+c => run(how, then(x),d,G.Bind{16n,c,m}),+c => S.bind(S.binary(S.SignedLt32{},how,c,S.word(0n)),+b => chosen(how, n,rec,ty,xs,at,t,j,c,b)),
      +c => under(S.binary(S.SignedLt32{},how,S.Good{c},S.word(0n)),+b => run(how, ask(f),d,G.Bind{17n,b,G.Bind{16n,S.Good{c},m}}),
        +b => chosen(how, n,rec,ty,xs,at,t,j,S.Good{c},b),
        +b => looked(how, d,f,n,rec,ty,xs,at,t,j,c,b,e,look(c,b,seen(rec,ty,xs,at,t,j,c,b,e)),one,two))),
    {==})

def codes2(+n: Nat, +rec: S.Atom) -> {G.descend(1n+n,0n,walks(rec)) == G.Block{G.plug(field(G.descend(S.visits(S.member(S.Good{rec},5n)),0n,scan())),0n,G.descend(n,0n,walks(rec)))} : G.Expr}:
  {==}

def loop2(+how: S.Policy, k: Nat, +rec: S.Atom, +ty: S.Atom, +at: S.Atom, +t: S.Atom, +xs: S.Atom, j: S.Value, +e: G.Env) ->
  Again(how, G.descend(k,0n,walks(rec)),k,rec,ty,at,t,xs,j,e):
  match k j:
    case 0n +j: {==}
    case 1n+ +n S.Fault{}: {==}
    case 1n+ +n S.Good{+j}:
      +d = G.descend(n,0n,walks(rec))
      +h = S.visits(S.member(S.Good{rec},5n))
      +f = G.descend(h,0n,scan())
      alike(how, G.descend(1n+n,0n,walks(rec)),G.Block{G.plug(field(f),0n,d)},env2(rec,ty,xs,at,t,S.Good{j},e),
        loop0_2(1n+n, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j}),codes2(n,rec),
        level2(how, d,f,n,rec,ty,xs,at,t,j,e,+c => +b => +m => loop3(how, h,rec,ty,xs,at,t,j,c,b,S.word(0n),m),
          +ys => +q => +f => loop2(how, n,rec,ty,at,t,ys,S.Good{q},f),+ys => +q => +f => loop2(how, n,rec,ty,at,t,ys,S.Good{q},f)))

# The loop over the list, cut in the same way.
def Round(+how: S.Policy, +d: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +e: G.Env) -> Type:
  {G.execute(d,base(S.Good{rec},ty,xs,at,e),how) == loop0_0(n, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at}) : S.Value}

def held(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, e: G.Env) -> G.Env:
  G.Bind{9n,S.Good{a},G.Bind{10n,S.Good{t},base(S.Good{rec},ty,xs,i,e)}}

def rest(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Value, +a: S.Value) -> S.Value:
  loop0_0(n, how,S.Good{rec},S.Good{ty},xs,a)

def grown(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value, +w: S.Value) -> S.Value:
  S.choose(S.invert(w),S.bind(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.member(t,1n),S.Good{S.PendingRow{Nil{}}})),+p => rest(how, n,rec,ty,p,a)),
    rest(how, n,rec,ty,S.Good{xs},a))

def array(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value) -> S.Value:
  S.bind(loop0_1(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{ty},S.Good{xs},a,t,S.bit(False{}),S.word(0n)),+v => S.bind(v,+w => grown(how, n,rec,ty,xs,t,a,w)))

def parts(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +a: S.Value, v: S.Value) -> S.Value:
  S.bind(v,+v => S.bind(S.first(v),+p => S.bind(S.second(v),+q => rest(how, n,rec,ty,p,a))))

def product(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value) -> S.Value:
  S.bind(S.member(t,4n),+j => parts(how, n,rec,ty,a,loop0_2(S.visits(S.member(S.Good{rec},4n)), how,S.Good{rec},S.Good{ty},S.Good{xs},a,t,j)))

def push() -> G.Expr:
  down(4n,test())

def pushes(+how: S.Policy, +d: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, +v: S.Atom, +w: S.Atom, +e: G.Env,
           one: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e), two: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e)) ->
  {run(how, push(),d,G.Bind{11n,S.Good{w},G.Bind{14n,S.Good{v},G.Bind{11n,S.bit(False{}),held(rec,ty,xs,i,t,a,e)}}}) == grown(how, n,rec,ty,xs,S.Good{t},S.Good{a},S.Good{w}) : S.Value}:
  +m : G.Env = G.Bind{11n,S.Good{w},G.Bind{14n,S.Good{v},G.Bind{11n,S.bit(False{}),held(rec,ty,xs,i,t,a,e)}}}
  +x = push()
  +c = S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.member(S.Good{t},1n),S.Good{S.PendingRow{Nil{}}}))
  branch(S.invert(S.Good{w}),run(how, then(x),d,m),run(how, else(x),d,m),S.bind(c,+p => rest(how, n,rec,ty,p,S.Good{a})),rest(how, n,rec,ty,S.Good{xs},S.Good{a}),
    under(c,+p => run(how, then(then(x)),d,G.Bind{8n,p,m}),+p => rest(how, n,rec,ty,p,S.Good{a}),+p => two(p,G.Bind{8n,S.Good{p},m})),
    one(xs,m))

def element(e: G.Expr) -> G.Expr:
  G.Let{14n,renames([6n,7n,8n,9n,10n,11n],G.Let{12n,G.Integer{0n},e}),down(3n,test())}

def arrays(+how: S.Policy, +d: G.Expr, +f: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, +e: G.Env,
           same: {G.execute(f,env1(rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),G.Bind{11n,S.bit(False{}),held(rec,ty,xs,i,t,a,e)}),how) ==
             loop0_1(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{a},S.Good{t},S.bit(False{}),S.word(0n)) : S.Value},
           one: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e), two: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e)) ->
  {run(how, G.Let{11n,G.Boolean{False{}},element(G.Expanded{f})},d,held(rec,ty,xs,i,t,a,e)) == array(how, n,rec,ty,xs,S.Good{t},S.Good{a}) : S.Value}:
  +m : G.Env = G.Bind{11n,S.bit(False{}),held(rec,ty,xs,i,t,a,e)}
  +x = element(G.Expanded{f})
  %same : {run(how, x,d,m) == S.bind(_,+v => S.bind(v,+w => grown(how, n,rec,ty,xs,S.Good{t},S.Good{a},w))) : S.Value}
  under(G.execute(f,env1(rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),m),how),
    +v => run(how, then(x),d,G.Bind{14n,v,m}),+v => S.bind(v,+w => grown(how, n,rec,ty,xs,S.Good{t},S.Good{a},w)),+v => pushes(how, d,n,rec,ty,xs,i,t,a,v,v,e,one,two))

def member(e: G.Expr) -> G.Expr:
  G.Let{21n,renames([6n,7n,8n,9n,10n,15n],e),down(3n,else(test()))}

def products(+how: S.Policy, +d: G.Expr, +f: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, +j: S.Atom, +e: G.Env,
             same: Again(how, f,S.visits(S.member(S.Good{rec},4n)),rec,ty,a,t,xs,S.Good{j},G.Bind{15n,S.Good{j},held(rec,ty,xs,i,t,a,e)}),
             one: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e)) ->
  {run(how, member(G.Expanded{f}),d,G.Bind{15n,S.Good{j},held(rec,ty,xs,i,t,a,e)}) ==
   parts(how, n,rec,ty,S.Good{a},loop0_2(S.visits(S.member(S.Good{rec},4n)), how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{a},S.Good{t},S.Good{j})) : S.Value}:
  +m : G.Env = G.Bind{15n,S.Good{j},held(rec,ty,xs,i,t,a,e)}
  +x = member(G.Expanded{f})
  %same : {run(how, x,d,m) == parts(how, n,rec,ty,S.Good{a},_) : S.Value}
  under(G.execute(f,env2(rec,ty,xs,a,t,S.Good{j},m),how),
    +v => run(how, then(x),d,G.Bind{21n,v,m}),+v => S.bind(S.first(v),+p => S.bind(S.second(v),+q => rest(how, n,rec,ty,p,S.Good{a}))),
    +v => under(S.first(S.Good{v}),+p => run(how, then(then(x)),d,G.Bind{8n,p,G.Bind{21n,S.Good{v},m}}),+p => S.bind(S.second(S.Good{v}),+q => rest(how, n,rec,ty,p,S.Good{a})),
      +p => under(S.second(S.Good{v}),+q => run(how, then(then(then(x))),d,G.Bind{15n,q,G.Bind{8n,S.Good{p},G.Bind{21n,S.Good{v},m}}}),+q => rest(how, n,rec,ty,S.Good{p},S.Good{a}),
        +q => one(p,G.Bind{15n,S.Good{q},G.Bind{8n,S.Good{p},G.Bind{21n,S.Good{v},m}}}))))

def kind(+how: S.Policy, +t: S.Value, n: Nat) -> S.Value:
  S.binary(S.Eq{},how,S.member(t,0n),S.word(n))

def slices(+how: S.Policy, +t: S.Value) -> S.Value:
  S.binary(S.Or{},how,kind(how, t,6n),S.binary(S.And{},how,kind(how, t,7n),S.binary(S.SignedLt{},how,S.member(t,11n),S.word(0n))))

def fixed(+how: S.Policy, +t: S.Value) -> S.Value:
  S.binary(S.And{},how,kind(how, t,5n),S.binary(S.SignedGe{},how,S.member(t,1n),S.word(0n)))

def others(+how: S.Policy, +t: S.Value) -> S.Value:
  S.binary(S.Or{},how,S.binary(S.Or{},how,kind(how, t,8n),kind(how, t,9n)),kind(how, t,13n))

def lower(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value) -> S.Value:
  S.choose(others(how, t),product(how, n,rec,ty,xs,t,a),rest(how, n,rec,ty,S.Good{xs},a))

def visit(+how: S.Policy, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value) -> S.Value:
  S.choose(slices(how, t),S.bit(True{}),S.choose(fixed(how, t),array(how, n,rec,ty,xs,t,a),lower(how, n,rec,ty,xs,t,a)))

def low(e: G.Expr) -> G.Expr:
  G.If{asks(else(test())),G.Let{15n,given(then(else(test()))),member(e)},else(else(test()))}

def kinds(e: G.Expr, f: G.Expr) -> G.Expr:
  G.If{asks(down(3n,raw())),then(down(3n,raw())),G.If{asks(test()),G.Let{11n,G.Boolean{False{}},element(e)},low(f)}}

def visits(+how: S.Policy, +d: G.Expr, +f: G.Expr, +g: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, +e: G.Env,
           seeks: @+m: G.Env -> {G.execute(f,env1(rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),m),how) ==
             loop0_1(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{a},S.Good{t},S.bit(False{}),S.word(0n)) : S.Value},
           walk: @+j: S.Atom -> @+m: G.Env -> Again(how, g,S.visits(S.member(S.Good{rec},4n)),rec,ty,a,t,xs,S.Good{j},m),
           one: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e), two: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e),
           three: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e), four: @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e)) ->
  {run(how, kinds(G.Expanded{f},G.Expanded{g}),d,held(rec,ty,xs,i,t,a,e)) == visit(how, n,rec,ty,xs,S.Good{t},S.Good{a}) : S.Value}:
  +m = held(rec,ty,xs,i,t,a,e)
  +u : S.Value = S.Good{t}
  +z : S.Value = S.Good{a}
  branch(slices(how, u),S.bit(True{}),run(how, else(kinds(G.Expanded{f},G.Expanded{g})),d,m),S.bit(True{}),S.choose(fixed(how, u),array(how, n,rec,ty,xs,u,z),lower(how, n,rec,ty,xs,u,z)),{==},
    branch(fixed(how, u),run(how, G.Let{11n,G.Boolean{False{}},element(G.Expanded{f})},d,m),run(how, low(G.Expanded{g}),d,m),array(how, n,rec,ty,xs,u,z),lower(how, n,rec,ty,xs,u,z),
      arrays(how, d,f,n,rec,ty,xs,i,t,a,e,seeks(G.Bind{11n,S.bit(False{}),m}),one,two),
      branch(others(how, u),run(how, then(low(G.Expanded{g})),d,m),run(how, else(low(G.Expanded{g})),d,m),product(how, n,rec,ty,xs,u,z),rest(how, n,rec,ty,S.Good{xs},z),
        under(S.member(u,4n),+j => run(how, member(G.Expanded{g}),d,G.Bind{15n,j,m}),+j => parts(how, n,rec,ty,z,loop0_2(S.visits(S.member(S.Good{rec},4n)), how,S.Good{rec},S.Good{ty},S.Good{xs},z,u,j)),
          +j => products(how, d,g,n,rec,ty,xs,i,t,a,j,e,walk(j,G.Bind{15n,S.Good{j},m}),three)),
        four(xs,m))))

def whole(e: G.Expr, f: G.Expr) -> G.Expr:
  G.If{asks(raw()),G.Let{10n,given(then(raw())),G.Let{9n,given(down(2n,raw())),kinds(e,f)}},else(raw())}

def level0(+how: S.Policy, +d: G.Expr, +f: G.Expr, +g: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +e: G.Env,
           seeks: @+a: S.Atom -> @+t: S.Atom -> @+m: G.Env -> {G.execute(f,env1(rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),m),how) ==
             loop0_1(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{a},S.Good{t},S.bit(False{}),S.word(0n)) : S.Value},
           walk: @+a: S.Atom -> @+t: S.Atom -> @+j: S.Atom -> @+m: G.Env -> Again(how, g,S.visits(S.member(S.Good{rec},4n)),rec,ty,a,t,xs,S.Good{j},m),
           one: @+a: S.Atom -> @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e), two: @+a: S.Atom -> @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e),
           three: @+a: S.Atom -> @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e), four: @+a: S.Atom -> @+xs: S.Atom -> @+e: G.Env -> Round(how, d,n,rec,ty,xs,a,e)) ->
  {run(how, whole(G.Expanded{f},G.Expanded{g}),d,base(S.Good{rec},ty,xs,i,e)) == loop0_0(1n+n, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{i}) : S.Value}:
  +m = base(S.Good{rec},ty,xs,i,e)
  +x = then(whole(G.Expanded{f},G.Expanded{g}))
  +c = S.apply(~S.index,S.member(S.Good{rec},5n),S.apply(~S.column,S.Good{xs},S.apply(~S.pair,S.Good{i},S.word(0n))))
  branch(S.binary(S.SignedLt{},how,S.Good{i},S.length(S.Good{xs})),run(how, x,d,m),S.bit(False{}),
    S.bind(c,+t => S.bind(next(how, S.Good{i}),+a => visit(how, n,rec,ty,xs,t,a))),S.bit(False{}),
    under(c,+t => run(how, then(x),d,G.Bind{10n,t,m}),+t => S.bind(next(how, S.Good{i}),+a => visit(how, n,rec,ty,xs,t,a)),
      +t => under(next(how, S.Good{i}),+a => run(how, kinds(G.Expanded{f},G.Expanded{g}),d,G.Bind{9n,a,G.Bind{10n,S.Good{t},m}}),+a => visit(how, n,rec,ty,xs,S.Good{t},a),
        +a => visits(how, d,f,g,n,rec,ty,xs,i,t,a,e,seeks(a,t),walk(a,t),one(a),two(a),three(a),four(a)))),
    {==})

def seeks(+rec: S.Atom) -> G.Expr:
  G.descend(S.visits(S.member(S.Good{rec},5n)),0n,seek())

def steps(+rec: S.Atom) -> G.Expr:
  G.descend(S.visits(S.member(S.Good{rec},4n)),0n,walks(rec))

def mains(+rec: S.Atom) -> G.Expr:
  whole(G.Expanded{seeks(rec)},G.Expanded{steps(rec)})

# What the names hold where a loop starts. All but the record are parameters,
# as only the record gives a loop its limit.
def outer(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +e: G.Env) -> G.Env:
  G.Bind{9n,i,G.Bind{8n,xs,G.Bind{7n,x,G.Bind{6n,S.Good{rec},e}}}}

def there(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +e: G.Env) -> G.Env:
  G.Bind{9n,a,G.Bind{10n,v,outer(rec,x,xs,i,e)}}

def before(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +e: G.Env) -> G.Env:
  G.Bind{12n,S.word(0n),G.Bind{11n,S.bit(False{}),G.Bind{10n,v,outer(rec,x,xs,a,G.Bind{11n,S.bit(False{}),there(rec,x,xs,i,v,a,e)})}}}

def beside(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +w: S.Value, +e: G.Env) -> G.Env:
  G.Bind{15n,w,G.Bind{10n,v,outer(rec,x,xs,a,G.Bind{15n,w,there(rec,x,xs,i,v,a,e)})}}

def typed(+rec: S.Atom, +xs: S.Value, +i: S.Value) -> S.Value:
  S.apply(~S.index,S.member(S.Good{rec},5n),S.apply(~S.column,xs,S.apply(~S.pair,i,S.word(0n))))

# The step of the index, as the sizing of the loops computes it.
def later(+i: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Modulo{0n},i,S.word(1n))

# The loops inside are parameters here, so that nothing looks into them.
def opened(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +e: G.Env, +a: G.Expr, +b: G.Expr) ->
  {G.unfold(16n,False{},whole(G.LimitedRows{6n,5n,a},G.LimitedRows{6n,4n,b}),outer(rec,x,xs,i,e)) ==
   whole(G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,G.unfold(16n,False{},a,before(rec,x,xs,i,typed(rec,xs,i),later(i),e)))},
     G.Expanded{G.descend(S.visits(S.member(S.Good{rec},4n)),0n,G.unfold(16n,False{},b,beside(rec,x,xs,i,typed(rec,xs,i),later(i),S.member(typed(rec,xs,i),4n),e)))}) : G.Expr}:
  {==}

def written() -> {raw() == whole(G.LimitedRows{6n,5n,seek()},G.LimitedRows{6n,4n,walk()}) : G.Expr}:
  {==}

def first(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +e: G.Env) ->
  {G.unfold(16n,False{},seek(),before(rec,x,xs,i,v,a,e)) == seek() : G.Expr}:
  {==}

def second(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +w: S.Value, +e: G.Env) ->
  {G.unfold(16n,False{},walk(),beside(rec,x,xs,i,v,a,w,e)) == walks(rec) : G.Expr}:
  {==}

def shape(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +e: G.Env) -> {G.unfold(16n,False{},raw(),outer(rec,x,xs,i,e)) == mains(rec) : G.Expr}:
  +m = outer(rec,x,xs,i,e)
  +t = whole(G.LimitedRows{6n,5n,seek()},G.LimitedRows{6n,4n,walk()})
  +v = typed(rec,xs,i)
  +w = S.member(v,4n)
  %Equal.sym(G.Expr,raw(),t,written()) : {G.unfold(16n,False{},_,m) == mains(rec) : G.Expr}
  %first(rec,x,xs,i,v,later(i),e) : {G.unfold(16n,False{},t,m) ==
    whole(G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,_)},G.Expanded{steps(rec)}) : G.Expr}
  %second(rec,x,xs,i,v,later(i),w,e) : {G.unfold(16n,False{},t,m) ==
    whole(G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,G.unfold(16n,False{},seek(),before(rec,x,xs,i,v,later(i),e)))},
      G.Expanded{G.descend(S.visits(S.member(S.Good{rec},4n)),0n,_)}) : G.Expr}
  opened(rec,x,xs,i,e,seek(),walk())

# One round, for any body that equals another one.
def turn(+n: Nat, +b: G.Expr, +c: G.Expr, same: {b == c : G.Expr}) -> {G.descend(1n+n,0n,b) == G.Block{G.plug(c,0n,G.descend(n,0n,b))} : G.Expr}:
  %same : {G.descend(1n+n,0n,b) == G.Block{G.plug(_,0n,G.descend(n,0n,b))} : G.Expr}
  {==}

def loop0(+how: S.Policy, k: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +e: G.Env) -> Round(how, G.descend(k,0n,mains(rec)),k,rec,ty,xs,i,e):
  match k:
    case 0n: {==}
    case 1n+ +n:
      +d = G.descend(n,0n,mains(rec))
      +h = S.visits(S.member(S.Good{rec},5n))
      +l = S.visits(S.member(S.Good{rec},4n))
      +f = G.descend(h,0n,seek())
      +g = G.descend(l,0n,walks(rec))
      alike(how, G.descend(1n+n,0n,mains(rec)),G.Block{G.plug(whole(G.Expanded{f},G.Expanded{g}),0n,d)},base(S.Good{rec},ty,xs,i,e),
        loop0_0(1n+n, how,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{i}),turn(n,mains(rec),whole(G.Expanded{f},G.Expanded{g}),{==}),
        level0(how, d,f,g,n,rec,ty,xs,i,e,+a => +t => +m => loop1(how, h,rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),m),+a => +t => +j => +m => loop2(how, l,rec,ty,a,t,xs,S.Good{j},m),
          +a => +ys => +f => loop0(how, n,rec,ty,ys,a,f),+a => +ys => +f => loop0(how, n,rec,ty,ys,a,f),+a => +ys => +f => loop0(how, n,rec,ty,ys,a,f),+a => +ys => +f => loop0(how, n,rec,ty,ys,a,f)))

# The call of the loop, with the loop as a parameter.
def called(e: G.Expr) -> G.Expr:
  G.Call{2n,G.Let{6n,G.Name{3n},G.Let{7n,G.Name{4n},
    G.Block{G.Let{8n,G.PushRow{G.NoRows{},G.RowCell{G.Name{7n},G.EmptyRow{}}},G.Let{9n,G.Integer{0n},renames([6n,7n,8n,9n],e)}}}}}}

def top(a: G.Expr, b: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{},G.Name{4n},G.Integer{0n}},G.Block{G.Return{G.Boolean{False{}}}},
    G.If{G.Binary{S.SignedLt{},G.Name{4n},G.Length{G.Member{3n,21n}}},
      G.Block{G.Let{5n,G.Binary{S.BitAnd{64n},G.Column{G.Member{3n,21n},G.Pair{G.Name{4n},G.Integer{0n}}},G.Integer{3n}},
        G.If{G.Binary{S.Ne{},G.Name{5n},G.Integer{0n}},G.Block{G.Return{G.Binary{S.Eq{},G.Name{5n},G.Integer{2n}}}},G.Return{called(a)}}}},
      G.Return{called(b)}}}}

def list(+x: S.Atom) -> S.Value:
  S.apply(~S.push_row,S.table(Nil{}),S.apply(~S.row_cell,S.Good{x},S.Good{S.PendingRow{Nil{}}}))

def inputs(+rec: S.Atom, +x: S.Atom) -> G.Env:
  G.Bind{4n,S.Good{x},G.Bind{3n,S.Good{rec},enclosing(S.Good{rec},S.Good{x})}}

def outside(+rec: S.Atom, +x: S.Atom, +e: G.Env) -> G.Env:
  G.Bind{9n,S.word(0n),G.Bind{8n,list(x),G.Bind{7n,S.Good{x},G.Bind{6n,S.Good{rec},e}}}}

def flag(+rec: S.Atom, +x: S.Atom) -> S.Value:
  S.binary(S.BitAnd{64n},S.Modulo{0n},S.apply(~S.column,S.member(S.Good{rec},21n),S.apply(~S.pair,S.Good{x},S.word(0n))),S.word(3n))

def source() -> {C.body1() == top(G.LimitedRows{6n,5n,raw()},G.LimitedRows{6n,5n,raw()}) : G.Expr}:
  {==}

def sized(+rec: S.Atom, +x: S.Atom, +a: G.Expr, +e: G.Env) -> G.Expr:
  G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,G.unfold(16n,False{},a,outer(rec,S.Good{x},list(x),S.word(0n),outside(rec,x,e))))}

def prepared(+rec: S.Atom, +x: S.Atom, +a: G.Expr) ->
  {G.prepare(top(G.LimitedRows{6n,5n,a},G.LimitedRows{6n,5n,a}),inputs(rec,x)) ==
   top(sized(rec,x,a,G.Bind{5n,flag(rec,x),inputs(rec,x)}),sized(rec,x,a,inputs(rec,x))) : G.Expr}:
  {==}

def shaped(+rec: S.Atom, +x: S.Atom, +e: G.Env) -> {sized(rec,x,raw(),e) == G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,mains(rec))} : G.Expr}:
  %shape(rec,S.Good{x},list(x),S.word(0n),outside(rec,x,e)) :
    {sized(rec,x,raw(),e) == G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,_)} : G.Expr}
  {==}

def entered(+how: S.Policy, +d: G.Expr, +rec: S.Atom, +w: Nat, +z: S.Value,
            same: @+e: G.Env -> {G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},e)),how) == z : S.Value},
            also: @+e: G.Env -> {G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},e)),how) == z : S.Value}) ->
  {G.execute(top(G.Expanded{d},G.Expanded{d}),inputs(rec,S.Word{w}),how) == settled(how, S.Good{rec},S.Good{S.Word{w}},z) : S.Value}:
  +m = inputs(rec,S.Word{w})
  +x : S.Value = S.Good{S.Word{w}}
  +h = S.member(S.Good{rec},21n)
  +c = S.binary(S.BitAnd{64n},how,S.apply(~S.column,h,S.apply(~S.pair,x,S.word(0n))),S.word(3n))
  +f = called(G.Expanded{d})
  +g : G.Expr = G.If{G.Binary{S.Ne{},G.Name{5n},G.Integer{0n}},G.Block{G.Return{G.Binary{S.Eq{},G.Name{5n},G.Integer{2n}}}},G.Return{f}}
  branch(S.binary(S.SignedLt{},how,x,S.word(0n)),S.bit(False{}),
    S.choose(S.binary(S.SignedLt{},how,x,S.length(h)),S.bind(c,+v => G.execute(g,G.Bind{5n,v,m},how)),G.execute(f,m,how)),
    S.bit(False{}),
    S.choose(S.binary(S.SignedLt{},how,x,S.length(h)),S.bind(c,+v => S.choose(S.binary(S.Ne{},how,v,S.word(0n)),S.binary(S.Eq{},how,v,S.word(2n)),z)),z),
    {==},
    branch(S.binary(S.SignedLt{},how,x,S.length(h)),S.bind(c,+v => G.execute(g,G.Bind{5n,v,m},how)),G.execute(f,m,how),
      S.bind(c,+v => S.choose(S.binary(S.Ne{},how,v,S.word(0n)),S.binary(S.Eq{},how,v,S.word(2n)),z)),z,
      under(c,+v => G.execute(g,G.Bind{5n,v,m},how),+v => S.choose(S.binary(S.Ne{},how,v,S.word(0n)),S.binary(S.Eq{},how,v,S.word(2n)),z),
        +v => branch(S.binary(S.Ne{},how,S.Good{v},S.word(0n)),S.binary(S.Eq{},how,S.Good{v},S.word(2n)),G.execute(f,G.Bind{5n,S.Good{v},m},how),
          S.binary(S.Eq{},how,S.Good{v},S.word(2n)),z,{==},same(G.Bind{5n,S.Good{v},m}))),
      also(m)))

def looped(+how: S.Policy, +rec: S.Atom, +w: Nat) -> S.Value:
  loop0_0(S.visits(S.member(S.Good{rec},5n)), how,S.Good{rec},S.Good{S.Word{w}},S.Good{S.Table{[[w]]}},S.word(0n))

def ran(+how: S.Policy, +rec: S.Atom, +w: Nat) ->
  {G.execute(G.prepare(C.body1(),inputs(rec,S.Word{w})),inputs(rec,S.Word{w}),how) == settled(how, S.Good{rec},S.Good{S.Word{w}},looped(how, rec,w)) : S.Value}:
  +x : S.Atom = S.Word{w}
  +m = inputs(rec,x)
  +k = S.visits(S.member(S.Good{rec},5n))
  +v = settled(how, S.Good{rec},S.Good{x},looped(how, rec,w))
  +d = G.descend(k,0n,mains(rec))
  +n : G.Env = G.Bind{5n,flag(rec,x),m}
  %Equal.sym(G.Expr,C.body1(),top(G.LimitedRows{6n,5n,raw()},G.LimitedRows{6n,5n,raw()}),source()) : {G.execute(G.prepare(_,m),m,how) == v : S.Value}
  %Equal.sym(G.Expr,G.prepare(top(G.LimitedRows{6n,5n,raw()},G.LimitedRows{6n,5n,raw()}),m),top(sized(rec,x,raw(),n),sized(rec,x,raw(),m)),prepared(rec,x,raw())) :
    {G.execute(_,m,how) == v : S.Value}
  %Equal.sym(G.Expr,sized(rec,x,raw(),n),G.Expanded{d},shaped(rec,x,n)) : {G.execute(top(_,sized(rec,x,raw(),m)),m,how) == v : S.Value}
  %Equal.sym(G.Expr,sized(rec,x,raw(),m),G.Expanded{d},shaped(rec,x,m)) : {G.execute(top(G.Expanded{d},_),m,how) == v : S.Value}
  entered(how, d,rec,w,looped(how, rec,w),+e => loop0(how, k,rec,x,S.Table{[[w]]},S.Word{0n},outside(rec,x,e)),
    +e => loop0(how, k,rec,x,S.Table{[[w]]},S.Word{0n},outside(rec,x,e)))

def program(+how: S.Policy, +e: G.Expr, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.execute(G.prepare(e,inputs(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},S.Word{w})),inputs(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},S.Word{w}),how) ==
   G.eval(e,walk_inputs(tables_in(ps,ts,hs),S.word(w)),how) : S.Value}:
  {==}




def model(+how: S.Policy, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {settled(how, S.Good{S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}},S.Good{S.Word{w}},looped(how, S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},w)) == ends(how, S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank()))),S.Good{S.Word{w}}) : S.Value}:
  {==}

def translated(+how: S.Policy, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {ends(how, S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank()))),S.Good{S.Word{w}}) == G.eval(C.body1(),walk_inputs(tables_in(ps,ts,hs),S.word(w)),how) : S.Value}:
  +rec : S.Atom = S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}
  +f = ends(how, S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank()))),S.Good{S.Word{w}})
  %program(how, C.body1(),ps,ts,hs,w) : {f == _ : S.Value}
  %model(how, ps,ts,hs,w) : {_ == G.execute(G.prepare(C.body1(),inputs(rec,S.Word{w})),inputs(rec,S.Word{w}),how) : S.Value}
  %ran(how, rec,w) : {_ == G.execute(G.prepare(C.body1(),inputs(rec,S.Word{w})),inputs(rec,S.Word{w}),how) : S.Value}
  {==}
def aggregate_type(+kind: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.Eq{},S.Exact{},kind,S.word(5n)),S.binary(S.Eq{},S.Exact{},kind,S.word(8n))),
    S.binary(S.Eq{},S.Exact{},kind,S.word(9n))),S.binary(S.Eq{},S.Exact{},kind,S.word(13n)))

def holding(+neg: Bool, +inside: Bool, +row: List<&2,Nat>, +called: S.Value) -> S.Value:
  S.choose(S.bit(neg),S.bit(False{}),S.bind(S.within(inside,S.Good{S.Row{row}}),+t =>
    S.choose(S.binary(S.Eq{},S.Exact{},S.member(t,0n),S.word(6n)),S.bit(True{}),
    S.choose(S.binary(S.Eq{},S.Exact{},S.member(t,0n),S.word(7n)),
      S.binary(S.SignedLt{},S.Exact{},S.member(t,11n),S.word(0n)),
    S.choose(aggregate_type(S.member(t,0n)),called,S.bit(False{}))))))

def dispatch(+ts: List<&2,List<&2,Nat>>, +w: Nat, +v: S.Value) -> S.Value:
  holding(Cmp.is_lt(Z.compare(w,0n)),Nat.is_lt(w,S.rows(ts)),S.row_at(ts,w),v)

def question(+r: S.Value, +w: S.Value) -> G.Env:
  G.Bind{1n,w,G.Bind{0n,r,G.EmptyEnv{}}}

def prefix(other: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Block{G.Return{G.Boolean{False{}}}},
    G.Let{2n, G.Index{G.Member{0n, 5n}, G.Name{1n}},
    G.If{G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{0n, 6n}}, G.Block{G.Return{G.Boolean{True{}}}},
    G.If{G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{1n, 7n}}, G.Block{G.Return{G.Binary{S.SignedLt{}, G.Member{2n, 11n}, G.Integer{0n}}}},
    G.If{G.Binary{S.Or{}, G.Binary{S.Or{}, G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{2n, 5n}}, G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{3n, 8n}}}, G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{4n, 9n}}}, G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{5n, 13n}}}, G.Block{G.Return{G.Call{1n, G.Let{3n, G.Name{0n}, G.Let{4n, G.Name{1n}, other}}}}},
    G.Return{G.Boolean{False{}}}}}}}}}

def nested_scans(+a: G.Expr) -> G.Expr:
  top(G.LimitedRows{6n,5n,a},G.LimitedRows{6n,5n,a})

def scoped_plain(+r: S.Value, +w: S.Value, +a: G.Expr) ->
  {G.prepare(prefix(nested_scans(a)),question(r,w)) == prefix(G.prepare(nested_scans(a),walk_inputs(r,w))) : G.Expr}:
  {==}

def opens(+r: S.Value, +w: S.Value, +child: G.Expr) -> Type:
  {G.prepare(prefix(child),question(r,w)) == prefix(G.prepare(child,walk_inputs(r,w))) : G.Expr}

def plain_scope(+r: S.Value, +w: S.Value, +child: G.Expr, +a: G.Expr,
                same: {child == nested_scans(a) : G.Expr}) -> opens(r,w,child):
  %Equal.sym(G.Expr,child,nested_scans(a),same) : opens(r,w,_)
  scoped_plain(r,w,a)

def use_scope(+r: S.Value, +w: S.Value, +root: G.Expr, +child: G.Expr,
              head: {root == prefix(child) : G.Expr}, step: opens(r,w,child)) ->
  {G.prepare(root,question(r,w)) == prefix(G.prepare(child,walk_inputs(r,w))) : G.Expr}:
  %Equal.sym(G.Expr,root,prefix(child),head) :
    {G.prepare(_,question(r,w)) == prefix(G.prepare(child,walk_inputs(r,w))) : G.Expr}
  step

def plain_open(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.prepare(C.tree(),question(tables_in(ps,ts,hs),S.word(w))) ==
    prefix(G.prepare(C.body1(),walk_inputs(tables_in(ps,ts,hs),S.word(w)))) : G.Expr}:
  use_scope(tables_in(ps,ts,hs),S.word(w),C.tree(),C.body1(),{==},
    plain_scope(tables_in(ps,ts,hs),S.word(w),C.body1(),raw(),source()))

def raw_query(+m: Nat, +r: S.Value, +w: S.Value) -> S.Value:
  G.eval(C.body1(),walk_inputs(r,w),S.Modulo{m})

def partial_query(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat, +body: G.Expr) ->
  {G.execute(prefix(body),question(tables_in(ps,ts,hs),S.word(w)),S.Modulo{m}) ==
    dispatch(ts,w,G.execute(body,walk_inputs(tables_in(ps,ts,hs),S.word(w)),S.Modulo{m})) : S.Value}:
  {==}

def plain_query(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.eval(C.tree(),question(tables_in(ps,ts,hs),S.word(w)),S.Modulo{m}) ==
    dispatch(ts,w,raw_query(m,tables_in(ps,ts,hs),S.word(w))) : S.Value}:
  +body = G.prepare(C.body1(),walk_inputs(tables_in(ps,ts,hs),S.word(w)))
  %Equal.sym(G.Expr,G.prepare(C.tree(),question(tables_in(ps,ts,hs),S.word(w))),prefix(body),plain_open(ps,ts,hs,w)) :
    {G.execute(_,question(tables_in(ps,ts,hs),S.word(w)),S.Modulo{m}) == dispatch(ts,w,raw_query(m,tables_in(ps,ts,hs),S.word(w))) : S.Value}
  partial_query(m,ps,ts,hs,w,body)

def named(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: Nat) ->
  {question(tables_in(ps,ts,hs),S.word(S.bits64(ty))) == C.inputs(ps,ts,hs,ty) : G.Env}:
  {==}

def verdict(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {dispatch(ts,w,ends(S.Modulo{m},S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank()))),S.Good{S.Word{w}})) ==
    G.eval(C.tree(),question(tables_in(ps,ts,hs),S.word(w)),S.Modulo{m}) : S.Value}:
  +r = S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank())))
  +x : S.Value = S.Good{S.Word{w}}
  +arg = tables_in(ps,ts,hs)
  +value = S.word(w)
  +plain = G.eval(C.tree(),question(arg,value),S.Modulo{m})
  %Equal.sym(S.Value,ends(S.Modulo{m},r,x),raw_query(m,arg,value),translated(S.Modulo{m},ps,ts,hs,w)) :
    {dispatch(ts,w,_) == plain : S.Value}
  Equal.sym(S.Value,plain,dispatch(ts,w,raw_query(m,arg,value)),plain_query(m,ps,ts,hs,w))

def translation(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: Nat) ->
  {dispatch(ts,S.bits64(ty),ends(S.Modulo{m},S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank()))),S.Good{S.Word{S.bits64(ty)}})) == G.eval(C.tree(),C.inputs(ps,ts,hs,ty),S.Modulo{m}) : S.Value}:
  %named(ps,ts,hs,ty) : {dispatch(ts,S.bits64(ty),ends(S.Modulo{m},S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank()))),S.Good{S.Word{S.bits64(ty)}})) == G.eval(C.tree(),_,S.Modulo{m}) : S.Value}
  verdict(m,ps,ts,hs,S.bits64(ty))

def not_less(+c: Cmp, sign: {Cmp.is_lt(c) == False{} : Bool}) -> {True{} == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: sign
    case EQ{}: {==}
    case GT{}: {==}

def above(+inside: Bool, +lo: Cmp, +hi: Cmp, sign: {Cmp.is_lt(lo) == False{} : Bool}, valid: H.Covered(inside,lo,hi)) ->
  H.Covered(inside,GT{},hi):
  match inside lo hi:
    case True{} _ _: Unit{}
    case False{} LT{} _: Empty.absurd(H.Covered(False{},GT{},hi),Rec.never(Equal.sym(Bool,True{},False{},sign)))
    case False{} EQ{} LT{}: valid
    case False{} GT{} LT{}: valid
    case False{} _ EQ{}: Unit{}
    case False{} _ GT{}: Unit{}

def covered_sign(+index: Nat, +size: Nat, sign: {Cmp.is_lt(Z.compare(index,0n)) == False{} : Bool}) ->
  H.Covered(Nat.is_lt(index,size),GT{},Z.compare(index,size)):
  above(Nat.is_lt(index,size),Z.compare(index,0n),Z.compare(index,size),sign,H.covered(index,size))

def piece2() -> W.Code:
  W.Step{W.Get{5n}, W.Step{W.WriteFrame{}, W.Step{W.Get{2n}, W.End{}}}}


def piece5() -> W.Code:
  W.Step{W.WriteChannels{}, W.Step{W.Get{7n}, W.Step{W.WriteSP{}, piece2()}}}


def piece9() -> W.Code:
  W.Step{W.Br{0n}, W.Step{W.Get{9n}, W.Step{W.WriteChannels{}, W.End{}}}}


def piece12() -> W.Code:
  W.Step{W.WriteChannels{}, W.Step{W.False32{}, W.Step{W.Set{2n}, piece9()}}}


def piece15() -> W.Code:
  W.Step{W.WriteChannels{}, W.Step{W.Get{10n}, W.Step{W.WriteChannels{}, W.End{}}}}


def piece18() -> W.Code:
  W.Step{W.Set{2n}, W.Step{W.Br{1n}, W.Step{W.Get{12n}, piece15()}}}


def piece21() -> W.Code:
  W.Step{W.WriteChannels{}, W.Step{W.Get{16n}, W.Step{W.WriteChannels{}, W.End{}}}}


def piece24() -> W.Code:
  W.Step{W.RestoreAliases{}, W.Step{W.Br{0n}, W.Step{W.Get{17n}, piece21()}}}


def piece27() -> W.Code:
  W.Step{W.Get{14n}, W.Step{W.WriteChannels{}, W.Step{W.Get{15n}, piece24()}}}


def piece31() -> W.Code:
  W.Step{W.Br{0n}, W.Step{W.Get{20n}, W.Step{W.WriteChannels{}, W.End{}}}}


def piece34() -> W.Code:
  W.Step{W.WriteChannels{}, W.Step{W.Get{19n}, W.Step{W.RestoreAliases{}, piece31()}}}


def piece37() -> W.Code:
  W.Step{W.False32{}, W.Step{W.Set{4n}, W.Step{W.Get{18n}, piece34()}}}


def number125() -> Nat:
  1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+96n


def piece41() -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Set{0n}, W.Step{W.Br{3n}, W.End{}}}}


def piece44() -> W.Code:
  W.Step{W.Get{0n}, W.Step{W.Get{3n}, W.Step{W.Sub32{}, piece41()}}}


def piece47() -> W.Code:
  W.IfVoid{W.Step{W.Get{2n}, W.Step{W.Load32{8n}, piece44()}}, W.End{}}


def piece50() -> W.Code:
  W.Step{W.Add64{}, W.Step{W.Le64{}, W.Step{W.And32{}, piece47()}}}


def piece53() -> W.Code:
  W.Step{W.Get{2n}, W.Step{W.Load32{12n}, W.Step{W.Extend32{}, piece50()}}}


def piece56() -> W.Code:
  W.Step{W.Add64{}, W.Step{W.Get{3n}, W.Step{W.Extend32{}, piece53()}}}


def piece59() -> W.Code:
  W.Step{W.Extend32{}, W.Step{W.Get{1n}, W.Step{W.Extend32{}, piece56()}}}


def piece62() -> W.Code:
  W.Step{W.Get{3n}, W.Step{W.Ge32{}, W.Step{W.Get{0n}, piece59()}}}


def piece65() -> W.Code:
  W.Step{W.Load32{4n}, W.Step{W.Set{3n}, W.Step{W.Get{0n}, piece62()}}}


def piece69() -> W.Code:
  W.Step{W.Load32{0n}, W.Step{W.Set{2n}, W.Step{W.Br{0n}, W.End{}}}}


def piece71() -> W.Code:
  W.IfVoid{W.Step{W.Get{2n}, piece65()}, W.Step{W.Get{2n}, piece69()}}


def piece74() -> W.Code:
  W.Step{W.BrIf{2n}, W.Step{W.Get{2n}, W.Step{W.Load32{12n}, piece71()}}}


def piece77() -> W.Code:
  W.Loop{W.Step{W.Get{2n}, W.Step{W.Eqz32{}, piece74()}}, W.End{}}


def piece80() -> W.Code:
  W.Loop{W.Step{W.ReadAliases{}, W.Step{W.Set{2n}, piece77()}}, W.End{}}


def number127() -> Nat:
  1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+96n


def piece87() -> W.Code:
  W.Step{W.Large32{W.Groups{63n, 12n}}, W.Step{W.DeadCall{W.Groups{number127(), 23n}}, W.End{}}}


def number118() -> Nat:
  1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+96n


def piece90() -> W.Code:
  W.Step{W.Large32{W.Groups{64n, 12n}}, W.Step{W.DeadCall{W.Groups{number127(), 23n}}, W.End{}}}


def piece93() -> W.Code:
  W.Step{W.Large32{W.Groups{64n, 12n}}, W.Step{W.Abort{W.Groups{4n, 24n}}, W.End{}}}


def number128() -> Nat:
  1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+96n


def number160() -> Nat:
  1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+number128()


def number180() -> Nat:
  1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+number160()


def piece99() -> W.Code:
  W.Step{W.Const64{0n}, W.Step{W.GeS64{}, W.Step{W.BrIf{1n}, W.End{}}}}


def piece101() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece99()}}


def piece103() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece101()}}


def piece106() -> W.Code:
  W.Step{W.Small32{88n}, W.Step{W.Add32{}, W.Step{W.Small32{8n}, piece103()}}}


def piece107() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece106()}


def piece109() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece107()}}


def piece112() -> W.Code:
  W.Step{W.Const64{7n}, W.Step{W.Ne64{}, W.Step{W.BrIf{1n}, piece109()}}}


def piece114() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece112()}}


def piece116() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece114()}}


def piece118() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece116()}}


def piece120() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece118()}}


def piece123() -> W.Code:
  W.Step{W.Const64{6n}, W.Step{W.Eq64{}, W.Step{W.BrIf{0n}, piece120()}}}


def piece125() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece123()}}


def piece127() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece125()}}


def piece129() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece127()}}


def piece131() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece129()}}


def piece133() -> W.Code:
  W.Step{W.Get{19n}, W.Step{W.RestoreAliases{}, W.Step{W.Br{3n}, W.End{}}}}


def piece136() -> W.Code:
  W.Step{W.Set{4n}, W.Step{W.Get{18n}, W.Step{W.WriteChannels{}, piece133()}}}


def piece140() -> W.Code:
  W.Step{W.Large32{W.Groups{67n, 12n}}, W.Step{W.DeadCall{W.Groups{number127(), 23n}}, W.End{}}}


def piece145() -> W.Code:
  W.Step{W.Mask32{}, W.Step{W.And32{}, W.Step{W.Set{22n}, W.End{}}}}


def piece148() -> W.Code:
  W.Step{W.Ne64{}, W.Step{W.BrIf{0n}, W.Step{W.True32{}, piece145()}}}


def piece150() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece148()}}


def piece152() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece150()}}


def piece155() -> W.Code:
  W.Step{W.Small32{8n}, W.Step{W.Add32{}, W.Step{W.Small32{8n}, piece152()}}}


def piece156() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece155()}


def piece158() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece156()}}


def piece162() -> W.Code:
  W.Step{W.Add64{}, W.Step{W.Set{29n}, W.Step{W.Br{0n}, W.End{}}}}


def piece165() -> W.Code:
  W.Block{W.Block{W.Step{W.Get{28n}, piece158()}, W.End{}}, W.Step{W.Get{29n}, W.Step{W.Const64{1n}, piece162()}}}


def piece168() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, W.Step{W.Set{28n}, piece165()}}}


def piece171() -> W.Code:
  W.Step{W.Mul32{}, W.Step{W.Add32{}, W.Step{W.Small32{8n}, piece168()}}}


def piece174() -> W.Code:
  W.Step{W.Get{29n}, W.Step{W.Wrap64{}, W.Step{W.Small32{8n}, piece171()}}}


def piece177() -> W.Code:
  W.Step{W.Ge64{}, W.Step{W.BrIf{1n}, W.Step{W.Get{23n}, piece174()}}}


def piece180(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}})}


def piece185() -> W.Code:
  W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Wrap64{}, W.End{}}}}


def piece187() -> W.Code:
  W.Step{W.Large32{W.Groups{68n, 12n}}, W.Step{W.DeadCall{W.Groups{number127(), 23n}}, piece185()}}


def piece190() -> W.Code:
  W.Step{W.Large32{W.Groups{68n, 12n}}, W.Step{W.Abort{W.Groups{2n, 24n}}, W.End{}}}


def piece192() -> W.Code:
  W.Step{W.Large32{W.Groups{68n, 12n}}, W.Step{W.Abort{W.Groups{3n, 24n}}, W.End{}}}


def piece195() -> W.Code:
  W.Step{W.MinusOne{}, W.Step{W.Eq32{}, W.IfVoid{piece192(), W.End{}}}}


def piece198() -> W.Code:
  W.Step{W.Pages{}, W.Step{W.Sub32{}, W.Step{W.Grow{}, piece195()}}}


def piece201() -> W.Code:
  W.Step{W.Eqz32{}, W.Step{W.Eqz32{}, W.Step{W.Add32{}, piece198()}}}


def piece204() -> W.Code:
  W.Step{W.Get{26n}, W.Step{W.Mask16{}, W.Step{W.And32{}, piece201()}}}


def piece207() -> W.Code:
  W.Step{W.Get{26n}, W.Step{W.Small32{16n}, W.Step{W.Shr32{}, piece204()}}}


def number124() -> Nat:
  1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+1n+96n


def piece211() -> W.Code:
  W.Step{W.Get{3n}, W.Step{W.Set{0n}, W.Step{W.Br{2n}, W.End{}}}}


def piece214() -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Load32{0n}, W.Step{W.Store32{0n}, piece211()}}}


def piece217() -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Get{0n}, W.Step{W.Get{1n}, piece214()}}}


def piece220() -> W.Code:
  W.Step{W.Set{3n}, W.Step{W.Get{3n}, W.Step{W.Get{1n}, piece217()}}}


def piece223() -> W.Code:
  W.Step{W.Get{2n}, W.Step{W.Load32{16n}, W.Step{W.Add32{}, piece220()}}}


def piece226() -> W.Code:
  W.IfVoid{W.Step{W.Get{2n}, W.Step{W.Load32{8n}, piece223()}}, W.Step{W.Get{2n}, piece69()}}


def piece229() -> W.Code:
  W.Step{W.And32{}, W.Step{W.Or32{}, W.Step{W.And32{}, piece226()}}}


def piece232() -> W.Code:
  W.Step{W.Eqz32{}, W.Step{W.Get{2n}, W.Step{W.Load32{20n}, piece229()}}}


def piece235() -> W.Code:
  W.Step{W.Small32{4n}, W.Step{W.Eq32{}, W.Step{W.Get{1n}, piece232()}}}


def piece238() -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Eq32{}, W.Step{W.Get{1n}, piece235()}}}


def piece241() -> W.Code:
  W.Step{W.Load32{4n}, W.Step{W.Get{2n}, W.Step{W.Load32{16n}, piece238()}}}


def piece244() -> W.Code:
  W.Step{W.BrIf{2n}, W.Step{W.Get{0n}, W.Step{W.Get{2n}, piece241()}}}


def piece247() -> W.Code:
  W.Loop{W.Step{W.Get{2n}, W.Step{W.Eqz32{}, piece244()}}, W.End{}}


def piece250() -> W.Code:
  W.Loop{W.Step{W.ReadAliases{}, W.Step{W.Set{2n}, piece247()}}, W.End{}}


def piece253() -> W.Code:
  W.Step{W.Large32{W.Groups{68n, 12n}}, W.Step{W.DeadCall{W.Groups{0n, 24n}}, W.End{}}}


def piece256() -> W.Code:
  W.Step{W.BrIf{0n}, W.Step{W.Get{22n}, W.Step{W.Get{23n}, piece253()}}}


def piece259() -> W.Code:
  W.Step{W.Get{22n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece256()}}}


def piece262() -> W.Code:
  W.Block{piece259(), W.Step{W.Get{25n}, W.Step{W.Drop{}, W.End{}}}}


def piece263() -> W.Code:
  W.Call{W.Groups{number124(), 23n}, 2n, W.Block{piece250(), W.End{}}, piece262()}


def piece266() -> W.Code:
  W.Step{W.Store32{4n}, W.Step{W.Get{22n}, W.Step{W.Small32{4n}, piece263()}}}


def piece269() -> W.Code:
  W.Step{W.Store32{0n}, W.Step{W.Get{22n}, W.Step{W.Get{23n}, piece266()}}}


def piece272() -> W.Code:
  W.Step{W.Store64{}, W.Step{W.Get{24n}, W.Step{W.Get{26n}, piece269()}}}


def piece274() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Get{28n}, piece272()}}


def piece277() -> W.Code:
  W.IfVoid{piece207(), W.Step{W.Get{25n}, W.Step{W.Small32{8n}, piece274()}}}


def piece280() -> W.Code:
  W.Step{W.Small32{16n}, W.Step{W.Shl32{}, W.Step{W.Gt32{}, piece277()}}}


def piece283() -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Tee{26n}, W.Step{W.Pages{}, piece280()}}}


def piece286() -> W.Code:
  W.Step{W.Get{25n}, W.Step{W.Get{29n}, W.Step{W.Wrap64{}, piece283()}}}


def piece289() -> W.Code:
  W.Step{W.Gt64{}, W.Step{W.Or32{}, W.IfVoid{piece190(), piece286()}}}


def piece292() -> W.Code:
  W.Step{W.Get{25n}, W.Step{W.Sub32{}, W.Step{W.Extend32{}, piece289()}}}


def piece295() -> W.Code:
  W.Step{W.Or32{}, W.Step{W.Get{29n}, W.Step{W.Get{24n}, piece292()}}}


def piece298() -> W.Code:
  W.Step{W.Get{25n}, W.Step{W.Get{24n}, W.Step{W.Gt32{}, piece295()}}}


def piece301() -> W.Code:
  W.Step{W.Get{24n}, W.Step{W.Load32{8n}, W.Step{W.Lt32{}, piece298()}}}


def piece304() -> W.Code:
  W.Step{W.Tee{24n}, W.Step{W.Load32{0n}, W.Step{W.Tee{25n}, piece301()}}}


def piece307() -> W.Code:
  W.Step{W.Set{29n}, W.Step{W.Get{22n}, W.Step{W.Load32{8n}, piece304()}}}


def piece310() -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Set{23n}, W.Step{W.Const64{8n}, piece307()}}}


def piece312() -> W.Code:
  W.If32{W.Step{W.Get{22n}, W.Step{W.Load32{4n}, W.End{}}}, W.Step{W.Get{22n}, piece187()}, W.Step{W.True32{}, piece310()}}


def piece315() -> W.Code:
  W.Step{W.Get{22n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece312()}}}


def piece318() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, W.Step{W.Set{28n}, piece315()}}}


def piece320() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece318()}}


def piece323() -> W.Code:
  W.Step{W.Small32{8n}, W.Step{W.Add32{}, W.Step{W.Small32{8n}, piece320()}}}


def piece324() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece323()}


def piece326() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece324()}}


def piece328() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Set{22n}, piece326()}}


def piece331() -> W.Code:
  W.Step{W.BrIf{0n}, W.Step{W.Get{8n}, W.Step{W.Small32{24n}, piece328()}}}


def piece334() -> W.Code:
  W.Block{W.Step{W.Get{22n}, piece331()}, W.Step{W.Br{1n}, W.End{}}}


def piece337(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Wrap64{}, W.Step{W.Set{23n}, W.Block{piece180(p1), piece334()}}}


def piece340(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Shr64{}, W.Step{W.Set{30n}, W.Step{W.Get{28n}, piece337(p1)}}}


def piece343(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Set{29n}, W.Step{W.Get{28n}, W.Step{W.Count64{}, piece340(p1)}}}


def piece346(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.If64{W.Step{W.Get{23n}, W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{23n}, piece140()}, W.Step{W.Set{28n}, W.Step{W.Const64{0n}, piece343(p1)}}}


def piece349(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Tee{23n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece346(p1)}}}


def piece350(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece349(p1)}


def piece353(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Set{22n}, W.Step{W.Get{8n}, W.Step{W.Small32{24n}, piece350(p1)}}}


def piece356(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.False32{}, W.Step{W.Mask32{}, W.Step{W.And32{}, piece353(p1)}}}


def piece359(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Const64{0n}, W.Step{W.LtS64{}, W.Step{W.BrIf{0n}, piece356(p1)}}}


def piece361(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece359(p1)}}


def piece363(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece361(p1)}}


def piece366(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Small32{8n}, W.Step{W.Add32{}, W.Step{W.Small32{8n}, piece363(p1)}}}


def piece367(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece366(p1)}


def piece369(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece367(p1)}}


def piece372(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Const64{5n}, W.Step{W.Ne64{}, W.Step{W.BrIf{0n}, piece369(p1)}}}


def piece374(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece372(p1)}}


def piece376(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece374(p1)}}


def piece378(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece376(p1)}}


def piece380(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece378(p1)}}


def piece382() -> W.Code:
  W.Step{W.Const64{13n}, W.Step{W.Ne64{}, W.Step{W.BrIf{1n}, W.End{}}}}


def piece384() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece382()}}


def piece386() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece384()}}


def piece388() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece386()}}


def piece390() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece388()}}


def piece393() -> W.Code:
  W.Step{W.Const64{9n}, W.Step{W.Eq64{}, W.Step{W.BrIf{0n}, piece390()}}}


def piece395() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece393()}}


def piece397() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece395()}}


def piece399() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece397()}}


def piece401() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece399()}}


def piece404() -> W.Code:
  W.Step{W.Const64{8n}, W.Step{W.Eq64{}, W.Step{W.BrIf{0n}, piece401()}}}


def piece406() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece404()}}


def piece408() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece406()}}


def piece410() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece408()}}


def piece412() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece410()}}


def piece413() -> W.Code:
  W.Step{W.Large32{W.Groups{72n, 12n}}, W.Step{W.DeadCall{W.Groups{number127(), 23n}}, W.End{}}}


def piece415() -> W.Code:
  W.Step{W.Large32{W.Groups{72n, 12n}}, W.Step{W.Abort{W.Groups{4n, 24n}}, W.End{}}}


def piece416() -> W.Code:
  W.Step{W.Large32{W.Groups{73n, 12n}}, W.Step{W.DeadCall{W.Groups{number127(), 23n}}, W.End{}}}


def piece420() -> W.Code:
  W.Step{W.Get{29n}, W.Step{W.Get{21n}, W.Step{W.ExtendS32{}, piece148()}}}


def piece423() -> W.Code:
  W.Step{W.Add64{}, W.Step{W.Set{30n}, W.Step{W.Br{0n}, W.End{}}}}


def piece426() -> W.Code:
  W.Block{W.Block{piece420(), W.End{}}, W.Step{W.Get{30n}, W.Step{W.Const64{1n}, piece423()}}}


def piece429() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, W.Step{W.Set{29n}, piece426()}}}


def piece432() -> W.Code:
  W.Step{W.Mul32{}, W.Step{W.Add32{}, W.Step{W.Small32{8n}, piece429()}}}


def piece435() -> W.Code:
  W.Step{W.Get{30n}, W.Step{W.Wrap64{}, W.Step{W.Small32{8n}, piece432()}}}


def piece438() -> W.Code:
  W.Step{W.Ge64{}, W.Step{W.BrIf{1n}, W.Step{W.Get{23n}, piece435()}}}


def piece441(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{30n}, W.Step{W.Get{31n}, piece438()}})}


def piece442() -> W.Code:
  W.Step{W.Large32{W.Groups{74n, 12n}}, W.Step{W.DeadCall{W.Groups{number127(), 23n}}, piece185()}}


def piece444() -> W.Code:
  W.Step{W.Large32{W.Groups{74n, 12n}}, W.Step{W.Abort{W.Groups{2n, 24n}}, W.End{}}}


def piece445() -> W.Code:
  W.Step{W.Large32{W.Groups{74n, 12n}}, W.Step{W.Abort{W.Groups{3n, 24n}}, W.End{}}}


def piece448() -> W.Code:
  W.Step{W.MinusOne{}, W.Step{W.Eq32{}, W.IfVoid{piece445(), W.End{}}}}


def piece451() -> W.Code:
  W.Step{W.Pages{}, W.Step{W.Sub32{}, W.Step{W.Grow{}, piece448()}}}


def piece454() -> W.Code:
  W.Step{W.Eqz32{}, W.Step{W.Eqz32{}, W.Step{W.Add32{}, piece451()}}}


def piece457() -> W.Code:
  W.Step{W.Get{25n}, W.Step{W.Mask16{}, W.Step{W.And32{}, piece454()}}}


def piece460() -> W.Code:
  W.Step{W.Get{25n}, W.Step{W.Small32{16n}, W.Step{W.Shr32{}, piece457()}}}


def piece461() -> W.Code:
  W.Step{W.Large32{W.Groups{74n, 12n}}, W.Step{W.DeadCall{W.Groups{0n, 24n}}, W.End{}}}


def piece464() -> W.Code:
  W.Step{W.BrIf{0n}, W.Step{W.Get{22n}, W.Step{W.Get{21n}, piece461()}}}


def piece467() -> W.Code:
  W.Step{W.Get{22n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece464()}}}


def piece469() -> W.Code:
  W.Block{piece467(), W.Step{W.Get{24n}, W.Step{W.Drop{}, W.End{}}}}


def piece470() -> W.Code:
  W.Call{W.Groups{number124(), 23n}, 2n, W.Block{piece250(), W.End{}}, piece469()}


def piece473() -> W.Code:
  W.Step{W.Store32{4n}, W.Step{W.Get{22n}, W.Step{W.Small32{4n}, piece470()}}}


def piece476() -> W.Code:
  W.Step{W.Store32{0n}, W.Step{W.Get{22n}, W.Step{W.Get{21n}, piece473()}}}


def piece479() -> W.Code:
  W.Step{W.Store64{}, W.Step{W.Get{23n}, W.Step{W.Get{25n}, piece476()}}}


def piece481() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Get{29n}, piece479()}}


def piece484() -> W.Code:
  W.IfVoid{piece460(), W.Step{W.Get{24n}, W.Step{W.Small32{8n}, piece481()}}}


def piece487() -> W.Code:
  W.Step{W.Small32{16n}, W.Step{W.Shl32{}, W.Step{W.Gt32{}, piece484()}}}


def piece490() -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Tee{25n}, W.Step{W.Pages{}, piece487()}}}


def piece493() -> W.Code:
  W.Step{W.Get{24n}, W.Step{W.Get{30n}, W.Step{W.Wrap64{}, piece490()}}}


def piece496() -> W.Code:
  W.Step{W.Gt64{}, W.Step{W.Or32{}, W.IfVoid{piece444(), piece493()}}}


def piece499() -> W.Code:
  W.Step{W.Get{24n}, W.Step{W.Sub32{}, W.Step{W.Extend32{}, piece496()}}}


def piece502() -> W.Code:
  W.Step{W.Or32{}, W.Step{W.Get{30n}, W.Step{W.Get{23n}, piece499()}}}


def piece505() -> W.Code:
  W.Step{W.Get{24n}, W.Step{W.Get{23n}, W.Step{W.Gt32{}, piece502()}}}


def piece508() -> W.Code:
  W.Step{W.Get{23n}, W.Step{W.Load32{8n}, W.Step{W.Lt32{}, piece505()}}}


def piece511() -> W.Code:
  W.Step{W.Tee{23n}, W.Step{W.Load32{0n}, W.Step{W.Tee{24n}, piece508()}}}


def piece514() -> W.Code:
  W.Step{W.Set{30n}, W.Step{W.Get{22n}, W.Step{W.Load32{8n}, piece511()}}}


def piece517() -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Set{21n}, W.Step{W.Const64{8n}, piece514()}}}


def piece519() -> W.Code:
  W.If32{W.Step{W.Get{22n}, W.Step{W.Load32{4n}, W.End{}}}, W.Step{W.Get{22n}, piece442()}, W.Step{W.True32{}, piece517()}}


def piece522() -> W.Code:
  W.Step{W.Get{22n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece519()}}}


def piece525() -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.ExtendS32{}, W.Step{W.Set{29n}, piece522()}}}


def piece527() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Set{22n}, piece525()}}


def piece530() -> W.Code:
  W.Step{W.BrIf{0n}, W.Step{W.Get{8n}, W.Step{W.Small32{24n}, piece527()}}}


def piece532() -> W.Code:
  W.Step{W.Large32{W.Groups{75n, 12n}}, W.Step{W.DeadCall{W.Groups{number127(), 23n}}, W.End{}}}


def piece534() -> W.Code:
  W.Step{W.Large32{W.Groups{75n, 12n}}, W.Step{W.Abort{W.Groups{4n, 24n}}, W.End{}}}


def piece536() -> W.Code:
  W.Step{W.ExtendS32{}, W.Step{W.Set{28n}, W.Step{W.Br{0n}, W.End{}}}}


def piece538() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load32{0n}, piece536()}}


def piece540() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{4n}, piece538()}}


def piece543() -> W.Code:
  W.Step{W.Small32{32n}, W.Step{W.Add32{}, W.Step{W.Small32{4n}, piece540()}}}


def piece544() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece543()}


def piece547() -> W.Code:
  W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Small32{64n}, piece544()}}}


def piece550() -> W.Code:
  W.Step{W.Get{28n}, W.Step{W.Wrap64{}, W.Step{W.Small32{6n}, piece547()}}}


def piece553() -> W.Code:
  W.IfVoid{piece534(), W.Step{W.Get{29n}, W.Step{W.Wrap64{}, piece550()}}}


def piece556() -> W.Code:
  W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Ge64{}, piece553()}}}


def piece559() -> W.Code:
  W.Step{W.Set{29n}, W.Step{W.Get{28n}, W.Step{W.Get{29n}, piece556()}}}


def piece560() -> W.Code:
  W.If64{W.Step{W.Get{21n}, W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{21n}, piece532()}, piece559()}


def piece563() -> W.Code:
  W.Step{W.Tee{21n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece560()}}}


def piece564() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece563()}


def piece567() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load32{0n}, W.Step{W.Small32{24n}, piece564()}}}


def piece569() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{4n}, piece567()}}


def piece572() -> W.Code:
  W.Step{W.Small32{16n}, W.Step{W.Add32{}, W.Step{W.Small32{4n}, piece569()}}}


def piece573() -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece572()}


def piece575() -> W.Code:
  W.Step{W.Get{13n}, W.Step{W.Large32{W.Groups{number118(), 2n}}, piece573()}}


def piece577(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Block{piece441(p1), W.Block{W.Step{W.Get{22n}, piece530()}, piece575()}}


def piece580(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{29n}, W.Step{W.Wrap64{}, W.Step{W.Set{23n}, piece577(p1)}}}


def piece583(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Set{31n}, piece580(p1)}}}


def piece586(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Const64{0n}, W.Step{W.Set{30n}, W.Step{W.Get{29n}, piece583(p1)}}}


def piece588(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.If64{W.Step{W.Get{23n}, W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{23n}, piece416()}, W.Step{W.Set{29n}, piece586(p1)}}


def piece591(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Tee{23n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece588(p1)}}}


def piece592(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece591(p1)}


def piece595(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Set{22n}, W.Step{W.Get{8n}, W.Step{W.Small32{24n}, piece592(p1)}}}


def piece598(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.LtS32{}, W.Step{W.Mask32{}, W.Step{W.And32{}, piece595(p1)}}}


def piece601(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Load32{0n}, W.Step{W.Tee{21n}, W.Step{W.False32{}, piece598(p1)}}}


def piece602(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece601(p1)}


def piece604(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{4n}, piece602(p1)}}


def piece607(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Small32{48n}, W.Step{W.Add32{}, W.Step{W.Small32{4n}, piece604(p1)}}}


def piece608(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece607(p1)}


def piece611(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Small32{64n}, piece608(p1)}}}


def piece614(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{28n}, W.Step{W.Wrap64{}, W.Step{W.Small32{6n}, piece611(p1)}}}


def piece617(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.IfVoid{piece415(), W.Step{W.Get{29n}, W.Step{W.Wrap64{}, piece614(p1)}}}


def piece620(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Ge64{}, piece617(p1)}}}


def piece623(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Set{29n}, W.Step{W.Get{28n}, W.Step{W.Get{29n}, piece620(p1)}}}


def piece624(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.If64{W.Step{W.Get{21n}, W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{21n}, piece413()}, piece623(p1)}


def piece627(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Tee{21n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece624(p1)}}}


def piece628(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece627(p1)}


def piece631(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load32{0n}, W.Step{W.Small32{24n}, piece628(p1)}}}


def piece633(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{4n}, piece631(p1)}}


def piece636(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Small32{16n}, W.Step{W.Add32{}, W.Step{W.Small32{4n}, piece633(p1)}}}


def piece637(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece636(p1)}


def piece639(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{13n}, W.Step{W.Large32{W.Groups{number118(), 2n}}, piece637(p1)}}


def piece642(+p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Const64{0n}, W.Step{W.LtS64{}, W.Step{W.BrIf{1n}, piece639(p1)}}}


def piece644(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)})}


def piece647(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Set{28n}, W.Block{piece644(p0, p1), W.Block{W.End{}, W.End{}}}}


def piece649(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, piece647(p0, p1)}}


def piece651(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{8n}, piece649(p0, p1)}}


def piece654(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Small32{32n}, W.Step{W.Add32{}, W.Step{W.Small32{8n}, piece651(p0, p1)}}}


def piece655(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece654(p0, p1)}


def piece657(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{21n}, W.Step{W.Small32{number180()}, piece655(p0, p1)}}


def piece659(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Block{W.Block{piece412(), piece657(p0, p1)}, W.Block{W.End{}, W.End{}}}


def piece661(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Block{W.Block{piece380(p1), piece659(p0, p1)}, W.Step{W.Br{0n}, W.End{}}}


def piece662(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Block{W.Block{piece131(), W.Step{W.True32{}, piece136()}}, piece661(p0, p1)}


def piece665(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Const64{1n}, W.Step{W.Add64{}, W.Step{W.Set{27n}, piece662(p0, p1)}}}


def piece668(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Add32{}, W.Step{W.Set{21n}, W.Step{W.Get{27n}, piece665(p0, p1)}}}


def piece670(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Small32{number180()}, W.Step{W.Mul32{}, piece668(p0, p1)}}


def piece673(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Wrap64{}, W.Step{W.Get{29n}, W.Step{W.Wrap64{}, piece670(p0, p1)}}}


def piece676(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Ge64{}, W.IfVoid{piece93(), W.Step{W.Get{28n}, piece673(p0, p1)}}}


def piece679(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{28n}, W.Step{W.Count64{}, W.Step{W.Shr64{}, piece676(p0, p1)}}}


def piece682(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Load64{}, W.Step{W.Tee{29n}, piece679(p0, p1)}}}


def piece685(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Small32{8n}, piece682(p0, p1)}}}


def piece688(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{27n}, W.Step{W.Wrap64{}, W.Step{W.Small32{3n}, piece685(p0, p1)}}}


def piece691(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.IfVoid{piece93(), W.Step{W.Get{29n}, W.Step{W.Wrap64{}, piece688(p0, p1)}}}


def piece694(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.Ge64{}, piece691(p0, p1)}}}


def piece697(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Set{29n}, W.Step{W.Get{27n}, W.Step{W.Get{29n}, piece694(p0, p1)}}}


def piece698(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.If64{W.Step{W.Get{21n}, W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{21n}, piece90()}, piece697(p0, p1)}


def piece701(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Tee{21n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece698(p0, p1)}}}


def piece702(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece701(p0, p1)}


def piece705(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Set{28n}, W.Step{W.Get{8n}, W.Step{W.Small32{24n}, piece702(p0, p1)}}}


def piece706(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.If64{W.Step{W.Get{21n}, W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{21n}, piece90()}, piece705(p0, p1)}


def piece709(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Tee{21n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece706(p0, p1)}}}


def piece710(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece709(p0, p1)}


def piece712(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Load32{0n}, W.Step{W.Small32{24n}, piece710(p0, p1)}}


def piece713(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece712(p0, p1)}


def piece715(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, W.Step{W.Small32{4n}, piece713(p0, p1)}}


def piece718(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Small32{20n}, W.Step{W.Add32{}, W.Step{W.Small32{4n}, piece715(p0, p1)}}}


def piece719(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece718(p0, p1)}


def piece720(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Large32{W.Groups{number118(), 2n}}, piece719(p0, p1)}


def piece723(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Eqz32{}, W.Step{W.BrIf{1n}, W.Step{W.Get{13n}, piece720(p0, p1)}}}


def piece726(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Count64{}, W.Step{W.Shr64{}, W.Step{W.LtS64{}, piece723(p0, p1)}}}


def piece727(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.If64{W.Step{W.Get{21n}, W.Step{W.Load64{}, W.End{}}}, W.Step{W.Get{21n}, piece87()}, piece726(p0, p1)}


def piece730(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Tee{21n}, W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, piece727(p0, p1)}}}


def piece731(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Call{W.Groups{number125(), 23n}, 2n, W.Block{piece80(), W.Step{W.Get{0n}, W.End{}}}, piece730(p0, p1)}


def piece734(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Step{W.Get{27n}, W.Step{W.Get{8n}, W.Step{W.Small32{24n}, piece731(p0, p1)}}}


def piece736() -> W.Slot:
  W.Column{32n, 6n, W.Dword{}, W.Column{48n, 10n, W.Dword{}, W.Unknown{}}}


def piece740() -> W.Slot:
  W.Column{32n, 4n, W.Word{}, W.Column{88n, 11n, W.Word{}, W.Unknown{}}}


def piece742() -> W.Slot:
  W.Column{0n, 0n, W.Word{}, W.Column{8n, 1n, W.Word{}, piece740()}}


def piece744(+p1: List<&2, List<&2, Nat>>, +data1: Nat, +header1: Nat) -> W.Slot:
  W.Header{header1, W.Rows{data1, number180(), piece742(), p1}}


def piece746(+p2: List<&2, List<&2, Nat>>, +data2: Nat) -> W.Slot:
  W.Rows{data2, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, p2}


def piece748(+p2: List<&2, List<&2, Nat>>, +data2: Nat, +header2: Nat) -> W.Slot:
  W.Cell{96n, W.Header{header2, piece746(p2, data2)}, W.Unknown{}}


def piece749(+p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat) -> W.Slot:
  W.Cell{20n, piece744(p1, data1, header1), piece748(p2, data2, header2)}


def piece750(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat) -> W.Slot:
  W.Cell{16n, W.Header{header0, W.Rows{data0, 64n, piece736(), p0}}, piece749(p1, p2, data1, header1, data2, header2)}


def piece751(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat) -> W.Slot:
  W.Record{record, 0n, piece750(p0, p1, p2, data0, header0, data1, header1, data2, header2)}


def piece752(+p1: List<&2, List<&2, Nat>>, +p3: Nat) -> W.Slot:
  W.Cell{88n, W.Long{S.cell(S.row_at(p1, B.low(64n, p3)), 11n)}, W.Unknown{}}


def piece753(+p1: List<&2, List<&2, Nat>>, +p3: Nat) -> W.Slot:
  W.Cell{32n, W.Long{S.cell(S.row_at(p1, B.low(64n, p3)), 4n)}, piece752(p1, p3)}


def piece754(+p1: List<&2, List<&2, Nat>>, +p3: Nat) -> W.Slot:
  W.Cell{8n, W.Long{S.cell(S.row_at(p1, B.low(64n, p3)), 1n)}, piece753(p1, p3)}


def piece755(+p1: List<&2, List<&2, Nat>>, +p3: Nat) -> W.Slot:
  W.Cell{0n, W.Long{S.cell(S.row_at(p1, B.low(64n, p3)), 0n)}, piece754(p1, p3)}


def piece756(+p1: List<&2, List<&2, Nat>>, +p3: Nat, +data1: Nat) -> W.Slot:
  W.Record{Nat.add(data1, Nat.mul(B.low(64n, p3), number180())), 0n, W.RowData{number180(), piece755(p1, p3)}}


def piece757(+p3: Nat) -> W.Slot:
  W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}


def piece759(+p1: List<&2, List<&2, Nat>>, +p3: Nat, +data1: Nat) -> W.Slot:
  W.Record{Nat.add(data1, Nat.mul(B.low(64n, p3), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{7n}, piece754(p1, p3)}}}


def runs_loop0_goal(+n: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot) -> Data:
  {W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(n, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, x30, W.SetAt{30n, x8, W.SetAt{29n, x0, W.SetAt{28n, x1, W.SetAt{27n, W.Long{x2}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, x9, W.SetAt{22n, x10, W.SetAt{21n, x3, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)) == loop0_0(n, S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{x2}}) : S.Value}

def runs_loop8_side_part0(+p3: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> Nat:
  S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n)

def runs_loop8_side_part1(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>) -> S.Value:
  S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}

def runs_loop8_goal(+n: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x32: W.Slot, +x33: Nat, +x34: W.Slot, +x35: Bool) -> Data:
  {W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r0, 32n, piece734(p0, p1))}, W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(n, 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(x32), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{x33}, W.SetAt{28n, x34, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{x35}, W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop8_side_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{5n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop8_side_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop8_side_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{S.cell(S.row_at(p1, runs_loop8_side_part0(p3, x2, x15)), 11n)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)) == S.seq(loop0_1(n, S.Modulo{m}, runs_loop8_side_part1(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop8_side_part0(p3, x2, x15))}}, S.Good{S.Bit{x35}}, S.Good{S.Word{x33}}), S.seq(loop0_1(n, S.Modulo{m}, runs_loop8_side_part1(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop8_side_part0(p3, x2, x15))}}, S.Good{S.Bit{x35}}, S.Good{S.Word{x33}}), S.choose(S.invert(loop0_1(n, S.Modulo{m}, runs_loop8_side_part1(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop8_side_part0(p3, x2, x15))}}, S.Good{S.Bit{x35}}, S.Good{S.Word{x33}})), loop0_0(r0, S.Modulo{m}, runs_loop8_side_part1(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop8_side_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop8_side_part1(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}

def runs_loop9_side_part0(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>) -> S.Value:
  S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}

def runs_loop9_goal(+n: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x39: W.Slot, +x40: W.Slot, +x41: W.Slot, +x42: Nat, +x43: W.Slot, +x44: W.Slot, +x45: W.Slot, +x49: List<&2,List<&2,Nat>>) -> Data:
  {W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r0, 32n, piece734(p0, p1))}, W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(n, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, x39, W.SetAt{30n, x40, W.SetAt{29n, x41, W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, x43, W.SetAt{22n, x44, W.SetAt{21n, x45, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)) == S.seq(loop0_2(n, S.Modulo{m}, runs_loop9_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n))}}, S.Good{S.Word{x42}}), S.seq(S.first(loop0_2(n, S.Modulo{m}, runs_loop9_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n))}}, S.Good{S.Word{x42}})), S.seq(S.second(loop0_2(n, S.Modulo{m}, runs_loop9_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n))}}, S.Good{S.Word{x42}})), loop0_0(r0, S.Modulo{m}, runs_loop9_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(n, S.Modulo{m}, runs_loop9_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n))}}, S.Good{S.Word{x42}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}

def runs_loop12_side_part0(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>) -> S.Value:
  S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}

def runs_loop12_side_part1(+p1: List<&2, List<&2, Nat>>, +p3: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Row{S.row_at(p1, S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n))}}

def runs_loop12_side_part2(+p0: List<&2, List<&2, Nat>>, +x42: Nat) -> S.Value:
  S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}}

def runs_loop12_side_part3(+n: Nat, +r9: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x52: Bool) -> S.Value:
  S.seq(loop0_3(n, S.Modulo{m}, runs_loop12_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_side_part1(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{x50}}), S.seq(loop0_3(n, S.Modulo{m}, runs_loop12_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_side_part1(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{x50}}), S.choose(S.invert(loop0_3(n, S.Modulo{m}, runs_loop12_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_side_part1(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{x50}})), loop0_2(r9, S.Modulo{m}, runs_loop12_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_side_part1(p1, p3, x2, x15), runs_loop12_side_part2(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_side_part1(p1, p3, x2, x15), runs_loop12_side_part2(p0, x42)))))

def runs_loop12_goal(+n: Nat, +r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x51: W.Slot, +x52: Bool) -> Data:
  {W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r0, 32n, piece734(p0, p1))}, W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)})}, W.leave(W.listed_within(W.Block{W.Step{W.Get{22n}, piece530()}, piece575()}, W.leave(W.listed_within(W.rounds_left(n, 32n, W.Step{W.Get{30n}, W.Step{W.Get{31n}, piece438()}}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{x50}, W.SetAt{29n, x51, W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{x52}, W.SetAt{21n, W.Full32{S.cell(S.row_at(p0, x42), 10n)}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)) == S.seq(runs_loop12_side_part3(n, r9, p0, p1, p2, p3, m, x2, x15, x42, x49, x50, x52), S.seq(S.first(runs_loop12_side_part3(n, r9, p0, p1, p2, p3, m, x2, x15, x42, x49, x50, x52)), S.seq(S.second(runs_loop12_side_part3(n, r9, p0, p1, p2, p3, m, x2, x15, x42, x49, x50, x52)), loop0_0(r0, S.Modulo{m}, runs_loop12_side_part0(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(runs_loop12_side_part3(n, r9, p0, p1, p2, p3, m, x2, x15, x42, x49, x50, x52)), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}

def runs_loop8_next_part0(+p3: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> Nat:
  S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n)

def runs_loop8_next_part1(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> W.Locals:
  W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop8_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{5n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 11n)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}

def runs_loop8_next_part2(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x35: Bool) -> W.Locals:
  W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{x35}, runs_loop8_next_part1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}

def runs_loop8_next_part3(+p3: Nat, +x15: List<&2,List<&2,Nat>>, +x33: Nat) -> Nat:
  S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x33), 0n)

def runs_loop8_next_part4(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r0, 32n, piece734(p0, p1))}

def runs_loop8_next_part5(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>) -> S.Value:
  S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}

def runs_loop8_next_part6(+p1: List<&2, List<&2, Nat>>, +p3: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Row{S.row_at(p1, runs_loop8_next_part0(p3, x2, x15))}}

def runs_loop8_next0(+r8: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x32: W.Slot, +x33: Nat, +x34: W.Slot, +x35: Bool, h8: @+x32:W.Slot -> @+x33:Nat -> @+x34:W.Slot -> @+x35:Bool -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop8_goal(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop8_next_part4(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(r8, 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(W.work_local(x32)), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{S.sum(64n, x33, 1n)}, W.SetAt{28n, W.Long{runs_loop8_next_part3(p3, x15, x33)}, runs_loop8_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15, x35)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop8_next_part4(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(r8, 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(W.work_local(x32)), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{S.sum(64n, x33, 1n)}, W.SetAt{28n, W.Long{runs_loop8_next_part3(p3, x15, x33)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{True{}}, runs_loop8_next_part1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))) == S.seq(S.choose(S.Good{S.Bit{test}}, loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{x35}}, S.Good{S.Word{S.sum(64n, x33, 1n)}})), S.seq(S.choose(S.Good{S.Bit{test}}, loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{x35}}, S.Good{S.Word{S.sum(64n, x33, 1n)}})), S.choose(S.invert(S.choose(S.Good{S.Bit{test}}, loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{x35}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}))), loop0_0(r0, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case True{}: h8(W.work_local(x32), S.sum(64n, x33, 1n), W.Long{runs_loop8_next_part3(p3, x15, x33)}, True{}, h0)
    case False{}: h8(W.work_local(x32), S.sum(64n, x33, 1n), W.Long{runs_loop8_next_part3(p3, x15, x33)}, x35, h0)


def runs_loop8_next1(+r8: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x32: W.Slot, +x33: Nat, +x34: W.Slot, +x35: Bool, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool) ->
  {S.choose(S.Good{S.Bit{test}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(W.work_local(x32)), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{x33}, W.SetAt{28n, W.work_local(x34), W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{test}, runs_loop8_next_part1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(W.work_local(x32)), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{8n}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.Unknown{}, W.SetAt{22n, W.Frame{0n}, runs_loop8_next_part1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, Nil{}})}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))) == S.choose(S.Good{S.Bit{Bool.not(test)}}, loop0_0(r0, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})) : S.Value}:
  match test:
    case True{}: h0(W.Long{x33}, W.work_local(x34), S.sum(64n, x2, 1n), W.Record{Nat.add(data1, Nat.mul(runs_loop8_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{5n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 11n)}, W.Unknown{}}}}}}}, W.Long{1n+S.rows(x15)}, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.Flag{True{}}, x15, W.work_local(W.work_local(x32)))
    case False{}: h0(W.Long{8n}, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, S.sum(64n, x2, 1n), W.Record{Nat.add(data1, Nat.mul(runs_loop8_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{5n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 11n)}, W.Unknown{}}}}}}}, W.Long{1n+S.rows(x15)}, W.Unknown{}, W.Frame{0n}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, Nil{}}), W.work_local(W.work_local(x32)))


def runs_loop8_next2(+r8: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x32: W.Slot, +x33: Nat, +x34: W.Slot, +x35: Bool, h8: @+x32:W.Slot -> @+x33:Nat -> @+x34:W.Slot -> @+x35:Bool -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop8_goal(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.choose(S.Good{S.Bit{x35}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(W.work_local(x32)), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{x33}, W.SetAt{28n, W.work_local(x34), runs_loop8_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15, x35)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(W.work_local(x32)), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{8n}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.Unknown{}, W.SetAt{22n, W.Frame{0n}, runs_loop8_next_part1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, Nil{}})}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))), S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(runs_loop8_next_part3(p3, x15, x33), S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop8_next_part4(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(r8, 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(W.work_local(x32)), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{S.sum(64n, x33, 1n)}, W.SetAt{28n, W.Long{runs_loop8_next_part3(p3, x15, x33)}, runs_loop8_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15, x35)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop8_next_part4(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(r8, 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(W.work_local(x32)), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{S.sum(64n, x33, 1n)}, W.SetAt{28n, W.Long{runs_loop8_next_part3(p3, x15, x33)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{True{}}, runs_loop8_next_part1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))), S.Fault{})) == S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop8_next_part3(p3, x15, x33)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop8_next_part3(p3, x15, x33)}}), S.Good{S.Word{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{x35}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}))), S.Good{S.Bit{x35}}), S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop8_next_part3(p3, x15, x33)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop8_next_part3(p3, x15, x33)}}), S.Good{S.Word{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{x35}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}))), S.Good{S.Bit{x35}}), S.choose(S.invert(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop8_next_part3(p3, x15, x33)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop8_next_part3(p3, x15, x33)}}), S.Good{S.Word{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}), loop0_1(r8, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop8_next_part6(p1, p3, x2, x15), S.Good{S.Bit{x35}}, S.Good{S.Word{S.sum(64n, x33, 1n)}}))), S.Good{S.Bit{x35}})), loop0_0(r0, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop8_next_part5(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case LT{}: runs_loop8_next0(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35, h8, h0, Cmp.is_eq(Nat.cmp(runs_loop8_next_part3(p3, x15, x33), S.cell(S.row_at(p1, runs_loop8_next_part0(p3, x2, x15)), 1n))))
    case EQ{}: runs_loop8_next1(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35, h0, x35)
    case GT{}: runs_loop8_next1(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35, h0, x35)


def runs_loop8_level(+r8: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x32: W.Slot, +x33: Nat, +x34: W.Slot, +x35: Bool, h8: @+x32:W.Slot -> @+x33:Nat -> @+x34:W.Slot -> @+x35:Bool -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop8_goal(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) ->
  runs_loop8_goal(1n+r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35):
  runs_loop8_next2(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35, h8, h0, Nat.cmp(x33, 1n+S.rows(x15)))

def runs_loop8(n: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x32: W.Slot, +x33: Nat, +x34: W.Slot, +x35: Bool, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop8_goal(n, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35):
  match n:
    case 0n: {==}
    case 1n+ +r8: runs_loop8_level(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35, x32 => x33 => x34 => x35 => h0 => runs_loop8(r8, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x32, x33, x34, x35, h0), h0)

def runs_loop12_next_part0(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r0, 32n, piece734(p0, p1))}

def runs_loop12_next_part1(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat) -> W.Locals:
  W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}

def runs_loop12_next_part2(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat) -> W.Locals:
  W.SetAt{21n, W.Header{header0, W.Rows{data0, 64n, piece736(), p0}}, runs_loop12_next_part1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}

def runs_loop12_next_part3(+p3: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat) -> Nat:
  S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x49}, x50), 0n)

def runs_loop12_next_part4(+r9: Nat, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)})}

def runs_loop12_next_part5(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +x42: Nat) -> W.Locals:
  W.SetAt{21n, W.Full32{S.cell(S.row_at(p0, x42), 10n)}, runs_loop12_next_part1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}

def runs_loop12_next_part6(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>) -> S.Value:
  S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}

def runs_loop12_next_part7(+p1: List<&2, List<&2, Nat>>, +p3: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Row{S.row_at(p1, S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n))}}

def runs_loop12_next_part8(+p0: List<&2, List<&2, Nat>>, +x42: Nat) -> S.Value:
  S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}}

def runs_loop12_next0(+r12: Nat, +r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x51: W.Slot, +x52: Bool, h12: @+x50:Nat -> @+x51:W.Slot -> @+x52:Bool -> @k12_field:({Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}) -> @h9:(@+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49)) -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop12_goal(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52), h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +k12_field: {Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}, +test: Bool) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(runs_loop12_next_part4(r9, p1), W.leave(W.listed_within(W.Block{W.Step{W.Get{22n}, piece530()}, piece575()}, W.leave(W.listed_within(W.rounds_left(r12, 32n, W.Step{W.Get{30n}, W.Step{W.Get{31n}, piece438()}}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{S.sum(64n, x50, 1n)}, W.SetAt{29n, W.Long{runs_loop12_next_part3(p3, x49, x50)}, W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{x52}, runs_loop12_next_part5(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x42)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(runs_loop12_next_part4(r9, p1), W.leave(W.listed_within(W.Block{W.Step{W.Get{22n}, piece530()}, piece575()}, W.leave(W.listed_within(W.rounds_left(r12, 32n, W.Step{W.Get{30n}, W.Step{W.Get{31n}, piece438()}}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{S.sum(64n, x50, 1n)}, W.SetAt{29n, W.Long{runs_loop12_next_part3(p3, x49, x50)}, W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{True{}}, runs_loop12_next_part5(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x42)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))) == S.seq(S.seq(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}})), S.seq(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}})), S.choose(S.invert(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))))), S.seq(S.first(S.seq(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}})), S.seq(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}})), S.choose(S.invert(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))))), S.seq(S.second(S.seq(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}})), S.seq(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}})), S.choose(S.invert(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))))), loop0_0(r0, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(S.seq(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}})), S.seq(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}})), S.choose(S.invert(S.choose(S.Good{S.Bit{test}}, loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))))), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case True{}: h12(S.sum(64n, x50, 1n), W.Long{runs_loop12_next_part3(p3, x49, x50)}, True{}, k12_field, h9, h0)
    case False{}: h12(S.sum(64n, x50, 1n), W.Long{runs_loop12_next_part3(p3, x49, x50)}, x52, k12_field, h9, h0)


def runs_loop12_next1(+r12: Nat, +r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x51: W.Slot, +x52: Bool, h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +k12_field: {Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(x42, S.rows(p0)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(x42, S.rows(p0)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{x50}, W.SetAt{29n, W.Rows{data0, 64n, piece736(), p0}, W.SetAt{28n, W.Long{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{True{}}, runs_loop12_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{})) == S.seq(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), S.seq(S.first(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.seq(S.second(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), loop0_0(r0, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  %Equal.sym(Cmp, Nat.cmp(x42, S.rows(p0)), LT{}, k12_field) : {S.choose(S.Good{S.Bit{Cmp.is_ge(_)}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(_)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{x50}, W.SetAt{29n, W.Rows{data0, 64n, piece736(), p0}, W.SetAt{28n, W.Long{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{True{}}, runs_loop12_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{})) == S.seq(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), S.seq(S.first(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.seq(S.second(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), loop0_0(r0, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}
  h9(W.Long{1n+S.rows(x49)}, W.Long{x50}, W.Rows{data0, 64n, piece736(), p0}, B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n)), W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.Flag{True{}}, W.Header{header0, W.Rows{data0, 64n, piece736(), p0}}, x49, h0)


def runs_loop12_next2(+r12: Nat, +r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x51: W.Slot, +x52: Bool, h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +k12_field: {Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(x42, S.rows(p0)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(x42, S.rows(p0)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{8n}, W.SetAt{29n, W.Rows{data0, 64n, piece736(), p0}, W.SetAt{28n, W.Long{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.Unknown{}, W.SetAt{22n, W.Frame{0n}, runs_loop12_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{})) == S.seq(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), S.seq(S.first(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.seq(S.second(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), loop0_0(r0, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  %Equal.sym(Cmp, Nat.cmp(x42, S.rows(p0)), LT{}, k12_field) : {S.choose(S.Good{S.Bit{Cmp.is_ge(_)}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(_)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{8n}, W.SetAt{29n, W.Rows{data0, 64n, piece736(), p0}, W.SetAt{28n, W.Long{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.Unknown{}, W.SetAt{22n, W.Frame{0n}, runs_loop12_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{})) == S.seq(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), S.seq(S.first(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.seq(S.second(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), loop0_0(r0, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}
  h9(W.Long{1n+S.rows(x49)}, W.Long{8n}, W.Rows{data0, 64n, piece736(), p0}, B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n)), W.Unknown{}, W.Frame{0n}, W.Header{header0, W.Rows{data0, 64n, piece736(), p0}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}}), h0)


def runs_loop12_next3(+r12: Nat, +r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x51: W.Slot, +x52: Bool, h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +k12_field: {Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}, +test: Bool) ->
  {S.choose(S.Good{S.Bit{test}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(x42, S.rows(p0)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(x42, S.rows(p0)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{x50}, W.SetAt{29n, W.Rows{data0, 64n, piece736(), p0}, W.SetAt{28n, W.Long{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{test}, runs_loop12_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(x42, S.rows(p0)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(x42, S.rows(p0)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{8n}, W.SetAt{29n, W.Rows{data0, 64n, piece736(), p0}, W.SetAt{28n, W.Long{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.Unknown{}, W.SetAt{22n, W.Frame{0n}, runs_loop12_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{}))) == S.seq(S.choose(S.Good{S.Bit{Bool.not(test)}}, loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))), S.seq(S.first(S.choose(S.Good{S.Bit{Bool.not(test)}}, loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))), S.seq(S.second(S.choose(S.Good{S.Bit{Bool.not(test)}}, loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))), loop0_0(r0, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(S.choose(S.Good{S.Bit{Bool.not(test)}}, loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case True{}: runs_loop12_next1(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52, h9, h0, k12_field)
    case False{}: runs_loop12_next2(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52, h9, h0, k12_field)


def runs_loop12_next4(+r12: Nat, +r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x51: W.Slot, +x52: Bool, h12: @+x50:Nat -> @+x51:W.Slot -> @+x52:Bool -> @k12_field:({Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}) -> @h9:(@+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49)) -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop12_goal(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52), h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +k12_field: {Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}, +test: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.choose(S.Good{S.Bit{x52}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(x42, S.rows(p0)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(x42, S.rows(p0)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{x50}, W.SetAt{29n, W.Rows{data0, 64n, piece736(), p0}, W.SetAt{28n, W.Long{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{x52}, runs_loop12_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(x42, S.rows(p0)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(x42, S.rows(p0)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{8n}, W.SetAt{29n, W.Rows{data0, 64n, piece736(), p0}, W.SetAt{28n, W.Long{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 6n))}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.Unknown{}, W.SetAt{22n, W.Frame{0n}, runs_loop12_next_part2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{}))), S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(runs_loop12_next_part3(p3, x49, x50), B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n)))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(runs_loop12_next_part4(r9, p1), W.leave(W.listed_within(W.Block{W.Step{W.Get{22n}, piece530()}, piece575()}, W.leave(W.listed_within(W.rounds_left(r12, 32n, W.Step{W.Get{30n}, W.Step{W.Get{31n}, piece438()}}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{S.sum(64n, x50, 1n)}, W.SetAt{29n, W.Long{runs_loop12_next_part3(p3, x49, x50)}, W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{x52}, runs_loop12_next_part5(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x42)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop12_next_part0(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(runs_loop12_next_part4(r9, p1), W.leave(W.listed_within(W.Block{W.Step{W.Get{22n}, piece530()}, piece575()}, W.leave(W.listed_within(W.rounds_left(r12, 32n, W.Step{W.Get{30n}, W.Step{W.Get{31n}, piece438()}}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{S.sum(64n, x50, 1n)}, W.SetAt{29n, W.Long{runs_loop12_next_part3(p3, x49, x50)}, W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{True{}}, runs_loop12_next_part5(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x42)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))), S.Fault{})) == S.seq(S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}}), S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}}), S.choose(S.invert(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}})), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42))))), S.seq(S.first(S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}}), S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}}), S.choose(S.invert(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}})), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))))), S.seq(S.second(S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}}), S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}}), S.choose(S.invert(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}})), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))))), loop0_0(r0, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}}), S.seq(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}}), S.choose(S.invert(S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop12_next_part3(p3, x49, x50)}}), S.Good{S.Word{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{True{}}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}), loop0_3(r12, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}, S.Good{S.Bit{x52}}, S.Good{S.Word{S.sum(64n, x50, 1n)}}))), S.Good{S.Bit{x52}})), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x49, Con{S.Scalar{B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n))}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)), loop0_2(r9, S.Modulo{m}, runs_loop12_next_part6(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop12_next_part7(p1, p3, x2, x15), runs_loop12_next_part8(p0, x42)))))), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case LT{}: runs_loop12_next0(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52, h12, h9, h0, k12_field, Cmp.is_eq(Nat.cmp(runs_loop12_next_part3(p3, x49, x50), B.extend(31n, 32n, S.cell(S.row_at(p0, x42), 10n)))))
    case EQ{}: runs_loop12_next3(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52, h9, h0, k12_field, x52)
    case GT{}: runs_loop12_next3(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52, h9, h0, k12_field, x52)


def runs_loop12_level(+r12: Nat, +r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x51: W.Slot, +x52: Bool, h12: @+x50:Nat -> @+x51:W.Slot -> @+x52:Bool -> @k12_field:({Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}) -> @h9:(@+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49)) -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop12_goal(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52), +k12_field: {Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}, h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) ->
  runs_loop12_goal(1n+r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52):
  runs_loop12_next4(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52, h12, h9, h0, k12_field, Nat.cmp(x50, 1n+S.rows(x49)))

def runs_loop12(n: Nat, +r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x42: Nat, +x49: List<&2,List<&2,Nat>>, +x50: Nat, +x51: W.Slot, +x52: Bool, +k12_field: {Nat.cmp(x42, S.rows(p0)) == LT{} : Cmp}, h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop12_goal(n, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52):
  match n:
    case 0n: {==}
    case 1n+ +r12: runs_loop12_level(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52, x50 => x51 => x52 => k12_field => h9 => h0 => runs_loop12(r12, r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, x50, x51, x52, k12_field, h9, h0), k12_field, h9, h0)

def runs_loop9_next_part0(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat) -> W.Locals:
  W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}

def runs_loop9_next_part1(+p0: List<&2, List<&2, Nat>>, +x42: Nat) -> S.Value:
  S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}})

def runs_loop9_next_part2(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>) -> S.Value:
  S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}

def runs_loop9_next_part3(+p1: List<&2, List<&2, Nat>>, +p3: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Row{S.row_at(p1, S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n))}}

def runs_loop9_next0(+r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x39: W.Slot, +x40: W.Slot, +x41: W.Slot, +x42: Nat, +x43: W.Slot, +x44: W.Slot, +x45: W.Slot, +x49: List<&2,List<&2,Nat>>, h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Cmp, +seen: {test == Nat.cmp(x42, S.rows(p0)) : Cmp}) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r0, 32n, piece734(p0, p1))}, W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)})}, W.leave(W.listed_within(W.Block{W.Step{W.Get{22n}, piece530()}, piece575()}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{30n}, W.Step{W.Get{31n}, piece438()}}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{0n}, W.SetAt{29n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{Cmp.is_lt(Z.compare32(S.cell(S.row_at(p0, x42), 10n), 0n))}, W.SetAt{21n, W.Full32{S.cell(S.row_at(p0, x42), 10n)}, runs_loop9_next_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{})) == S.seq(S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.seq(S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}}), S.choose(S.invert(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.seq(S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))), S.seq(S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))))))), S.seq(S.first(S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.seq(S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}}), S.choose(S.invert(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.seq(S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))), S.seq(S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})))))))))), S.seq(S.second(S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.seq(S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}}), S.choose(S.invert(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.seq(S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))), S.seq(S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})))))))))), loop0_0(r0, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(S.seq(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.seq(S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}}), S.choose(S.invert(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.binary_with(S.SignedLt32{}, S.Exact{}, S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.Good{S.Word{0n}}), S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.seq(S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))), S.seq(S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(test), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})))))))))), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case LT{}: runs_loop12(1n+S.rows(p1), r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x42, x49, 0n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, Cmp.is_lt(Z.compare32(S.cell(S.row_at(p0, x42), 10n), 0n)), Equal.sym(Cmp, LT{}, Nat.cmp(x42, S.rows(p0)), seen), h9, h0)
    case EQ{}: {==}
    case GT{}: {==}


def runs_loop9_next1(+r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x39: W.Slot, +x40: W.Slot, +x41: W.Slot, +x42: Nat, +x43: W.Slot, +x44: W.Slot, +x45: W.Slot, +x49: List<&2,List<&2,Nat>>, h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x39), W.SetAt{30n, W.work_local(x40), W.SetAt{29n, W.work_local(x41), W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x43), W.SetAt{22n, W.work_local(x44), W.SetAt{21n, W.work_local(x45), runs_loop9_next_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(x42, S.rows(p0)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(x42, S.rows(p0)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r0, 32n, piece734(p0, p1))}, W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r9, 32n, W.Step{W.Get{28n}, piece642(p1)})}, W.leave(W.listed_within(W.Block{W.Step{W.Get{22n}, piece530()}, piece575()}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{30n}, W.Step{W.Get{31n}, piece438()}}), W.Run{W.SetAt{31n, W.Long{1n+S.rows(x49)}, W.SetAt{30n, W.Long{0n}, W.SetAt{29n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{28n, W.Long{x42}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x49}}, W.SetAt{22n, W.Flag{Cmp.is_lt(Z.compare32(S.cell(S.row_at(p0, x42), 10n), 0n))}, W.SetAt{21n, W.Full32{S.cell(S.row_at(p0, x42), 10n)}, runs_loop9_next_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x49}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Fault{}))) == S.seq(S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.seq(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.seq(runs_loop9_next_part1(p0, x42), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}}), S.choose(S.invert(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.seq(S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))), S.seq(S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))))))), S.Good{S.Pair{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}, S.Word{x42}}}), S.seq(S.first(S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.seq(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.seq(runs_loop9_next_part1(p0, x42), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}}), S.choose(S.invert(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.seq(S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))), S.seq(S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))))))), S.Good{S.Pair{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}, S.Word{x42}}})), S.seq(S.second(S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.seq(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.seq(runs_loop9_next_part1(p0, x42), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}}), S.choose(S.invert(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.seq(S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))), S.seq(S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))))))), S.Good{S.Pair{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}, S.Word{x42}}})), loop0_0(r0, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.seq(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), S.seq(runs_loop9_next_part1(p0, x42), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}}), S.seq(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}}), S.choose(S.invert(loop0_3(1n+S.rows(p1), S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.Good{S.Word{x42}}, S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}}), runs_loop9_next_part1(p0, x42), S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.seq(S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.apply(~S.row_cell, S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 10n)}})), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))), S.seq(S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}})), loop0_2(r9, S.Modulo{m}, runs_loop9_next_part2(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, runs_loop9_next_part3(p1, p3, x2, x15), S.widen32(S.within(Cmp.is_lt(Nat.cmp(x42, S.rows(p0))), S.Good{S.Word{S.cell(S.row_at(p0, x42), 6n)}}))))))))), S.Good{S.Pair{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x49}}, S.Word{x42}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case LT{}: h0(W.work_local(x41), W.Long{x42}, S.sum(64n, x2, 1n), W.work_local(x45), W.work_local(x40), W.work_local(x43), W.work_local(x44), x49, W.work_local(x39))
    case EQ{}: runs_loop9_next0(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49, h9, h0, Nat.cmp(x42, S.rows(p0)), {==})
    case GT{}: runs_loop9_next0(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49, h9, h0, Nat.cmp(x42, S.rows(p0)), {==})


def runs_loop9_level(+r9: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x39: W.Slot, +x40: W.Slot, +x41: W.Slot, +x42: Nat, +x43: W.Slot, +x44: W.Slot, +x45: W.Slot, +x49: List<&2,List<&2,Nat>>, h9: @+x39:W.Slot -> @+x40:W.Slot -> @+x41:W.Slot -> @+x42:Nat -> @+x43:W.Slot -> @+x44:W.Slot -> @+x45:W.Slot -> @+x49:List<&2,List<&2,Nat>> -> @h0:(@+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49), h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) ->
  runs_loop9_goal(1n+r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49):
  runs_loop9_next1(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49, h9, h0, Z.compare(x42, 0n))

def runs_loop9(n: Nat, +r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>, +x39: W.Slot, +x40: W.Slot, +x41: W.Slot, +x42: Nat, +x43: W.Slot, +x44: W.Slot, +x45: W.Slot, +x49: List<&2,List<&2,Nat>>, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) -> runs_loop9_goal(n, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49):
  match n:
    case 0n: {==}
    case 1n+ +r9: runs_loop9_level(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49, x39 => x40 => x41 => x42 => x43 => x44 => x45 => x49 => h0 => runs_loop9(r9, r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x39, x40, x41, x42, x43, x44, x45, x49, h0), h0)

def runs_loop0_next_part0(+p3: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> Nat:
  S.cell(S.row_at(Con{Con{B.low(64n, p3), Nil{}}, x15}, x2), 0n)

def runs_loop0_next_part1(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>) -> W.Code:
  W.Loop{W.Step{W.Get{32n}, W.End{}}, W.rounds_left(r0, 32n, piece734(p0, p1))}

def runs_loop0_next_part2(+p1: List<&2, List<&2, Nat>>, +p3: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> Nat:
  S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 11n)

def runs_loop0_next_part3(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> W.Locals:
  W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n)}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}

def runs_loop0_next_part4(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +x2: Nat, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>) -> W.Locals:
  W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), runs_loop0_next_part3(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}

def runs_loop0_next_part5(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot) -> S.Value:
  S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 8n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 9n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)))))

def runs_loop0_next_part6(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x2: Nat, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot) -> S.Value:
  S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 5n)))}}, runs_loop0_next_part5(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, runs_loop0_next_part5(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{0n}, W.SetAt{28n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{False{}}, runs_loop0_next_part3(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))))

def runs_loop0_next_part7(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>) -> S.Value:
  S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}

def runs_loop0_next_part8(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +x2: Nat, +x15: List<&2,List<&2,Nat>>) -> W.Locals:
  W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{5n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}

def runs_loop0_next0(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{7n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{True{}}}) == S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.Good{S.Bit{True{}}}, loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})) : S.Value}:
  match test:
    case LT{}: {==}
    case EQ{}: h0(W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.Rows{data1, number180(), piece742(), p1}, S.sum(64n, x2, 1n), W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{7n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.work_local(x8), W.work_local(x9), W.work_local(x10), x15, W.work_local(x30))
    case GT{}: h0(W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.Rows{data1, number180(), piece742(), p1}, S.sum(64n, x2, 1n), W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{7n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.work_local(x8), W.work_local(x9), W.work_local(x10), x15, W.work_local(x30))


def runs_loop0_next1(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), runs_loop0_next_part8(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{0n}, W.SetAt{28n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{False{}}, runs_loop0_next_part8(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))) == S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})) : S.Value}:
  match test:
    case LT{}: h0(W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.Rows{data1, number180(), piece742(), p1}, S.sum(64n, x2, 1n), W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{5n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.work_local(x8), W.work_local(x9), W.work_local(x10), x15, W.work_local(x30))
    case EQ{}: runs_loop8(1n+S.rows(p1), r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x30, 0n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, False{}, h0)
    case GT{}: runs_loop8(1n+S.rows(p1), r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, x30, 0n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, False{}, h0)


def runs_loop0_next2(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))) == S.choose(S.Good{S.Bit{test}}, S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})) : S.Value}:
  match test:
    case True{}: runs_loop9(1n+S.rows(p0), r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, W.work_local(x30), W.work_local(x8), W.Long{runs_loop0_next_part0(p3, x2, x15)}, S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n), W.work_local(x9), W.work_local(x10), W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n)}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, x15, h0)
    case False{}: h0(W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.Rows{data1, number180(), piece742(), p1}, S.sum(64n, x2, 1n), W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n)}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.work_local(x8), W.work_local(x9), W.work_local(x10), x15, W.work_local(x30))


def runs_loop0_next3(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),9n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{test}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)))) == S.choose(S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n))}}), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})) : S.Value}:
  match test:
    case True{}:
      %Count.equal(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),9n,sure) : {W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)) == S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}
      runs_loop9(1n+S.rows(p0), r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, W.work_local(x30), W.work_local(x8), W.Long{runs_loop0_next_part0(p3, x2, x15)}, S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n), W.work_local(x9), W.work_local(x10), W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{9n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, x15, h0)
    case False{}: runs_loop0_next2(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n)))


def runs_loop0_next4(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),8n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{test}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 9n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, runs_loop0_next_part4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x9, x10, x15)}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))))) == S.choose(S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n))}}), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})) : S.Value}:
  match test:
    case True{}:
      %Count.equal(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),8n,sure) : {W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)) == S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}
      runs_loop9(1n+S.rows(p0), r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x15, W.work_local(x30), W.work_local(x8), W.Long{runs_loop0_next_part0(p3, x2, x15)}, S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n), W.work_local(x9), W.work_local(x10), W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{8n}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, x15, h0)
    case False{}: runs_loop0_next3(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 9n)), {==})


def runs_loop0_next5(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),5n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, runs_loop0_next_part5(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, runs_loop0_next_part5(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{0n}, W.SetAt{28n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{False{}}, runs_loop0_next_part3(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, x2, x15)}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)))) == S.choose(S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{Cmp.is_ge(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, S.Good{S.Bit{False{}}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 8n))}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n))}}), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}))) : S.Value}:
  match test:
    case True{}:
      %Count.equal(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),5n,sure) : {S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 8n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 9n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(_, 13n)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))))), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{0n}, W.SetAt{28n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{False{}}, W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))) == S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 8n))}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 13n))}}), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}))) : S.Value}
      runs_loop0_next1(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))
    case False{}: runs_loop0_next4(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 8n)), {==})


def runs_loop0_next6(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),7n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.Good{S.Bit{True{}}})) == S.choose(S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, S.Good{S.Bit{False{}}}), S.Good{S.Bit{True{}}}, S.choose(S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 5n))}}, S.Good{S.Bit{Cmp.is_ge(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, S.Good{S.Bit{False{}}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 8n))}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n))}}), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case True{}:
      %Count.equal(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),7n,sure) : {S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(_, 5n)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 8n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 9n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(_, 13n)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))))), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 8n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 9n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(_, 13n)))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(r0, 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Rows{data1, number180(), piece742(), p1}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.Block{W.End{}, W.End{}}, W.leave(W.listed_within(W.rounds_left(1n+S.rows(p0), 32n, W.Step{W.Get{28n}, piece642(p1)}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.work_local(x8), W.SetAt{29n, W.Long{runs_loop0_next_part0(p3, x2, x15)}, W.SetAt{28n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.work_local(x9), W.SetAt{22n, W.work_local(x10), W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n))))), W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(runs_loop0_next_part1(r0, p0, p1), W.leave(W.listed_within(W.Step{W.Br{0n}, W.End{}}, W.leave(W.listed_within(piece659(p0, p1), W.leave(W.listed_within(piece334(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, W.Step{W.Get{29n}, W.Step{W.Get{30n}, piece177()}}), W.Run{W.SetAt{31n, W.work_local(x30), W.SetAt{30n, W.Long{1n+S.rows(x15)}, W.SetAt{29n, W.Long{0n}, W.SetAt{28n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{27n, W.Long{S.sum(64n, x2, 1n)}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.RowBase{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, Con{Con{B.low(64n, p3), Nil{}}, x15}}, W.SetAt{22n, W.Flag{False{}}, W.SetAt{21n, W.Record{Nat.add(data1, Nat.mul(runs_loop0_next_part0(p3, x2, x15), number180())), 0n, W.RowData{number180(), W.Cell{0n, W.Long{_}, W.Cell{8n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, W.Cell{32n, W.Long{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}, W.Cell{88n, W.Long{runs_loop0_next_part2(p1, p3, x2, x15)}, W.Unknown{}}}}}}}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, x15}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)))), S.Good{S.Bit{True{}}}) == S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, S.Good{S.Bit{True{}}}, S.choose(S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 5n))}}, S.Good{S.Bit{Cmp.is_ge(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, S.Good{S.Bit{False{}}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 8n))}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(_, 13n))}}), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}
      runs_loop0_next0(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))
    case False{}: runs_loop0_next5(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 5n)), {==})


def runs_loop0_next7(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n),6n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{True{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 7n)))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.Good{S.Bit{True{}}}))) == S.choose(S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{True{}}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 7n))}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, S.Good{S.Bit{False{}}})), S.Good{S.Bit{True{}}}, S.choose(S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 5n))}}, S.Good{S.Bit{Cmp.is_ge(Z.compare(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n), 0n))}}, S.Good{S.Bit{False{}}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, S.extend_cells(x15, Con{S.Scalar{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 1n)}, Nil{}})}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 8n))}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 13n))}}), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}}), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}, S.Good{S.Word{S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 4n)}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: runs_loop0_next6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 7n)), {==})


def runs_loop0_next8(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 6n))}}, S.Good{S.Bit{True{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 7n)))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.Good{S.Bit{True{}}}))), S.Fault{})) == S.seq(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 0n), S.Good{S.Word{6n}}), S.binary_with(S.And{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 0n), S.Good{S.Word{7n}}), S.binary_with(S.SignedLt{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 11n), S.Good{S.Word{0n}}))), S.Good{S.Bit{True{}}}, S.choose(S.binary_with(S.And{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 0n), S.Good{S.Word{5n}}), S.binary_with(S.SignedGe{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 1n), S.Good{S.Word{0n}})), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.apply(~S.row_cell, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 1n), S.Good{S.PendingRow{Nil{}}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.apply(~S.row_cell, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 1n), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 0n), S.Good{S.Word{8n}}), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 0n), S.Good{S.Word{9n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 0n), S.Good{S.Word{13n}})), S.seq(S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 4n), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 4n)), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 4n))), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 4n))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, runs_loop0_next_part0(p3, x2, x15))}}), 4n))), S.Good{S.Word{S.sum(64n, x2, 1n)}}))))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}))))) : S.Value}:
  match test:
    case LT{}: runs_loop0_next7(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 6n)), {==})
    case EQ{}: {==}
    case GT{}: {==}


def runs_loop0_next9(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(runs_loop0_next_part0(p3, x2, x15), S.rows(p1)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(runs_loop0_next_part0(p3, x2, x15), S.rows(p1)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 6n))}}, S.Good{S.Bit{True{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 7n)))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.Good{S.Bit{True{}}}))), S.Fault{})), S.Fault{})) == S.seq(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{6n}}), S.binary_with(S.And{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{7n}}), S.binary_with(S.SignedLt{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 11n), S.Good{S.Word{0n}}))), S.Good{S.Bit{True{}}}, S.choose(S.binary_with(S.And{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{5n}}), S.binary_with(S.SignedGe{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 1n), S.Good{S.Word{0n}})), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.apply(~S.row_cell, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 1n), S.Good{S.PendingRow{Nil{}}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.apply(~S.row_cell, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 1n), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{8n}}), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{9n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{13n}})), S.seq(S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n)), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n))), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(test), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n))), S.Good{S.Word{S.sum(64n, x2, 1n)}}))))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}))))) : S.Value}:
  match test:
    case LT{}: runs_loop0_next8(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Nat.cmp(runs_loop0_next_part0(p3, x2, x15), S.rows(p1)))
    case EQ{}: {==}
    case GT{}: {==}


def runs_loop0_next10(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30), +test: Bool) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(x2, 1n+S.rows(x15)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15)))}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(runs_loop0_next_part0(p3, x2, x15), S.rows(p1)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(runs_loop0_next_part0(p3, x2, x15), S.rows(p1)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 6n))}}, S.Good{S.Bit{True{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, runs_loop0_next_part0(p3, x2, x15)), 0n), 7n)))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(runs_loop0_next_part2(p1, p3, x2, x15), 0n))}}, runs_loop0_next_part6(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x2, x8, x9, x10, x15, x30), S.Good{S.Bit{True{}}}))), S.Fault{})), S.Fault{}))) == S.choose(S.Good{S.Bit{test}}, S.seq(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{6n}}), S.binary_with(S.And{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{7n}}), S.binary_with(S.SignedLt{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 11n), S.Good{S.Word{0n}}))), S.Good{S.Bit{True{}}}, S.choose(S.binary_with(S.And{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{5n}}), S.binary_with(S.SignedGe{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 1n), S.Good{S.Word{0n}})), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.seq(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}}), S.choose(S.invert(loop0_1(1n+S.rows(p1), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.Good{S.Bit{False{}}}, S.Good{S.Word{0n}})), S.seq(S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.apply(~S.row_cell, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 1n), S.Good{S.PendingRow{Nil{}}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.apply(~S.push_row, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.apply(~S.row_cell, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 1n), S.Good{S.PendingRow{Nil{}}})), S.Good{S.Word{S.sum(64n, x2, 1n)}})), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}})))), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{8n}}), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{9n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 0n), S.Good{S.Word{13n}})), S.seq(S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n), S.seq(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n)), S.seq(S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n))), S.seq(S.second(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.first(loop0_2(1n+S.rows(p0), S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}, S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), S.member(S.apply(~S.index, S.Good{S.Table{p1}}, S.within(Cmp.is_lt(Nat.cmp(x2, 1n+S.rows(x15))), S.Good{S.Word{runs_loop0_next_part0(p3, x2, x15)}})), 4n))), S.Good{S.Word{S.sum(64n, x2, 1n)}}))))), loop0_0(r0, S.Modulo{m}, runs_loop0_next_part7(p0, p1, p2), S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, x15}}}, S.Good{S.Word{S.sum(64n, x2, 1n)}}))))), S.Good{S.Bit{False{}}}) : S.Value}:
  match test:
    case True{}: runs_loop0_next9(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Nat.cmp(x2, 1n+S.rows(x15)))
    case False{}: {==}


def runs_loop0_level(+r0: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot, h0: @+x0:W.Slot -> @+x1:W.Slot -> @+x2:Nat -> @+x3:W.Slot -> @+x8:W.Slot -> @+x9:W.Slot -> @+x10:W.Slot -> @+x15:List<&2,List<&2,Nat>> -> @+x30:W.Slot -> runs_loop0_goal(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30)) ->
  runs_loop0_goal(1n+r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30):
  runs_loop0_next10(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, h0, Cmp.is_lt(Z.compare(x2, 1n+S.rows(x15))))

def runs_loop0(n: Nat, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +x0: W.Slot, +x1: W.Slot, +x2: Nat, +x3: W.Slot, +x8: W.Slot, +x9: W.Slot, +x10: W.Slot, +x15: List<&2,List<&2,Nat>>, +x30: W.Slot) -> runs_loop0_goal(n, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30):
  match n:
    case 0n: {==}
    case 1n+ +r0: runs_loop0_level(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30, x0 => x1 => x2 => x3 => x8 => x9 => x10 => x15 => x30 => runs_loop0(r0, p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, x0, x1, x2, x3, x8, x9, x10, x15, x30))

def runs_start_part0(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat) -> W.Locals:
  W.SetAt{28n, W.Long{8n}, W.SetAt{27n, W.Long{0n}, W.SetAt{26n, W.Unknown{}, W.SetAt{25n, W.Unknown{}, W.SetAt{24n, W.Unknown{}, W.SetAt{23n, W.Unknown{}, W.SetAt{22n, W.Unknown{}, W.SetAt{21n, W.Frame{0n}, W.SetAt{20n, W.Listed{W.ListChannels{}}, W.SetAt{19n, W.Flag{False{}}, W.SetAt{18n, W.Listed{W.ListChannels{}}, W.SetAt{17n, W.Listed{W.ListChannels{}}, W.SetAt{16n, W.Listed{W.ListChannels{}}, W.SetAt{15n, W.Flag{False{}}, W.SetAt{14n, W.Listed{W.ListChannels{}}, W.SetAt{13n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.SetAt{12n, W.Listed{W.ListChannels{}}, W.SetAt{11n, W.Listed{W.ListChannels{}}, W.SetAt{10n, W.Listed{W.ListChannels{}}, W.SetAt{9n, W.Listed{W.ListChannels{}}, W.SetAt{8n, W.Frame{0n}, W.SetAt{7n, W.Saved{}, W.SetAt{6n, W.Listed{W.ListChannels{}}, W.SetAt{5n, W.Frame{0n}, W.SetAt{4n, W.Unknown{}, W.SetAt{3n, W.Unknown{}, W.SetAt{2n, W.Unknown{}, W.SetAt{1n, W.Long{B.low(64n, p3)}, W.SetAt{0n, piece751(p0, p1, p2, record, data0, header0, data1, header1, data2, header2), W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def runs_start_part1(+p2: List<&2, List<&2, Nat>>, +p3: Nat) -> S.Value:
  S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2))), S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}})

def runs_start_part2(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat) -> S.Value:
  S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(B.low(64n, p3), 0n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}})

def runs_start0(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +test: Bool, +sure: {Nat.is_eq(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n),0n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{test}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}) == S.choose(S.Good{S.Bit{Bool.not(test)}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}, loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})) : S.Value}:
  match test:
    case True{}:
      %Count.equal(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n),0n,sure) : {W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)) == loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}) : S.Value}
      runs_loop0(1n+S.rows(p1), p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, W.Long{B.low(64n, p3)}, W.Long{8n}, 0n, W.Frame{0n}, W.Unknown{}, W.Unknown{}, W.Unknown{}, Nil{}, W.Unknown{})
    case False{}: {==}


def runs_start1(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +inside: Bool, +hi: Cmp, valid: H.Covered(inside,GT{},hi)) ->
  {S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(hi))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{inside}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})) == S.choose(S.Good{S.Bit{Cmp.is_lt(hi)}}, S.seq(S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(inside, S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.choose(S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(inside, S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(inside, S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})) : S.Value}:
  match inside hi:
    case True{} LT{}: runs_start0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n)), {==})
    case True{} EQ{}: runs_loop0(1n+S.rows(p1), p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, W.Unknown{}, W.Long{8n}, 0n, W.Frame{0n}, W.Unknown{}, W.Unknown{}, W.Unknown{}, Nil{}, W.Unknown{})
    case True{} GT{}: runs_loop0(1n+S.rows(p1), p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, W.Unknown{}, W.Long{8n}, 0n, W.Frame{0n}, W.Unknown{}, W.Unknown{}, W.Unknown{}, Nil{}, W.Unknown{})
    case False{} LT{}: Empty.absurd({S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(LT{}))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})) == S.choose(S.Good{S.Bit{Cmp.is_lt(LT{})}}, S.seq(S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(False{}, S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.choose(S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(False{}, S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(False{}, S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})) : S.Value},valid)
    case False{} EQ{}: runs_loop0(1n+S.rows(p1), p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, W.Unknown{}, W.Long{8n}, 0n, W.Frame{0n}, W.Unknown{}, W.Unknown{}, W.Unknown{}, Nil{}, W.Unknown{})
    case False{} GT{}: runs_loop0(1n+S.rows(p1), p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, W.Unknown{}, W.Long{8n}, 0n, W.Frame{0n}, W.Unknown{}, W.Unknown{}, W.Unknown{}, Nil{}, W.Unknown{})


def runs_start2(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +sign0: {Cmp.is_lt(Z.compare(B.low(64n, p3), 0n)) == False{} : Bool}, +test: Bool) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{}))) == S.choose(S.Good{S.Bit{test}}, S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})), S.Good{S.Bit{False{}}}) : S.Value}:
  match test:
    case True{}: runs_start1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2))), Z.compare(B.low(64n, p3), S.rows(p2)), covered_sign(B.low(64n, p3),S.rows(p2),sign0))
    case False{}: {==}


def runs_start3(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +sign0: {Cmp.is_lt(Z.compare(B.low(64n, p3), 0n)) == False{} : Bool}, +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, B.low(64n, p3)), 0n),9n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{test}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})))) == S.choose(S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n))}}), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})), S.Good{S.Bit{False{}}}) : S.Value}:
  match test:
    case True{}:
      %Count.equal(S.cell(S.row_at(p1, B.low(64n, p3)), 0n),9n,sure) : {S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})) == S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})) : S.Value}
      runs_start1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2))), Z.compare(B.low(64n, p3), S.rows(p2)), covered_sign(B.low(64n, p3),S.rows(p2),sign0))
    case False{}: runs_start2(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, sign0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))


def runs_start4(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +sign0: {Cmp.is_lt(Z.compare(B.low(64n, p3), 0n)) == False{} : Bool}, +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, B.low(64n, p3)), 0n),8n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{test}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{}))))) == S.choose(S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n))}}), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})), S.Good{S.Bit{False{}}}) : S.Value}:
  match test:
    case True{}:
      %Count.equal(S.cell(S.row_at(p1, B.low(64n, p3)), 0n),8n,sure) : {S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})) == S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})) : S.Value}
      runs_start1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2))), Z.compare(B.low(64n, p3), S.rows(p2)), covered_sign(B.low(64n, p3),S.rows(p2),sign0))
    case False{}: runs_start3(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, sign0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n)), {==})


def runs_start5(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +sign0: {Cmp.is_lt(Z.compare(B.low(64n, p3), 0n)) == False{} : Bool}, +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, B.low(64n, p3)), 0n),5n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{test}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})))))) == S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n))}}), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})), S.Good{S.Bit{False{}}}) : S.Value}:
  match test:
    case True{}:
      %Count.equal(S.cell(S.row_at(p1, B.low(64n, p3)), 0n),5n,sure) : {S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})) == S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})) : S.Value}
      runs_start1(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2))), Z.compare(B.low(64n, p3), S.rows(p2)), covered_sign(B.low(64n, p3),S.rows(p2),sign0))
    case False{}: runs_start4(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, sign0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n)), {==})


def runs_start6(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +sign0: {Cmp.is_lt(Z.compare(B.low(64n, p3), 0n)) == False{} : Bool}, +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, B.low(64n, p3)), 0n),7n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 5n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})))))), S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, B.low(64n, p3)), 11n), 0n))}}) == S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, B.low(64n, p3)), 11n), 0n))}}, S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 5n))}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n))}}), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})), S.Good{S.Bit{False{}}})) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: runs_start5(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, sign0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 5n)), {==})


def runs_start7(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +sign0: {Cmp.is_lt(Z.compare(B.low(64n, p3), 0n)) == False{} : Bool}, +test: Bool, +sure: {Nat.is_eq(S.cell(S.row_at(p1, B.low(64n, p3)), 0n),6n) == test : Bool}) ->
  {S.choose(S.Good{S.Bit{Bool.not(test)}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 7n)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 5n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})))))), S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, B.low(64n, p3)), 11n), 0n))}}), S.Good{S.Bit{True{}}}) == S.choose(S.Good{S.Bit{test}}, S.Good{S.Bit{True{}}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 7n))}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, B.low(64n, p3)), 11n), 0n))}}, S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 5n))}}, S.Good{S.Bit{True{}}}, S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n))}}), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})), S.Good{S.Bit{False{}}}))) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: runs_start6(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, sign0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 7n)), {==})


def runs_start8(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +sign0: {Cmp.is_lt(Z.compare(B.low(64n, p3), 0n)) == False{} : Bool}, +test: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(test)}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(test)}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 6n)))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 7n)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 5n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})))))), S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, B.low(64n, p3)), 11n), 0n))}}), S.Good{S.Bit{True{}}}), S.Fault{})) == S.seq(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{6n}}), S.Good{S.Bit{True{}}}, S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{7n}}), S.binary_with(S.SignedLt{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 11n), S.Good{S.Word{0n}}), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{5n}}), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{8n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{9n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(test), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{13n}})), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}})), S.Good{S.Bit{False{}}})))) : S.Value}:
  match test:
    case LT{}: runs_start7(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, sign0, Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 6n)), {==})
    case EQ{}: {==}
    case GT{}: {==}


def runs_start9(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat, +lo: Cmp, +sign0: {Cmp.is_lt(Z.compare(B.low(64n, p3), 0n)) == Cmp.is_lt(lo) : Bool}) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(lo)}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(B.low(64n, p3), S.rows(p1)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1)))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 6n)))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 7n)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 5n))}}, S.choose(S.Good{S.Bit{Cmp.is_ge(lo)}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}}), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}, S.choose(S.Good{S.Bit{Cmp.is_ge(lo)}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}}), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}, S.choose(S.Good{S.Bit{Cmp.is_ge(lo)}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}}), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Cmp.is_ge(lo)}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(W.rounds_left(1n+S.rows(p1), 32n, piece734(p0, p1)), W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}}))))), S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, B.low(64n, p3)), 11n), 0n))}}), S.Good{S.Bit{True{}}}), S.Fault{})), S.Good{S.Bit{False{}}}) == S.choose(S.Good{S.Bit{Cmp.is_lt(lo)}}, S.Good{S.Bit{False{}}}, S.seq(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{6n}}), S.Good{S.Bit{True{}}}, S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{7n}}), S.binary_with(S.SignedLt{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 11n), S.Good{S.Word{0n}}), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{5n}}), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{8n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{9n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{13n}})), S.choose(S.Good{S.Bit{Cmp.is_lt(lo)}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(runs_start_part1(p2, p3), S.choose(S.binary_with(S.Ne{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, runs_start_part1(p2, p3), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), S.Good{S.Bit{False{}}}))))) : S.Value}:
  match lo:
    case LT{}: {==}
    case EQ{}: runs_start8(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, sign0, Nat.cmp(B.low(64n, p3), S.rows(p1)))
    case GT{}: runs_start8(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, sign0, Nat.cmp(B.low(64n, p3), S.rows(p1)))


def runs_value(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat) -> S.Value:
  S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), 0n))}}, S.Good{S.Bit{False{}}}, S.seq(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{6n}}), S.Good{S.Bit{True{}}}, S.choose(S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{7n}}), S.binary_with(S.SignedLt{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 11n), S.Good{S.Word{0n}}), S.choose(S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Or{}, S.Exact{}, S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{5n}}), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{8n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{9n}})), S.binary_with(S.Eq{}, S.Exact{}, S.member(S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1))), S.Good{S.Row{S.row_at(p1, B.low(64n, p3))}}), 0n), S.Good{S.Word{13n}})), S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), 0n))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2)))}}, S.seq(S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2))), S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.choose(S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2))), S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.Good{S.Word{0n}}), S.binary_with(S.Eq{}, S.Exact{}, S.binary_with(S.BitAnd{64n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2))), S.Good{S.Word{S.cell(S.row_at(p2, B.low(64n, p3)), 0n)}}), S.Good{S.Word{3n}}), S.Good{S.Word{2n}}), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), loop0_0(1n+S.rows(p1), S.Modulo{m}, S.Good{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}}, S.Good{S.Word{B.low(64n, p3)}}, S.Good{S.Table{Con{Con{B.low(64n, p3), Nil{}}, Nil{}}}}, S.Good{S.Word{0n}}))), S.Good{S.Bit{False{}}})))))

def runs_source(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat) ->
  {dispatch(p1, S.bits64(p3), ends(S.Modulo{m}, tables_in(p0, p1, p2), S.Good{S.Word{S.bits64(p3)}})) == runs_value(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m) : S.Value}:
  {==}

# Keep the loop schedule as one argument while executing the caller prologue.
# Each distinct exit that hands off to the same loop uses that schedule.
def marked(+rounds: W.Code) -> W.Code:
  W.Step{W.ReadFrame{},
    W.Step{W.Tee{5n},
    W.Step{W.Small32{24n},
    W.Step{W.Add32{},
    W.Step{W.Tee{6n},
    W.Step{W.Get{5n},
    W.Step{W.Lt32{},
    W.Step{W.Get{6n},
    W.Step{W.ReadLimit{},
    W.Step{W.Gt32{},
    W.Step{W.Or32{},
    W.IfVoid{W.Step{W.Large32{W.Groups{45n, 12n}},
    W.Step{W.Abort{W.Groups{8n, 24n}},
    W.End{}}},
    W.Step{W.Get{6n},
    W.Step{W.Pages{},
    W.Step{W.Small32{16n},
    W.Step{W.Shl32{},
    W.Step{W.Gt32{},
    W.IfVoid{W.Step{W.Get{6n},
    W.Step{W.Small32{16n},
    W.Step{W.Shr32{},
    W.Step{W.Get{6n},
    W.Step{W.Mask16{},
    W.Step{W.And32{},
    W.Step{W.Eqz32{},
    W.Step{W.Eqz32{},
    W.Step{W.Add32{},
    W.Step{W.Pages{},
    W.Step{W.Sub32{},
    W.Step{W.Grow{},
    W.Step{W.MinusOne{},
    W.Step{W.Eq32{},
    W.IfVoid{W.Step{W.Large32{W.Groups{45n, 12n}},
    W.Step{W.Abort{W.Groups{3n, 24n}},
    W.End{}}},
    W.End{}}}}}}}}}}}}}}}},
    W.Step{W.Get{6n},
    W.Step{W.WriteFrame{},
    W.Step{W.ReadChannels{},
    W.Step{W.Set{6n},
    W.Step{W.ReadSP{},
    W.Step{W.Set{7n},
    W.Step{W.Get{5n},
    W.Step{W.Set{8n},
    W.Block{W.Step{W.ReadChannels{},
    W.Step{W.Set{9n},
    W.Block{W.Step{W.Get{1n},
    W.Step{W.Const64{0n},
    W.Step{W.GeS64{},
    W.Step{W.BrIf{0n},
    W.Step{W.False32{},
    W.Step{W.Set{2n},
    W.Step{W.Br{1n},
    W.End{}}}}}}}},
    W.Step{W.Get{0n},
    W.Step{W.Large32{W.Groups{118n, 2n}},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{20n},
    W.Step{W.Add32{},
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load32{0n},
    W.Step{W.Small32{24n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Tee{10n},
    W.Step{W.Load32{20n},
    W.Step{W.Eqz32{},
    W.If64{W.Step{W.Get{10n},
    W.Step{W.Load64{},
    W.End{}}}, W.Step{W.Get{10n},
    W.Step{W.Large32{W.Groups{47n, 12n}},
    W.Step{W.DeadCall{W.Groups{127n, 23n}},
    W.End{}}}},
    W.Step{W.Set{27n},
    W.Step{W.Get{1n},
    W.Step{W.Get{27n},
    W.Step{W.Count64{},
    W.Step{W.Shr64{},
    W.Step{W.Ge64{},
    W.IfVoid{W.Step{W.Large32{W.Groups{47n, 12n}},
    W.Step{W.Abort{W.Groups{4n, 24n}},
    W.End{}}},
    W.Step{W.Get{27n},
    W.Step{W.Wrap64{},
    W.Step{W.Get{1n},
    W.Step{W.Wrap64{},
    W.Step{W.Small32{180n},
    W.Step{W.Mul32{},
    W.Step{W.Add32{},
    W.Step{W.Set{10n},
    W.Block{W.Step{W.Get{10n},
    W.Step{W.Small32{180n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load64{},
    W.Step{W.Const64{6n},
    W.Step{W.Ne64{},
    W.Step{W.BrIf{0n},
    W.Step{W.True32{},
    W.Step{W.Set{2n},
    W.Step{W.Br{1n},
    W.End{}}}}}}}}}}}}}}},
    W.Block{W.Step{W.Get{10n},
    W.Step{W.Small32{180n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load64{},
    W.Step{W.Const64{7n},
    W.Step{W.Ne64{},
    W.Step{W.BrIf{0n},
    W.Step{W.Get{10n},
    W.Step{W.Small32{180n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{88n},
    W.Step{W.Add32{},
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load64{},
    W.Step{W.Const64{0n},
    W.Step{W.LtS64{},
    W.Step{W.Set{2n},
    W.Step{W.Br{1n},
    W.End{}}}}}}}}}}}}}}}}}}}}}}}}}},
    W.Step{W.ReadChannels{},
    W.Step{W.Set{11n},
    W.Block{W.Block{W.Step{W.Get{10n},
    W.Step{W.Small32{180n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load64{},
    W.Step{W.Const64{5n},
    W.Step{W.Eq64{},
    W.Step{W.BrIf{0n},
    W.Step{W.Get{10n},
    W.Step{W.Small32{180n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load64{},
    W.Step{W.Const64{8n},
    W.Step{W.Eq64{},
    W.Step{W.BrIf{0n},
    W.Step{W.Get{10n},
    W.Step{W.Small32{180n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load64{},
    W.Step{W.Const64{9n},
    W.Step{W.Eq64{},
    W.Step{W.BrIf{0n},
    W.Step{W.Get{10n},
    W.Step{W.Small32{180n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load64{},
    W.Step{W.Const64{13n},
    W.Step{W.Ne64{},
    W.Step{W.BrIf{1n},
    W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    W.Step{W.ReadChannels{},
    W.Step{W.Set{10n},
    W.Step{W.ReadChannels{},
    W.Step{W.Set{12n},
    W.Step{W.Get{0n},
    W.Step{W.Set{13n},
    W.Step{W.Get{1n},
    W.Step{W.Set{27n},
    W.Step{W.ReadChannels{},
    W.Step{W.Set{14n},
    W.Step{W.ReadAliases{},
    W.Step{W.Set{15n},
    W.Block{W.Step{W.ReadChannels{},
    W.Step{W.Set{16n},
    W.Block{W.Step{W.Get{27n},
    W.Step{W.Const64{0n},
    W.Step{W.GeS64{},
    W.Step{W.BrIf{0n},
    W.Step{W.False32{},
    W.Step{W.Set{3n},
    W.Step{W.Get{14n},
    W.Step{W.WriteChannels{},
    W.Step{W.Get{15n},
    W.Step{W.RestoreAliases{},
    W.Step{W.Br{1n},
    W.End{}}}}}}}}}}}},
    W.Block{W.Step{W.Get{27n},
    W.Step{W.Get{13n},
    W.Step{W.Large32{W.Groups{118n, 2n}},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{96n},
    W.Step{W.Add32{},
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load32{0n},
    W.Step{W.Small32{24n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Tee{17n},
    W.Step{W.Load32{20n},
    W.Step{W.Eqz32{},
    W.If64{W.Step{W.Get{17n},
    W.Step{W.Load64{},
    W.End{}}}, W.Step{W.Get{17n},
    W.Step{W.Large32{W.Groups{55n, 12n}},
    W.Step{W.DeadCall{W.Groups{127n, 23n}},
    W.End{}}}},
    W.Step{W.Count64{},
    W.Step{W.Shr64{},
    W.Step{W.LtS64{},
    W.Step{W.Eqz32{},
    W.Step{W.BrIf{0n},
    W.Step{W.Get{13n},
    W.Step{W.Large32{W.Groups{118n, 2n}},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{96n},
    W.Step{W.Add32{},
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Small32{4n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load32{0n},
    W.Step{W.Small32{24n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Tee{17n},
    W.Step{W.Load32{20n},
    W.Step{W.Eqz32{},
    W.If64{W.Step{W.Get{17n},
    W.Step{W.Load64{},
    W.End{}}}, W.Step{W.Get{17n},
    W.Step{W.Large32{W.Groups{56n, 12n}},
    W.Step{W.DeadCall{W.Groups{127n, 23n}},
    W.End{}}}},
    W.Step{W.Set{28n},
    W.Step{W.Get{27n},
    W.Step{W.Set{29n},
    W.Step{W.Get{28n},
    W.Step{W.Wrap64{},
    W.Step{W.Get{29n},
    W.Step{W.Wrap64{},
    W.Step{W.Small32{3n},
    W.Step{W.Shl32{},
    W.Step{W.Add32{},
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Load64{},
    W.Step{W.Const64{3n},
    W.Step{W.And64{},
    W.Step{W.Set{28n},
    W.Block{W.Step{W.Get{28n},
    W.Step{W.Const64{0n},
    W.Step{W.Eq64{},
    W.Step{W.BrIf{0n},
    W.Step{W.Get{28n},
    W.Step{W.Const64{2n},
    W.Step{W.Eq64{},
    W.Step{W.Set{3n},
    W.Step{W.Get{14n},
    W.Step{W.WriteChannels{},
    W.Step{W.Get{15n},
    W.Step{W.RestoreAliases{},
    W.Step{W.Br{2n},
    W.End{}}}}}}}}}}}}}},
    W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    W.Step{W.ReadChannels{},
    W.Step{W.Set{17n},
    W.Step{W.ReadChannels{},
    W.Step{W.Set{18n},
    W.Step{W.ReadAliases{},
    W.Step{W.Set{19n},
    W.Block{W.Step{W.ReadChannels{},
    W.Step{W.Set{20n},
    W.Step{W.Get{8n},
    W.Step{W.Tee{21n},
    W.Step{W.Set{22n},
    W.Step{W.OpenList{22n, 21n, 23n, 24n, 22n, 28n, 1n, [62n, 12n], W.Groups{5n, 24n}, W.Groups{3n, 24n}, W.Groups{2n, 24n}},
    W.Step{W.Get{21n},
    W.Step{W.Small32{4n},
    W.Call{W.Groups{124n, 23n}, 2n, T.callee3068(),
    W.Step{W.ListReady{21n, 22n, 23n},
    W.Step{W.Const64{8n},
    W.Step{W.Set{28n},
    W.Step{W.Get{21n},
    W.Step{W.Load32{8n},
    W.Step{W.Tee{22n},
    W.Step{W.Load32{0n},
    W.Step{W.Tee{23n},
    W.Step{W.Get{22n},
    W.Step{W.Load32{8n},
    W.Step{W.Lt32{},
    W.Step{W.Get{23n},
    W.Step{W.Get{22n},
    W.Step{W.Gt32{},
    W.Step{W.Or32{},
    W.Step{W.Get{28n},
    W.Step{W.Get{22n},
    W.Step{W.Get{23n},
    W.Step{W.Sub32{},
    W.Step{W.Extend32{},
    W.Step{W.Gt64{},
    W.Step{W.Or32{},
    W.IfVoid{W.Step{W.Large32{W.Groups{62n, 12n}},
    W.Step{W.Abort{W.Groups{2n, 24n}},
    W.End{}}},
    W.Step{W.Get{23n},
    W.Step{W.Get{28n},
    W.Step{W.Wrap64{},
    W.Step{W.Add32{},
    W.Step{W.Tee{22n},
    W.Step{W.Pages{},
    W.Step{W.Small32{16n},
    W.Step{W.Shl32{},
    W.Step{W.Gt32{},
    W.IfVoid{W.Step{W.Get{22n},
    W.Step{W.Small32{16n},
    W.Step{W.Shr32{},
    W.Step{W.Get{22n},
    W.Step{W.Mask16{},
    W.Step{W.And32{},
    W.Step{W.Eqz32{},
    W.Step{W.Eqz32{},
    W.Step{W.Add32{},
    W.Step{W.Pages{},
    W.Step{W.Sub32{},
    W.Step{W.Grow{},
    W.Step{W.MinusOne{},
    W.Step{W.Eq32{},
    W.IfVoid{W.Step{W.Large32{W.Groups{62n, 12n}},
    W.Step{W.Abort{W.Groups{3n, 24n}},
    W.End{}}},
    W.End{}}}}}}}}}}}}}}}},
    W.Step{W.Get{21n},
    W.Step{W.Load32{8n},
    W.Step{W.Load32{0n},
    W.Step{W.Set{23n},
    W.Step{W.Get{23n},
    W.Step{W.Small32{8n},
    W.Call{W.Groups{125n, 23n}, 2n, T.callee3069(),
    W.Step{W.Get{27n},
    W.Step{W.Store64{},
    W.Step{W.Get{21n},
    W.Step{W.Load32{8n},
    W.Step{W.Get{22n},
    W.Step{W.Store32{0n},
    W.Step{W.Const64{0n},
    W.Step{W.Set{27n},
    W.Block{W.round_mark(32n,rounds),
    W.Step{W.False32{},
    W.Step{W.Set{4n},
    W.Step{W.Get{18n},
    W.Step{W.WriteChannels{},
    W.Step{W.Get{19n},
    W.Step{W.RestoreAliases{},
    W.Step{W.Br{0n},
    W.Step{W.Get{20n},
    W.Step{W.WriteChannels{},
    W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    W.Step{W.Get{4n},
    W.Step{W.Set{3n},
    W.Step{W.Get{14n},
    W.Step{W.WriteChannels{},
    W.Step{W.Get{15n},
    W.Step{W.RestoreAliases{},
    W.Step{W.Br{0n},
    W.Step{W.Get{17n},
    W.Step{W.WriteChannels{},
    W.Step{W.Get{16n},
    W.Step{W.WriteChannels{},
    W.End{}}}}}}}}}}}}}}}}}}}}}}},
    W.Step{W.Get{3n},
    W.Step{W.Set{2n},
    W.Step{W.Br{1n},
    W.Step{W.Get{12n},
    W.Step{W.WriteChannels{},
    W.Step{W.Get{10n},
    W.Step{W.WriteChannels{},
    W.End{}}}}}}}}}}}}}}}}}}}}}},
    W.Step{W.Get{11n},
    W.Step{W.WriteChannels{},
    W.Step{W.False32{},
    W.Step{W.Set{2n},
    W.Step{W.Br{0n},
    W.Step{W.Get{9n},
    W.Step{W.WriteChannels{},
    W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    W.Step{W.Get{6n},
    W.Step{W.WriteChannels{},
    W.Step{W.Get{7n},
    W.Step{W.WriteSP{},
    W.Step{W.Get{5n},
    W.Step{W.WriteFrame{},
    W.Step{W.Get{2n},
    W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def begin(+ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.work_state(W.ListBefore{},Nil{},0n,W.Unknown{},W.prepare(ls,W.initial(W.get(ls,0n))))}

def observe(+code: W.Code, +ls: W.Locals, +m: Nat, +budget: Nat) -> S.Value:
  W.observe_list(W.listed_within(code,begin(ls),m,budget))

def entered_machine(+rounds: W.Code, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat) -> S.Value:
  S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(B.low(64n, p3), 0n))}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(B.low(64n, p3), S.rows(p1)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p1)))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 6n)))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 7n)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 5n))}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(B.low(64n, p3), 0n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(rounds, W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(rounds, W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}}), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 8n))}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(B.low(64n, p3), 0n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(rounds, W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(rounds, W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}}), S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 9n))}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(B.low(64n, p3), 0n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(rounds, W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(rounds, W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}}), S.choose(S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(S.cell(S.row_at(p1, B.low(64n, p3)), 0n), 13n)))}}, S.Good{S.Bit{False{}}}, S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(B.low(64n, p3), 0n))}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(B.low(64n, p3), S.rows(p2))))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(rounds, W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Unknown{}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(B.low(64n, p3), S.rows(p2)))}}, S.choose(S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 0n))}}, W.observe_list(W.listed_within(W.Step{W.Get{6n}, piece5()}, W.leave(W.listed_within(W.Step{W.Get{11n}, piece12()}, W.leave(W.listed_within(W.Step{W.Get{3n}, piece18()}, W.leave(W.listed_within(W.Step{W.Get{4n}, W.Step{W.Set{3n}, piece27()}}, W.leave(W.listed_within(piece37(), W.leave(W.listed_within(rounds, W.Run{W.SetAt{31n, W.Unknown{}, W.SetAt{30n, W.Unknown{}, W.SetAt{29n, W.Long{B.low(64n, p3)}, runs_start_part0(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2)}}}, W.EmptyStack{}, W.Stores{W.Revising{W.Listed{W.ListOpen{0n}}, Con{Con{B.low(64n, p3), Nil{}}, Nil{}}, 0n, W.Frame{0n}}, W.Copying{W.Saved{}, 24n, W.Unknown{}}}}, m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), m, 48n)), S.Good{S.Bit{Cmp.is_eq(Nat.cmp(B.masked(64n, S.cell(S.row_at(p2, B.low(64n, p3)), 0n), 3n), 2n))}}), S.Fault{})), S.Good{S.Bit{False{}}}))))), S.Good{S.Bit{Cmp.is_lt(Z.compare(S.cell(S.row_at(p1, B.low(64n, p3)), 11n), 0n))}}), S.Good{S.Bit{True{}}}), S.Fault{})), S.Good{S.Bit{False{}}})

def begun_machine(+rounds: W.Code, +p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat) ->
  {observe(marked(rounds),T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2),m,48n) == entered_machine(rounds,p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m) : S.Value}:
  {==}


def valid_program() -> {W.work_shape(T.code(),W.NoCallee{}) == True{} : Bool}:
  {==}

def reservation() -> {W.allowance(T.code()) == 48n : Nat}:
  {==}

def listed_rounds(+p0: List<&2,List<&2,Nat>>, +p1: List<&2,List<&2,Nat>>) -> W.Code:
  W.rounds_left(1n+S.rows(p1),32n,piece734(p0,p1))

def scheduled(+p0: List<&2,List<&2,Nat>>, +p1: List<&2,List<&2,Nat>>) ->
  {W.with_trips(T.code(),32n,W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}}, W.NoCallee{}) == marked(listed_rounds(p0,p1)) : W.Code}:
  {==}

# The enclosing work-list check and quota are independent of any input.
def scheduled_run(+program: W.Code, +ls: W.Locals, +m: Nat, +trips: W.Trips, +ready: W.Code,
                  ok: {W.work_shape(program,W.NoCallee{}) == True{} : Bool},
                  quota: {W.allowance(program) == 48n : Nat},
                  same: {W.with_trips(program,32n,trips,W.NoCallee{}) == ready : W.Code}) ->
  {W.listing(program,ls,m,32n,trips,W.NoCallee{}) == observe(ready,ls,m,48n) : S.Value}:
  +code = W.with_trips(program,32n,trips,W.NoCallee{})
  +size = W.allowance(program)
  %Equal.sym(Bool,W.work_shape(program,W.NoCallee{}),True{},ok) :
    {Bool.pick(S.Value,_,observe(code,ls,m,size),S.Fault{}) == observe(ready,ls,m,48n) : S.Value}
  %Equal.sym(Nat,size,48n,quota) :
    {observe(code,ls,m,_) == observe(ready,ls,m,48n) : S.Value}
  %Equal.sym(W.Code,code,ready,same) :
    {observe(_,ls,m,48n) == observe(ready,ls,m,48n) : S.Value}
  {==}

def loaded_machine(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat) ->
  {W.listing(T.code(), T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2), m, 32n, W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}}, W.NoCallee{}) == observe(marked(listed_rounds(p0,p1)),T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2),m,48n) : S.Value}:
  scheduled_run(T.code(),T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2),m,
    W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}},marked(listed_rounds(p0,p1)),valid_program(),reservation(),scheduled(p0,p1))

def presented_machine(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat) ->
  {W.listing(T.code(), T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2), m, 32n, W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}}, W.NoCallee{}) == entered_machine(listed_rounds(p0,p1),p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m) : S.Value}:
  Equal.trans(S.Value,W.listing(T.code(), T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2), m, 32n, W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}}, W.NoCallee{}),observe(marked(listed_rounds(p0,p1)),T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2),m,48n),entered_machine(listed_rounds(p0,p1),p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m),
    loaded_machine(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m),
    begun_machine(listed_rounds(p0,p1),p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m))

def runs(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +header2: Nat, +m: Nat) ->
  {W.listing(T.code(), T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2), m, 32n, W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}}, W.NoCallee{}) == dispatch(p1, S.bits64(p3), ends(S.Modulo{m}, tables_in(p0, p1, p2), S.Good{S.Word{S.bits64(p3)}})) : S.Value}:
  %Equal.sym(S.Value,dispatch(p1, S.bits64(p3), ends(S.Modulo{m}, tables_in(p0, p1, p2), S.Good{S.Word{S.bits64(p3)}})),runs_value(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m),runs_source(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m)) :
    {W.listing(T.code(), T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2), m, 32n, W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}}, W.NoCallee{}) == _ : S.Value}
  %Equal.sym(S.Value,W.listing(T.code(), T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2), m, 32n, W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}}, W.NoCallee{}),entered_machine(listed_rounds(p0,p1),p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m),presented_machine(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m)) :
    {_ == runs_value(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m) : S.Value}
  runs_start9(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m, Z.compare(B.low(64n, p3), 0n), {==})


def T.execution(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +record = record
  +data0 = data0
  +header0 = header0
  +data1 = data1
  +header1 = header1
  +data2 = data2
  +header2 = header2
  +m = m
  %translation(m,p0,p1,p2,p3) :
    {W.listing(T.code(), T.inputs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2), m, 32n, W.Trip{1n+S.rows(p1), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.Trip{1n+S.rows(p0), W.Trip{1n+S.rows(p1), W.NoTrips{}, W.NoTrips{}}, W.NoTrips{}}}, W.NoTrips{}}, W.NoCallee{}) == _ : S.Value}
  runs(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m)
