import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./NestSpec.bend as L
import ./NestModel.bend as N
import ./HeapSpec.bend as H

def cursor(at: H.Place) -> S.Value:
  match at:
    case H.Enter{}: S.Fault{}
    case H.At{c}: S.word(c)

def tagged(v: S.Value, k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(v),S.word(k))

def plain(+v: S.Value) -> S.Value:
  N.either(N.either(N.either(N.either(N.either(tagged(v,12n),tagged(v,13n)),tagged(v,14n)),tagged(v,15n)),tagged(v,16n)),tagged(v,47n))

def linked(v: S.Value) -> S.Value:
  S.binary(S.SignedGe32{},S.Exact{},v,S.word(0n))

# The extracted body with the arithmetic of either policy.
def search(plan: S.Schedule, +p: S.Policy, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value) -> S.Value:
  match plan:
    case S.Query{S.Visit{+sub,rest}}:
      S.seq(v0, S.seq(v1, S.seq(v2, S.seq(v3, S.choose(N.either(S.binary(S.SignedLt{}, S.Exact{}, v1, S.word(0n)), S.binary(S.SignedGt{}, S.Exact{}, v3, S.word(24n))), S.bit(True{}),
        S.bind(S.apply(~S.index, S.member(v0, 4n), v1), +v4 => S.bind(S.member(v4, 2n), +v5 => S.choose(tagged(v5,17n), S.binary(S.Eq{}, S.Exact{}, S.widen32(S.member(v4, 11n)), v2),
        S.choose(plain(v5), S.bit(False{}),
        S.choose(N.both(linked(S.member(v4, 7n)), search(sub, p, v0, S.widen32(S.member(v4, 7n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}, S.Fault{})), S.bit(True{}),
        S.choose(N.both(linked(S.member(v4, 8n)), search(sub, p, v0, S.widen32(S.member(v4, 8n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}, S.Fault{})), S.bit(True{}),
        S.choose(N.both(linked(S.member(v4, 9n)), search(sub, p, v0, S.widen32(S.member(v4, 9n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}, S.Fault{})), S.bit(True{}),
        S.bind(S.member(v4, 4n), +v6 => search(rest, p, v0, v1, v2, v3, v4, v5, v6))))))))))))))
    case S.Visit{+sub,rest}:
      S.choose(linked(v6), S.choose(search(sub, p, v0, S.widen32(v6), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}, S.Fault{}), S.bit(True{}),
        S.bind(S.apply(~S.column, S.member(v0, 4n), S.apply(~S.pair, S.widen32(v6), S.word(6n))), +i => search(rest, p, v0, v1, v2, v3, v4, v5, i))),
        S.bit(False{}))
    case _: S.Fault{}

def both(+g: Bool, +a: Maybe<&2,Bool>) -> {N.both(S.bit(g),N.value(a)) == N.value(H.operand(g,a)) : S.Value}:
  match g a:
    case False{} _: {==}
    case True{} None{}: {==}
    case True{} Some{b}: {==}

def chosen(+a: Maybe<&2,Bool>, +b: Maybe<&2,Bool>) -> {S.choose(N.value(a),S.bit(True{}),N.value(b)) == N.value(L.either(a,b)) : S.Value}:
  match a:
    case None{}: {==}
    case Some{True{}}: {==}
    case Some{False{}}: {==}

# One operand and what follows it.
def step(+g: Bool, +v: S.Value, +w: S.Value, +a: Maybe<&2,Bool>, +b: Maybe<&2,Bool>,
         va: {v == N.value(a) : S.Value}, wb: {w == N.value(b) : S.Value}) ->
  {S.choose(N.both(S.bit(g),v),S.bit(True{}),w) == N.value(L.either(H.operand(g,a),b)) : S.Value}:
  %Equal.sym(S.Value,v,N.value(a),va) : {S.choose(N.both(S.bit(g),_),S.bit(True{}),w) == N.value(L.either(H.operand(g,a),b)) : S.Value}
  %Equal.sym(S.Value,w,N.value(b),wb) : {S.choose(N.both(S.bit(g),N.value(a)),S.bit(True{}),_) == N.value(L.either(H.operand(g,a),b)) : S.Value}
  %Equal.sym(S.Value,N.both(S.bit(g),N.value(a)),N.value(H.operand(g,a)),both(g,a)) :
    {S.choose(_,S.bit(True{}),N.value(b)) == N.value(L.either(H.operand(g,a),b)) : S.Value}
  chosen(H.operand(g,a),b)

def closed(+plan: S.Schedule, +p: S.Policy, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +j: Nat, +x: Nat) ->
  {search(plan,p,N.table(o,xs),S.word(j),S.word(x),S.Fault{},S.Fault{},S.Fault{},S.Fault{}) == S.Fault{} : S.Value}:
  match plan:
    case S.Query{S.Visit{sub,rest}}: {==}
    case S.Query{S.Query{t}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.Visit{sub,rest}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def passed(+ok: Bool, +e: Nat, +plan: S.Schedule, +p: S.Policy, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +j: Nat, +x: Nat, +out: Maybe<&2,Bool>,
           ih: {search(plan,p,N.table(o,xs),S.word(j),S.word(x),S.word(e),S.Fault{},S.Fault{},S.Fault{}) == N.value(out) : S.Value}) ->
  {search(plan,p,N.table(o,xs),S.word(j),S.word(x),S.checked(ok,e),S.Fault{},S.Fault{},S.Fault{}) == N.value(L.within(ok,out)) : S.Value}:
  match ok:
    case True{}: ih
    case False{}: closed(plan,p,o,xs,j,x)

def call(plan: S.Schedule, +p: S.Policy, +o: S.Atom, xs: List<&2,List<&2,Nat>>, j: Nat, x: Nat, d: Nat) -> S.Value:
  search(plan,p,N.table(o,xs),S.word(j),S.word(x),S.calculate(S.Plus{},False{},p,S.word(d),S.word(1n)),S.Fault{},S.Fault{},S.Fault{})

def nested(p: S.Policy, +o: S.Atom, +d: Nat, +plan: S.Schedule, +xs: List<&2,List<&2,Nat>>, +j: Nat, +x: Nat, +out: Maybe<&2,Bool>,
           ih: {search(plan,p,N.table(o,xs),S.word(j),S.word(x),S.word(S.sum(64n,d,1n)),S.Fault{},S.Fault{},S.Fault{}) == N.value(out) : S.Value}) ->
  {call(plan,p,o,xs,j,x,d) == N.value(L.within(L.deeper(p,d),out)) : S.Value}:
  match p:
    case S.Exact{}: passed(S.safe(S.Plus{},63n,d,1n),S.sum(64n,d,1n),plan,S.Exact{},o,xs,j,x,out,ih)
    case S.Modulo{+m}: ih

def sorted(+name: Bool, +hit: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +w: S.Value, +kids: Maybe<&2,Bool>,
           ok: {w == N.value(kids) : S.Value}) ->
  {S.choose(S.bit(name),S.bit(hit),S.choose(N.either(N.either(N.either(N.either(N.either(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)),S.bit(e)),S.bit(f)),S.bit(False{}),w)) ==
   N.value(Bool.pick(Maybe<&2,Bool>,name,Some{hit},Bool.pick(Maybe<&2,Bool>,Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(a,b),c),d),e),f),Some{False{}},kids))) : S.Value}:
  match name a b c d e f:
    case True{} _ _ _ _ _ _: {==}
    case False{} True{} _ _ _ _ _: {==}
    case False{} False{} True{} _ _ _ _: {==}
    case False{} False{} False{} True{} _ _ _: {==}
    case False{} False{} False{} False{} True{} _ _: {==}
    case False{} False{} False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{} False{} False{}: ok

# The calls and the walk, over the row that the call opened.
def kids(+v: S.Value, go: @+v: S.Value -> @+f: S.Value -> S.Value, +x: Nat) -> S.Value:
  S.bind(S.member(v,2n),+f => S.choose(tagged(f,17n),N.named(v,x),S.choose(plain(f),S.bit(False{}),go(v,f))))

def begin(+low: Bool, +deep: Bool, +inside: Bool, +r: List<&2,Nat>, +x: Nat,
          go: @+v: S.Value -> @+f: S.Value -> S.Value, +out: Maybe<&2,Bool>,
          ok: {go(S.Good{S.Row{r}},S.word(S.cell(r,2n))) == N.value(out) : S.Value}) ->
  {S.choose(N.either(S.bit(low),S.bit(deep)),S.bit(True{}),S.bind(S.within(inside,S.Good{S.Row{r}}),+v => kids(v,go,x))) ==
   N.value(H.begin(Bool.or(low,deep),inside,H.is_kind(r,17n),H.names(r,x),H.plain(r),out)) : S.Value}:
  match low deep inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}:
      sorted(H.is_kind(r,17n),H.names(r,x),H.is_kind(r,12n),H.is_kind(r,13n),H.is_kind(r,14n),H.is_kind(r,15n),H.is_kind(r,16n),H.is_kind(r,47n),
        go(S.Good{S.Row{r}},S.word(S.cell(r,2n))),out,ok)

def moved(+inside: Bool, +link: Nat, go: @+c: S.Value -> S.Value, +next: Maybe<&2,Bool>, ok: {go(S.word(link)) == N.value(next) : S.Value}) ->
  {S.bind(S.within(inside,S.word(link)),+c => go(c)) == N.value(L.within(inside,next)) : S.Value}:
  match inside:
    case True{}: ok
    case False{}: {==}

def visit(+more: Bool, +inside: Bool, +v: S.Value, +link: Nat, go: @+c: S.Value -> S.Value, +child: Maybe<&2,Bool>, +next: Maybe<&2,Bool>,
          vc: {v == N.value(child) : S.Value}, ok: {go(S.word(link)) == N.value(next) : S.Value}) ->
  {S.choose(S.bit(more),S.choose(v,S.bit(True{}),S.bind(S.within(inside,S.word(link)),+c => go(c))),S.bit(False{})) ==
   N.value(H.visit(more,inside,child,next)) : S.Value}:
  match more:
    case False{}: {==}
    case True{}:
      %Equal.sym(S.Value,v,N.value(child),vc) :
        {S.choose(_,S.bit(True{}),S.bind(S.within(inside,S.word(link)),+c => go(c))) == N.value(L.either(child,L.within(inside,next))) : S.Value}
      %Equal.sym(S.Value,S.bind(S.within(inside,S.word(link)),+c => go(c)),N.value(L.within(inside,next)),moved(inside,link,go,next,ok)) :
        {S.choose(N.value(child),S.bit(True{}),_) == N.value(L.either(child,L.within(inside,next))) : S.Value}
      chosen(child,L.within(inside,next))

def operands(sub: S.Schedule, rest: S.Schedule, +p: S.Policy, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value) -> S.Value:
  +s = sub
  S.choose(N.both(linked(S.member(v4, 7n)), search(s, p, v0, S.widen32(S.member(v4, 7n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}, S.Fault{})), S.bit(True{}),
  S.choose(N.both(linked(S.member(v4, 8n)), search(s, p, v0, S.widen32(S.member(v4, 8n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}, S.Fault{})), S.bit(True{}),
  S.choose(N.both(linked(S.member(v4, 9n)), search(s, p, v0, S.widen32(S.member(v4, 9n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}, S.Fault{})), S.bit(True{}),
    S.bind(S.member(v4, 4n), +v6 => search(rest, p, v0, v1, v2, v3, v4, v5, v6)))))

def find(plan: S.Schedule, +p: S.Policy, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +v4: S.Value, +v5: S.Value, +at: H.Place) ->
  {search(plan,p,N.table(o,xs),S.word(i),S.word(x),S.word(d),v4,v5,cursor(at)) == N.value(H.find(plan,p,xs,i,x,d,at)) : S.Value}:
  match plan at:
    case S.Query{S.Visit{+sub,+rest}} _:
      +r = S.row_at(xs,i)
      +v : S.Value = S.Good{S.Row{r}}
      +f = S.word(S.cell(r,2n))
      +ok = L.deeper(p,d)
      +e = S.sum(64n,d,1n)
      +j1 = D.wide(S.cell(r,7n))
      +j2 = D.wide(S.cell(r,8n))
      +j3 = D.wide(S.cell(r,9n))
      +g1 = H.linked(S.cell(r,7n))
      +g2 = H.linked(S.cell(r,8n))
      +g3 = H.linked(S.cell(r,9n))
      +a1 = L.within(ok,H.find(sub,p,xs,j1,x,e,H.Enter{}))
      +a2 = L.within(ok,H.find(sub,p,xs,j2,x,e,H.Enter{}))
      +a3 = L.within(ok,H.find(sub,p,xs,j3,x,e,H.Enter{}))
      +walk = H.find(rest,p,xs,i,x,d,H.At{S.cell(r,4n)})
      +w0 = search(rest,p,N.table(o,xs),S.word(i),S.word(x),S.word(d),v,f,S.word(S.cell(r,4n)))
      +w3 = S.choose(N.both(S.bit(g3),call(sub,p,o,xs,j3,x,d)),S.bit(True{}),w0)
      +w2 = S.choose(N.both(S.bit(g2),call(sub,p,o,xs,j2,x,d)),S.bit(True{}),w3)
      +k3 = L.either(H.operand(g3,a3),walk)
      +k2 = L.either(H.operand(g2,a2),k3)
      begin(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_gt(Z.compare(d,24n)),Nat.is_lt(i,S.rows(xs)),r,x,
        +u => +h => operands(sub,rest,p,N.table(o,xs),S.word(i),S.word(x),S.word(d),u,h),
        L.either(H.operand(g1,a1),k2),
        step(g1,call(sub,p,o,xs,j1,x,d),w2,a1,k2,
          nested(p,o,d,sub,xs,j1,x,H.find(sub,p,xs,j1,x,e,H.Enter{}),find(sub,p,o,xs,j1,x,e,S.Fault{},S.Fault{},H.Enter{})),
          step(g2,call(sub,p,o,xs,j2,x,d),w3,a2,k3,
            nested(p,o,d,sub,xs,j2,x,H.find(sub,p,xs,j2,x,e,H.Enter{}),find(sub,p,o,xs,j2,x,e,S.Fault{},S.Fault{},H.Enter{})),
            step(g3,call(sub,p,o,xs,j3,x,d),w0,a3,walk,
              nested(p,o,d,sub,xs,j3,x,H.find(sub,p,xs,j3,x,e,H.Enter{}),find(sub,p,o,xs,j3,x,e,S.Fault{},S.Fault{},H.Enter{})),
              find(rest,p,o,xs,i,x,d,v,f,H.At{S.cell(r,4n)})))))
    case S.Visit{+sub,+rest} H.At{+c}:
      +j = D.wide(c)
      +e = S.sum(64n,d,1n)
      +link = S.cell(S.row_at(xs,j),6n)
      visit(H.linked(c),Nat.is_lt(j,S.rows(xs)),call(sub,p,o,xs,j,x,d),link,
        +k => search(rest,p,N.table(o,xs),S.word(i),S.word(x),S.word(d),v4,v5,k),
        L.within(L.deeper(p,d),H.find(sub,p,xs,j,x,e,H.Enter{})),H.find(rest,p,xs,i,x,d,H.At{link}),
        nested(p,o,d,sub,xs,j,x,H.find(sub,p,xs,j,x,e,H.Enter{}),find(sub,p,o,xs,j,x,e,S.Fault{},S.Fault{},H.Enter{})),
        find(rest,p,o,xs,i,x,d,v4,v5,H.At{link}))
    case S.Visit{_,_} H.Enter{}: {==}
    case S.Query{S.Query{t}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}
