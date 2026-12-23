import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./NestSpec.bend as L

# A record that starts with the table. The other fields are never read.
def table(o: S.Atom, xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Field{4n,S.Table{xs},o}}

def row(at: L.Place) -> S.Value:
  match at:
    case L.Enter{}: S.Fault{}
    case L.At{r,c}: S.Good{S.Row{r}}

def cursor(at: L.Place) -> S.Value:
  match at:
    case L.Enter{}: S.Fault{}
    case L.At{r,c}: S.word(c)

def kind(v: S.Value, k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v,2n)),S.word(k))

def either(v: S.Value, w: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},v,w)

def both(v: S.Value, w: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},v,w)

def named(v: S.Value, x: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v,11n)),S.word(x))

def value(r: Maybe<&2,Bool>) -> S.Value:
  match r:
    case None{}: S.Fault{}
    case Some{b}: S.bit(b)

def checks(+a: Bool, +b: Bool, +c: Bool, +k: Bool, +n: Bool, +walk: Maybe<&2,Bool>) ->
  {S.choose(either(either(S.bit(a),S.bit(b)),S.bit(c)),S.bit(False{}),
     S.choose(both(S.bit(k),S.bit(n)),S.bit(True{}),value(walk))) ==
   value(Bool.pick(Maybe<&2,Bool>,Bool.or(a,Bool.or(b,c)),Some{False{}},Bool.pick(Maybe<&2,Bool>,Bool.and(k,n),Some{True{}},walk))) : S.Value}:
  match a b c k n:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} False{} _: {==}
    case False{} False{} False{} True{} True{}: {==}
    case False{} False{} False{} True{} False{}: {==}

def opened(v: S.Value, x: Nat, go: @+v: S.Value -> @+c: S.Value -> S.Value) -> S.Value:
  S.bind(v,+v => S.choose(either(either(kind(v,3n),kind(v,43n)),kind(v,1n)),S.bit(False{}),
    S.choose(both(kind(v,10n),named(v,x)),S.bit(True{}),S.bind(S.member(v,4n),+c => go(v,c)))))

def begin(+low: Bool, +deep: Bool, +inside: Bool, +r: List<&2,Nat>, +x: Nat,
          go: @+v: S.Value -> @+c: S.Value -> S.Value, +walk: Maybe<&2,Bool>,
          ok: {go(S.Good{S.Row{r}},S.word(S.cell(r,4n))) == value(walk) : S.Value}) ->
  {S.choose(either(S.bit(low),S.bit(deep)),S.bit(False{}),opened(S.within(inside,S.Good{S.Row{r}}),x,go)) ==
   value(L.begin(Bool.or(low,deep),inside,L.scope(r),L.binds(r,x),walk)) : S.Value}:
  match low deep inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}:
      +v : S.Value = S.Good{S.Row{r}}
      %Equal.sym(S.Value,go(v,S.word(S.cell(r,4n))),value(walk),ok) : {S.choose(either(either(kind(v,3n),kind(v,43n)),kind(v,1n)),S.bit(False{}),
          S.choose(both(kind(v,10n),named(v,x)),S.bit(True{}),_)) ==
        value(L.begin(False{},True{},L.scope(r),L.binds(r,x),walk)) : S.Value}
      checks(L.is_kind(r,3n),L.is_kind(r,43n),L.is_kind(r,1n),L.is_kind(r,10n),L.names(r,x),walk)

def order(+v: Maybe<&2,Bool>, +w: Maybe<&2,Bool>) -> {either(value(v),value(w)) == value(L.either(v,w)) : S.Value}:
  match v w:
    case None{} _: {==}
    case Some{True{}} _: {==}
    case Some{False{}} None{}: {==}
    case Some{False{}} Some{b}: {==}

def searched(+n: Bool, +k: Bool, +child: Maybe<&2,Bool>, +next: Maybe<&2,Bool>) ->
  {S.choose(both(S.bit(n),S.bit(k)),S.bit(True{}),S.choose(value(child),S.bit(True{}),value(next))) ==
   value(Bool.pick(Maybe<&2,Bool>,Bool.and(n,k),Some{True{}},L.either(child,next))) : S.Value}:
  match n k child:
    case True{} True{} _: {==}
    case False{} _ None{}: {==}
    case False{} _ Some{True{}}: {==}
    case False{} _ Some{False{}}: {==}
    case True{} False{} None{}: {==}
    case True{} False{} Some{True{}}: {==}
    case True{} False{} Some{False{}}: {==}

def moved(+inside: Bool, +n: Bool, +k: Bool, +label: Nat, +x: Nat, +link: Nat, go: @+c: S.Value -> S.Value,
          +child: Maybe<&2,Bool>, +next: Maybe<&2,Bool>,
          same: {Nat.is_eq(D.wide(label),x) == n : Bool}, ok: {go(S.word(link)) == value(next) : S.Value}) ->
  {S.choose(both(S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(label))),S.word(x)),S.bit(k)),S.bit(True{}),
     S.choose(value(child),S.bit(True{}),S.bind(S.within(inside,S.word(link)),+c => go(c)))) ==
   value(L.within(inside,Bool.pick(Maybe<&2,Bool>,Bool.and(n,k),Some{True{}},L.either(child,next)))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,Nat.is_eq(D.wide(label),x),n,same) :
        {S.choose(both(S.bit(_),S.bit(k)),S.bit(True{}),S.choose(value(child),S.bit(True{}),go(S.word(link)))) ==
         value(Bool.pick(Maybe<&2,Bool>,Bool.and(n,k),Some{True{}},L.either(child,next))) : S.Value}
      %Equal.sym(S.Value,go(S.word(link)),value(next),ok) :
        {S.choose(both(S.bit(n),S.bit(k)),S.bit(True{}),S.choose(value(child),S.bit(True{}),_)) ==
         value(Bool.pick(Maybe<&2,Bool>,Bool.and(n,k),Some{True{}},L.either(child,next))) : S.Value}
      searched(n,k,child,next)

# One visit of the walk, with the answer of every nested search named.
def visit(+sign: Cmp, +inside: Bool, +n: Bool, +k: Bool, +label: Nat, +x: Nat, +link: Nat, go: @+c: S.Value -> S.Value,
          +child: Maybe<&2,Bool>, +next: Maybe<&2,Bool>, +a: Maybe<&2,Bool>, +b: Maybe<&2,Bool>, +c: Maybe<&2,Bool>,
          same: {Nat.is_eq(D.wide(label),x) == n : Bool}, ok: {go(S.word(link)) == value(next) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),
     S.choose(both(S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(label))),S.word(x)),S.bit(k)),S.bit(True{}),
       S.choose(value(child),S.bit(True{}),S.bind(S.within(inside,S.word(link)),+c => go(c)))),
     either(either(value(a),value(b)),value(c))) ==
   value(L.visit(Cmp.is_lt(sign),inside,Bool.and(n,k),child,next,L.either(L.either(a,b),c))) : S.Value}:
  match sign:
    case LT{}:
      %Equal.sym(S.Value,either(value(a),value(b)),value(L.either(a,b)),order(a,b)) :
        {either(_,value(c)) == value(L.either(L.either(a,b),c)) : S.Value}
      order(L.either(a,b),c)
    case EQ{}: moved(inside,n,k,label,x,link,go,child,next,same,ok)
    case GT{}: moved(inside,n,k,label,x,link,go,child,next,same,ok)

# The extracted body with the arithmetic of either policy.
def search(plan: S.Schedule, +p: S.Policy, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value) -> S.Value:
  match plan:
    case S.Query{S.Visit{sub,rest}}:
      S.seq(v0, S.seq(v1, S.seq(v2, S.seq(v3, S.choose(S.binary(S.Or{}, S.Exact{}, S.binary(S.SignedLt{}, S.Exact{}, v1, S.word(0n)), S.binary(S.SignedGt{}, S.Exact{}, v3, S.word(128n))), S.bit(False{}),
        S.bind(S.apply(~S.index, S.member(v0, 4n), v1), +v4 => S.choose(S.binary(S.Or{}, S.Exact{}, S.binary(S.Or{}, S.Exact{}, S.binary(S.Eq{}, S.Exact{}, S.widen32(S.member(v4, 2n)), S.word(3n)), S.binary(S.Eq{}, S.Exact{}, S.widen32(S.member(v4, 2n)), S.word(43n))), S.binary(S.Eq{}, S.Exact{}, S.widen32(S.member(v4, 2n)), S.word(1n))), S.bit(False{}),
        S.choose(S.binary(S.And{}, S.Exact{}, S.binary(S.Eq{}, S.Exact{}, S.widen32(S.member(v4, 2n)), S.word(10n)), S.binary(S.Eq{}, S.Exact{}, S.widen32(S.member(v4, 11n)), v2)), S.bit(True{}),
        S.bind(S.member(v4, 4n), +v5 => search(rest, p, v0, v1, v2, v3, v4, v5))))))))))
    case S.Visit{+sub,rest}:
      S.choose(S.binary(S.SignedGe32{}, S.Exact{}, v5, S.word(0n)), S.choose(S.binary(S.And{}, S.Exact{}, S.binary(S.Eq{}, S.Exact{}, S.widen32(S.apply(~S.column, S.member(v0, 4n), S.apply(~S.pair, S.widen32(v5), S.word(11n)))), v2), S.binary(S.Eq{}, S.Exact{}, S.widen32(S.member(v4, 2n)), S.word(10n))), S.bit(True{}),
    S.choose(search(sub, p, v0, S.widen32(v5), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}), S.bit(True{}),
    S.bind(S.apply(~S.column, S.member(v0, 4n), S.apply(~S.pair, S.widen32(v5), S.word(6n))), +i => search(rest, p, v0, v1, v2, v3, v4, i)))),
    S.binary(S.Or{}, S.Exact{}, S.binary(S.Or{}, S.Exact{}, search(sub, p, v0, S.widen32(S.member(v4, 7n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{}), search(sub, p, v0, S.widen32(S.member(v4, 8n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{})), search(sub, p, v0, S.widen32(S.member(v4, 9n)), v2, S.calculate(S.Plus{}, False{}, p, v3, S.word(1n)), S.Fault{}, S.Fault{})))
    case _: S.Fault{}

def closed(+plan: S.Schedule, +p: S.Policy, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +j: Nat, +x: Nat) ->
  {search(plan,p,table(o,xs),S.word(j),S.word(x),S.Fault{},S.Fault{},S.Fault{}) == S.Fault{} : S.Value}:
  match plan:
    case S.Query{S.Visit{sub,rest}}: {==}
    case S.Query{S.Query{t}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.Visit{sub,rest}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def passed(+ok: Bool, +e: Nat, +plan: S.Schedule, +p: S.Policy, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +j: Nat, +x: Nat, +out: Maybe<&2,Bool>,
           ih: {search(plan,p,table(o,xs),S.word(j),S.word(x),S.word(e),S.Fault{},S.Fault{}) == value(out) : S.Value}) ->
  {search(plan,p,table(o,xs),S.word(j),S.word(x),S.checked(ok,e),S.Fault{},S.Fault{}) == value(L.within(ok,out)) : S.Value}:
  match ok:
    case True{}: ih
    case False{}: closed(plan,p,o,xs,j,x)

def call(plan: S.Schedule, +p: S.Policy, +o: S.Atom, xs: List<&2,List<&2,Nat>>, j: Nat, x: Nat, d: Nat) -> S.Value:
  search(plan,p,table(o,xs),S.word(j),S.word(x),S.calculate(S.Plus{},False{},p,S.word(d),S.word(1n)),S.Fault{},S.Fault{})

def nested(p: S.Policy, +o: S.Atom, +d: Nat, +plan: S.Schedule, +xs: List<&2,List<&2,Nat>>, +j: Nat, +x: Nat, +out: Maybe<&2,Bool>,
           ih: {search(plan,p,table(o,xs),S.word(j),S.word(x),S.word(S.sum(64n,d,1n)),S.Fault{},S.Fault{}) == value(out) : S.Value}) ->
  {call(plan,p,o,xs,j,x,d) == value(L.within(L.deeper(p,d),out)) : S.Value}:
  match p:
    case S.Exact{}: passed(S.safe(S.Plus{},63n,d,1n),S.sum(64n,d,1n),plan,S.Exact{},o,xs,j,x,out,ih)
    case S.Modulo{+m}: ih

def turn(rest: S.Schedule, +p: S.Policy, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, i: Nat, +x: Nat, d: Nat, +r: List<&2,Nat>, +c: Nat,
         v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value) -> S.Value:
  +j = D.wide(c)
  +inside = Nat.is_lt(j,S.rows(xs))
  +here = S.row_at(xs,j)
  S.choose(S.bit(Cmp.is_ge(Z.compare32(c,0n))),
    S.choose(both(S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(S.cell(here,11n)))),S.word(x)),kind(S.Good{S.Row{r}},10n)),S.bit(True{}),
      S.choose(v0,S.bit(True{}),S.bind(S.within(inside,S.word(S.cell(here,6n))),
        +k => search(rest,p,table(o,xs),S.word(i),S.word(x),S.word(d),S.Good{S.Row{r}},k)))),
    either(either(v1,v2),v3))

def find(plan: S.Schedule, +p: S.Policy, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +at: L.Place) ->
  {search(plan,p,table(o,xs),S.word(i),S.word(x),S.word(d),row(at),cursor(at)) == value(L.find(plan,p,xs,i,x,d,at)) : S.Value}:
  match plan at:
    case S.Query{S.Visit{+sub,+rest}} _:
      +r = S.row_at(xs,i)
      +f = S.cell(r,4n)
      begin(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_gt(Z.compare(d,128n)),Nat.is_lt(i,S.rows(xs)),r,x,
        +v => +c => search(rest,p,table(o,xs),S.word(i),S.word(x),S.word(d),v,c),
        L.find(rest,p,xs,i,x,d,L.At{r,f}),find(rest,p,o,xs,i,x,d,L.At{r,f}))
    case S.Visit{+sub,+rest} L.At{+r,+c}:
      +j = D.wide(c)
      +here = S.row_at(xs,j)
      +ok = L.deeper(p,d)
      +e = S.sum(64n,d,1n)
      +g = S.cell(here,6n)
      +j1 = D.wide(S.cell(r,7n))
      +j2 = D.wide(S.cell(r,8n))
      +j3 = D.wide(S.cell(r,9n))
      +o0 = L.find(sub,p,xs,j,x,e,L.Enter{})
      +o1 = L.find(sub,p,xs,j1,x,e,L.Enter{})
      +o2 = L.find(sub,p,xs,j2,x,e,L.Enter{})
      +o3 = L.find(sub,p,xs,j3,x,e,L.Enter{})
      +v0 = value(L.within(ok,o0))
      +v1 = value(L.within(ok,o1))
      +v2 = value(L.within(ok,o2))
      +v3 = value(L.within(ok,o3))
      +c0 = call(sub,p,o,xs,j,x,d)
      +c1 = call(sub,p,o,xs,j1,x,d)
      +c2 = call(sub,p,o,xs,j2,x,d)
      +c3 = call(sub,p,o,xs,j3,x,d)
      +out = value(L.find(S.Visit{sub,rest},p,xs,i,x,d,L.At{r,c}))
      %Equal.sym(S.Value,c0,v0,nested(p,o,d,sub,xs,j,x,o0,find(sub,p,o,xs,j,x,e,L.Enter{}))) :
        {turn(rest,p,o,xs,i,x,d,r,c,_,c1,c2,c3) == out : S.Value}
      %Equal.sym(S.Value,c1,v1,nested(p,o,d,sub,xs,j1,x,o1,find(sub,p,o,xs,j1,x,e,L.Enter{}))) :
        {turn(rest,p,o,xs,i,x,d,r,c,v0,_,c2,c3) == out : S.Value}
      %Equal.sym(S.Value,c2,v2,nested(p,o,d,sub,xs,j2,x,o2,find(sub,p,o,xs,j2,x,e,L.Enter{}))) :
        {turn(rest,p,o,xs,i,x,d,r,c,v0,v1,_,c3) == out : S.Value}
      %Equal.sym(S.Value,c3,v3,nested(p,o,d,sub,xs,j3,x,o3,find(sub,p,o,xs,j3,x,e,L.Enter{}))) :
        {turn(rest,p,o,xs,i,x,d,r,c,v0,v1,v2,_) == out : S.Value}
      visit(Z.compare32(c,0n),Nat.is_lt(j,S.rows(xs)),L.names(here,x),L.is_kind(r,10n),S.cell(here,11n),x,g,
        +k => search(rest,p,table(o,xs),S.word(i),S.word(x),S.word(d),S.Good{S.Row{r}},k),
        L.within(ok,o0),L.find(rest,p,xs,i,x,d,L.At{r,g}),L.within(ok,o1),L.within(ok,o2),L.within(ok,o3),
        {==},find(rest,p,o,xs,i,x,d,L.At{r,g}))
    case S.Visit{_,_} L.Enter{}: {==}
    case S.Query{S.Query{t}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}
