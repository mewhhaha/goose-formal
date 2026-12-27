import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./RowEdit.bend as E

# When the model already returned, totality needs no inspection of a
# symbolic probe. A false or faulting condition selects the fallback.
def selected(test: S.Value, +a: S.Atom, +b: S.Atom) ->
  (&v:S.Atom -> {S.choose(E.met(test),S.Good{a},S.Good{b}) == S.Good{v} : S.Value}):
  match test:
    case S.Good{S.Bit{True{}}}: (a,{==})
    case S.Fault{}: (b,{==})
    case S.Good{S.Bit{False{}}}: (b,{==})
    case S.Good{S.Word{_}}: (b,{==})
    case S.Good{S.Limit{_,_}}: (b,{==})
    case S.Good{S.Power{_}}: (b,{==})
    case S.Good{S.Flags{_}}: (b,{==})
    case S.Good{S.Int{_,_}}: (b,{==})
    case S.Good{S.Float{_,_}}: (b,{==})
    case S.Good{S.View{_,_,_}}: (b,{==})
    case S.Good{S.Pair{_,_}}: (b,{==})
    case S.Good{S.Buffer{_,_}}: (b,{==})
    case S.Good{S.Table{_}}: (b,{==})
    case S.Good{S.Row{_}}: (b,{==})
    case S.Good{S.PendingRow{_}}: (b,{==})
    case S.Good{S.EmptyRecord{}}: (b,{==})
    case S.Good{S.Field{_,_,_}}: (b,{==})

# The two probe conditions have the same tables, cursor and key, but
# different expressions and environments. A prior dependency update
# can also change the record, so compare just the three fields in use.
def column(r: Nat, k: Nat, index: Nat, field: Nat) -> G.Expr:
  G.Column{G.Member{r,k}, G.Pair{G.Name{index},G.Integer{field}}}

def add(+r: Nat, +slot: Nat, d: G.Expr) -> G.Expr:
  G.Compute32{S.Plus{},column(r,5n,1n+slot,2n),d}

def finish(+r: Nat) -> G.Expr:
  +n : G.Expr = G.Member{r,15n}
  +len : G.Expr = G.Length{G.Member{r,5n}}
  G.Binary{S.Or{},G.Binary{S.Eq{},n,len},G.Binary{S.And{},G.Binary{S.Lt{},n,len},
    G.Binary{S.And{},G.Binary{S.Eq{},G.Widen32{G.Narrow{32n,n}},n},G.Compute{S.Plus{},True{},n,G.Integer{1n}}}}}

def run(n: Nat, +r: Nat, +slot: Nat, key: G.Expr, +d: G.Expr, e: G.Env, v: S.Value) -> S.Value:
  +s = column(r,6n,slot,0n)
  +sum = add(r,slot,d)
  +test : G.Expr = G.Binary{S.SignedGe32{},s,G.Integer{0n}}
  +stop : G.Expr = G.Let{1n+slot,G.Widen32{s},G.Binary{S.Eq{},column(r,5n,1n+slot,0n),key}}
  +found : G.Expr = G.Let{1n+slot,G.Widen32{s},G.Binary{S.Eq{},sum,sum}}
  +mask : G.Expr = G.Compute{S.Minus{},False{},G.Length{G.Member{r,6n}},G.Integer{1n}}
  +step : G.Expr = G.Binary{S.BitAnd{64n},G.Compute{S.Plus{},False{},G.Name{slot},G.Integer{1n}},mask}
  G.execute(G.walk(n,slot,test,stop,found,step,finish(r)),G.Bind{slot,v,e},S.Exact{})

def symbol() -> G.Expr:
  G.Widen32{column(1n,4n,2n,11n)}

def before(n: Nat, e: G.Env, v: S.Value) -> S.Value:
  run(n,1n,4n,symbol(),G.Integer{0n},e,v)

def after(n: Nat, e: G.Env, v: S.Value) -> S.Value:
  run(n,12n,16n,G.Name{13n},G.Name{15n},e,v)

def field(e: G.Env, r: Nat, k: Nat) -> S.Value:
  S.member(G.lookup(e,r),k)

def cell(rows: S.Value, index: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,rows,S.apply(~S.pair,index,S.word(k)))

def next(slots: S.Value, v: S.Value) -> S.Value:
  S.binary(S.BitAnd{64n},S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),
    S.calculate(S.Minus{},False{},S.Exact{},S.length(slots),S.word(1n)))

def room(+n: S.Value, +len: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},n,len),S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},n,len),
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),n)),n),S.calculate(S.Plus{},True{},S.Exact{},n,S.word(1n)))))

def visit(+slots: S.Value, +rows: S.Value, used: S.Value, key: S.Value, d: S.Value, +v: S.Value, more: S.Value) -> S.Value:
  +s = cell(slots,v,0n)
  +i = S.widen32(s)
  +sum = S.calculate_at(31n,S.Plus{},False{},S.Exact{},cell(rows,i,2n),d)
  S.choose(S.binary(S.SignedGe32{},S.Exact{},s,S.word(0n)),
    S.choose(S.seq(i,S.binary(S.Eq{},S.Exact{},cell(rows,i,0n),key)),
      S.seq(i,S.binary(S.Eq{},S.Exact{},sum,sum)),S.seq(next(slots,v),more)),
    room(used,S.length(rows)))

def same(n: Nat, +a: G.Env, +b: G.Env, +v: S.Value,
         +slots: {field(a,1n,6n) == field(b,12n,6n) : S.Value},
         +rows: {field(a,1n,5n) == field(b,12n,5n) : S.Value},
         +used: {field(a,1n,15n) == field(b,12n,15n) : S.Value},
         +key: {G.execute(symbol(),a,S.Exact{}) == G.lookup(b,13n) : S.Value},
         +delta: {S.word(0n) == G.lookup(b,15n) : S.Value}) ->
  {before(n,a,v) == after(n,b,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +left = before(1n+k,a,v)
      +xs = field(a,1n,6n)
      +ys = field(a,1n,5n)
      +u = field(a,1n,15n)
      +id = G.execute(symbol(),a,S.Exact{})
      +tail : G.Env = G.Bind{16n,v,b}
      +step = next(xs,v)
      %slots : {left == visit(_,field(b,12n,5n),field(b,12n,15n),G.lookup(b,13n),G.lookup(b,15n),v,after(k,tail,next(_,v))) : S.Value}
      %rows : {left == visit(xs,_,field(b,12n,15n),G.lookup(b,13n),G.lookup(b,15n),v,after(k,tail,step)) : S.Value}
      %used : {left == visit(xs,ys,_,G.lookup(b,13n),G.lookup(b,15n),v,after(k,tail,step)) : S.Value}
      %key : {left == visit(xs,ys,u,_,G.lookup(b,15n),v,after(k,tail,step)) : S.Value}
      %delta : {left == visit(xs,ys,u,id,_,v,after(k,tail,step)) : S.Value}
      %same(k,G.Bind{4n,v,a},tail,step,slots,rows,used,key,delta) : {left == visit(xs,ys,u,id,S.word(0n),v,_) : S.Value}
      {==}

def guarded(+test: S.Value, +answer: S.Atom) ->
  {S.choose(test,S.stage(True{},S.choose(test,S.Good{answer},S.Fault{}),+x => x),S.Fault{}) ==
    S.choose(test,S.Good{answer},S.Fault{}) : S.Value}:
  match test:
    case S.Good{S.Bit{True{}}}: {==}
    case S.Fault{}: {==}
    case S.Good{S.Bit{False{}}}: {==}
    case S.Good{S.Word{_}}: {==}
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.Row{_}}: {==}
    case S.Good{S.PendingRow{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}

# The first visit is already unfolded in the caller's guard. Its
# successful node lookup has been simplified, while recursive visits
# still compute the lookup in the caller's environment.
def first(n: Nat, +a: G.Env, +v: S.Value, key: S.Value) -> S.Value:
  +xs = field(a,1n,6n)
  visit(xs,field(a,1n,5n),field(a,1n,15n),key,S.word(0n),v,
    before(n,G.Bind{4n,v,a},next(xs,v)))

# Before even the first visit, both questions bind the same expression
# for the initial position. A fault there is common to both.
def initial(+n: Nat, +a: G.Env, +b: G.Env, +v: S.Value, +answer: S.Atom,
         +slots: {field(a,1n,6n) == field(b,12n,6n) : S.Value},
         +rows: {field(a,1n,5n) == field(b,12n,5n) : S.Value},
         +used: {field(a,1n,15n) == field(b,12n,15n) : S.Value},
         +key: {G.execute(symbol(),a,S.Exact{}) == G.lookup(b,13n) : S.Value},
         +delta: {S.word(0n) == G.lookup(b,15n) : S.Value}) ->
  {S.choose(S.seq(v,first(n,a,v,G.lookup(b,13n))),S.stage(True{},S.choose(S.seq(v,after(1n+n,b,v)),S.Good{answer},S.Fault{}),+x => x),S.Fault{}) ==
    S.choose(S.seq(v,first(n,a,v,G.lookup(b,13n))),S.Good{answer},S.Fault{}) : S.Value}:
  %key : {S.choose(S.seq(v,first(n,a,v,_)),S.stage(True{},S.choose(S.seq(v,after(1n+n,b,v)),S.Good{answer},S.Fault{}),+x => x),S.Fault{}) ==
    S.choose(S.seq(v,first(n,a,v,_)),S.Good{answer},S.Fault{}) : S.Value}
  +test = S.seq(v,before(1n+n,a,v))
  %same(1n+n,a,b,v,slots,rows,used,key,delta) : {S.choose(test,S.stage(True{},S.choose(S.seq(v,_),S.Good{answer},S.Fault{}),+x => x),S.Fault{}) ==
    S.choose(test,S.Good{answer},S.Fault{}) : S.Value}
  guarded(test,answer)
