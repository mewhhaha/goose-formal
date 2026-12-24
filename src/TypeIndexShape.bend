import Base
import ./ConstantRow.bend as C
import ./Semantics.bend as S
import ./TypeLink.bend as T
import ./TypeIndexLink.bend as K

# Every result of type_link is a fault or a record with two tables.
def tabled(v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Table{xs}}: S.table(xs)
    case _: S.Fault{}

def tidy(+v: S.Value) -> S.Value:
  S.put(16n,tabled(S.member(v,16n)),S.put(17n,tabled(S.member(v,17n)),S.blank()))

def on_choice(c: S.Value, +x: S.Value, +y: S.Value) -> {tidy(S.choose(c,x,y)) == S.choose(c,tidy(x),tidy(y)) : S.Value}:
  match c:
    case S.Fault{}: {==}
    case S.Good{S.Bit{True{}}}: {==}
    case S.Good{S.Bit{False{}}}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Limit{s,b}}: {==}
    case S.Good{S.Power{b}}: {==}
    case S.Good{S.Flags{b}}: {==}
    case S.Good{S.Int{w,b}}: {==}
    case S.Good{S.Float{w,b}}: {==}
    case S.Good{S.View{o,s,b}}: {==}
    case S.Good{S.Pair{a,b}}: {==}
    case S.Good{S.Buffer{p,a}}: {==}
    case S.Good{S.Table{r}}: {==}
    case S.Good{S.Row{c}}: {==}
    case S.Good{S.PendingRow{c}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{o,v,r}}: {==}

def chosen(+c: S.Value, +x: S.Value, +y: S.Value, first: {tidy(x) == x : S.Value}, second: {tidy(y) == y : S.Value}) ->
  {tidy(S.choose(c,x,y)) == S.choose(c,x,y) : S.Value}:
  %first : {tidy(S.choose(c,x,y)) == S.choose(c,_,y) : S.Value}
  %second : {tidy(S.choose(c,x,y)) == S.choose(c,tidy(x),_) : S.Value}
  on_choice(c,x,y)

def bound(v: S.Value, -f: @+v:S.Value -> S.Value, same: @+a:S.Atom -> {tidy(f(S.Good{a})) == f(S.Good{a}) : S.Value}) ->
  {tidy(S.bind(v,f)) == S.bind(v,f) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def prepended(+h: List<&2,Nat>, v: S.Value) -> {tabled(S.prepend_row(h,v)) == S.prepend_row(h,v) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Bit{b}}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Limit{s,b}}: {==}
    case S.Good{S.Power{b}}: {==}
    case S.Good{S.Flags{b}}: {==}
    case S.Good{S.Int{w,b}}: {==}
    case S.Good{S.Float{w,b}}: {==}
    case S.Good{S.View{o,s,b}}: {==}
    case S.Good{S.Pair{a,b}}: {==}
    case S.Good{S.Buffer{p,a}}: {==}
    case S.Good{S.Table{r}}: {==}
    case S.Good{S.Row{c}}: {==}
    case S.Good{S.PendingRow{c}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{o,v,r}}: {==}

def by_number(xs: List<&2,List<&2,Nat>>, i: Nat, +c: Nat, +x: Nat) -> {tabled(S.set_row(xs,i,c,x)) == S.set_row(xs,i,c,x) : S.Value}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: {==}
    case h <> t 0n: {==}
    case h <> t 1n+n: prepended(h,S.set_row(t,n,c,x))

def by_word(+xs: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, v: S.Value) -> {tabled(S.set_word(xs,i,c,v)) == S.set_word(xs,i,c,v) : S.Value}:
  match v:
    case S.Good{S.Word{+x}}: by_number(xs,i,c,x)
    case S.Fault{}: {==}
    case S.Good{S.Bit{b}}: {==}
    case S.Good{S.Limit{s,b}}: {==}
    case S.Good{S.Power{b}}: {==}
    case S.Good{S.Flags{b}}: {==}
    case S.Good{S.Int{w,b}}: {==}
    case S.Good{S.Float{w,b}}: {==}
    case S.Good{S.View{o,s,b}}: {==}
    case S.Good{S.Pair{a,b}}: C.pair(w => {tabled(w) == w : S.Value},xs,i,c,a,b,{==},x => by_number(xs,i,c,x))
    case S.Good{S.Buffer{p,a}}: {==}
    case S.Good{S.Table{r}}: {==}
    case S.Good{S.Row{c}}: {==}
    case S.Good{S.PendingRow{c}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{o,v,r}}: {==}

def by_value(+xs: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, v: S.Value) ->
  {tabled(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(c),v)))) ==
   S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(c),v))) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Limit{True{},0n}}: by_number(xs,i,c,S.all_ones(xs))
    case S.Good{S.Limit{True{},1n+k}}: by_word(xs,i,c,S.decoded(S.Good{S.Limit{True{},1n+k}}))
    case S.Good{S.Limit{False{},k}}: by_word(xs,i,c,S.decoded(S.Good{S.Limit{False{},k}}))
    case S.Good{S.Bit{x}}: by_word(xs,i,c,S.decoded(S.Good{S.Bit{x}}))
    case S.Good{S.Word{x}}: by_word(xs,i,c,S.decoded(S.Good{S.Word{x}}))
    case S.Good{S.Power{x}}: by_word(xs,i,c,S.decoded(S.Good{S.Power{x}}))
    case S.Good{S.Flags{x}}: by_word(xs,i,c,S.decoded(S.Good{S.Flags{x}}))
    case S.Good{S.Int{x,y}}: by_word(xs,i,c,S.decoded(S.Good{S.Int{x,y}}))
    case S.Good{S.Float{x,y}}: by_word(xs,i,c,S.decoded(S.Good{S.Float{x,y}}))
    case S.Good{S.View{x,y,z}}: by_word(xs,i,c,S.decoded(S.Good{S.View{x,y,z}}))
    case S.Good{S.Pair{x,y}}: by_word(xs,i,c,S.decoded(S.Good{S.Pair{x,y}}))
    case S.Good{S.Buffer{x,y}}: by_word(xs,i,c,S.decoded(S.Good{S.Buffer{x,y}}))
    case S.Good{S.Table{x}}: by_word(xs,i,c,S.decoded(S.Good{S.Table{x}}))
    case S.Good{S.Row{x}}: by_word(xs,i,c,S.decoded(S.Good{S.Row{x}}))
    case S.Good{S.PendingRow{x}}: by_word(xs,i,c,S.decoded(S.Good{S.PendingRow{x}}))
    case S.Good{S.EmptyRecord{}}: by_word(xs,i,c,S.decoded(S.Good{S.EmptyRecord{}}))
    case S.Good{S.Field{x,y,z}}: by_word(xs,i,c,S.decoded(S.Good{S.Field{x,y,z}}))

# A cell write into a table yields a table, whatever its operands are.
def written(+xs: List<&2,List<&2,Nat>>, at: S.Value, +c: Nat, v: S.Value) ->
  {tabled(K.cell(S.Table{xs},at,c,v)) == K.cell(S.Table{xs},at,c,v) : S.Value}:
  match at v:
    case S.Good{S.Word{+i}} v: by_value(xs,i,c,v)
    case S.Fault{} v: {==}
    case S.Good{S.Bit{b}} S.Fault{}: {==}
    case S.Good{S.Bit{b}} S.Good{y}: {==}
    case S.Good{S.Limit{s,b}} S.Fault{}: {==}
    case S.Good{S.Limit{s,b}} S.Good{y}: {==}
    case S.Good{S.Power{b}} S.Fault{}: {==}
    case S.Good{S.Power{b}} S.Good{y}: {==}
    case S.Good{S.Flags{b}} S.Fault{}: {==}
    case S.Good{S.Flags{b}} S.Good{y}: {==}
    case S.Good{S.Int{w,b}} S.Fault{}: {==}
    case S.Good{S.Int{w,b}} S.Good{y}: {==}
    case S.Good{S.Float{w,b}} S.Fault{}: {==}
    case S.Good{S.Float{w,b}} S.Good{y}: {==}
    case S.Good{S.View{o,s,b}} S.Fault{}: {==}
    case S.Good{S.View{o,s,b}} S.Good{y}: {==}
    case S.Good{S.Pair{a,b}} S.Fault{}: {==}
    case S.Good{S.Pair{a,b}} S.Good{y}: {==}
    case S.Good{S.Buffer{p,a}} S.Fault{}: {==}
    case S.Good{S.Buffer{p,a}} S.Good{y}: {==}
    case S.Good{S.Table{r}} S.Fault{}: {==}
    case S.Good{S.Table{r}} S.Good{y}: {==}
    case S.Good{S.Row{c}} S.Fault{}: {==}
    case S.Good{S.Row{c}} S.Good{y}: {==}
    case S.Good{S.PendingRow{c}} S.Fault{}: {==}
    case S.Good{S.PendingRow{c}} S.Good{y}: {==}
    case S.Good{S.EmptyRecord{}} S.Fault{}: {==}
    case S.Good{S.EmptyRecord{}} S.Good{y}: {==}
    case S.Good{S.Field{o,v,r}} S.Fault{}: {==}
    case S.Good{S.Field{o,v,r}} S.Good{y}: {==}

def in_links(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, v: S.Value) ->
  {tidy(S.update(tabled(v),K.pair(S.Table{a},S.Table{b}),17n)) == S.update(tabled(v),K.pair(S.Table{a},S.Table{b}),17n) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Bit{b}}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Limit{s,b}}: {==}
    case S.Good{S.Power{b}}: {==}
    case S.Good{S.Flags{b}}: {==}
    case S.Good{S.Int{w,b}}: {==}
    case S.Good{S.Float{w,b}}: {==}
    case S.Good{S.View{o,s,b}}: {==}
    case S.Good{S.Pair{a,b}}: {==}
    case S.Good{S.Buffer{p,a}}: {==}
    case S.Good{S.Table{r}}: {==}
    case S.Good{S.Row{c}}: {==}
    case S.Good{S.PendingRow{c}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{o,v,r}}: {==}

def in_buckets(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, v: S.Value) ->
  {tidy(S.update(tabled(v),K.pair(S.Table{a},S.Table{b}),16n)) == S.update(tabled(v),K.pair(S.Table{a},S.Table{b}),16n) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Bit{b}}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Limit{s,b}}: {==}
    case S.Good{S.Power{b}}: {==}
    case S.Good{S.Flags{b}}: {==}
    case S.Good{S.Int{w,b}}: {==}
    case S.Good{S.Float{w,b}}: {==}
    case S.Good{S.View{o,s,b}}: {==}
    case S.Good{S.Pair{a,b}}: {==}
    case S.Good{S.Buffer{p,a}}: {==}
    case S.Good{S.Table{r}}: {==}
    case S.Good{S.Row{c}}: {==}
    case S.Good{S.PendingRow{c}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{o,v,r}}: {==}

def past_links(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, v: S.Value, -f: @+v:S.Value -> S.Value,
               same: @+zs:List<&2,List<&2,Nat>> -> {tidy(f(K.pair(S.Table{a},S.Table{zs}))) == f(K.pair(S.Table{a},S.Table{zs})) : S.Value}) ->
  {tidy(S.chain(S.update(tabled(v),K.pair(S.Table{a},S.Table{b}),17n),f)) == S.chain(S.update(tabled(v),K.pair(S.Table{a},S.Table{b}),17n),f) : S.Value}:
  match v:
    case S.Good{S.Table{+zs}}: same(zs)
    case S.Fault{}: {==}
    case S.Good{S.Bit{b}}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Limit{s,b}}: {==}
    case S.Good{S.Power{b}}: {==}
    case S.Good{S.Flags{b}}: {==}
    case S.Good{S.Int{w,b}}: {==}
    case S.Good{S.Float{w,b}}: {==}
    case S.Good{S.View{o,s,b}}: {==}
    case S.Good{S.Pair{a,b}}: {==}
    case S.Good{S.Buffer{p,a}}: {==}
    case S.Good{S.Row{c}}: {==}
    case S.Good{S.PendingRow{c}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{o,v,r}}: {==}

def past_buckets(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, v: S.Value, -f: @+v:S.Value -> S.Value,
               same: @+zs:List<&2,List<&2,Nat>> -> {tidy(f(K.pair(S.Table{zs},S.Table{b}))) == f(K.pair(S.Table{zs},S.Table{b})) : S.Value}) ->
  {tidy(S.chain(S.update(tabled(v),K.pair(S.Table{a},S.Table{b}),16n),f)) == S.chain(S.update(tabled(v),K.pair(S.Table{a},S.Table{b}),16n),f) : S.Value}:
  match v:
    case S.Good{S.Table{+zs}}: same(zs)
    case S.Fault{}: {==}
    case S.Good{S.Bit{b}}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Limit{s,b}}: {==}
    case S.Good{S.Power{b}}: {==}
    case S.Good{S.Flags{b}}: {==}
    case S.Good{S.Int{w,b}}: {==}
    case S.Good{S.Float{w,b}}: {==}
    case S.Good{S.View{o,s,b}}: {==}
    case S.Good{S.Pair{a,b}}: {==}
    case S.Good{S.Buffer{p,a}}: {==}
    case S.Good{S.Row{c}}: {==}
    case S.Good{S.PendingRow{c}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{o,v,r}}: {==}

def at_links(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +at: S.Value, +c: Nat, +v: S.Value) ->
  {tidy(T.write(K.pair(S.Table{a},S.Table{b}),17n,at,c,v)) == T.write(K.pair(S.Table{a},S.Table{b}),17n,at,c,v) : S.Value}:
  %written(b,at,c,v) : {tidy(S.update(_,K.pair(S.Table{a},S.Table{b}),17n)) == S.update(_,K.pair(S.Table{a},S.Table{b}),17n) : S.Value}
  in_links(a,b,K.cell(S.Table{b},at,c,v))

def at_buckets(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +at: S.Value, +c: Nat, +v: S.Value) ->
  {tidy(T.write(K.pair(S.Table{a},S.Table{b}),16n,at,c,v)) == T.write(K.pair(S.Table{a},S.Table{b}),16n,at,c,v) : S.Value}:
  %written(a,at,c,v) : {tidy(S.update(_,K.pair(S.Table{a},S.Table{b}),16n)) == S.update(_,K.pair(S.Table{a},S.Table{b}),16n) : S.Value}
  in_buckets(a,b,K.cell(S.Table{a},at,c,v))

def then_links(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +at: S.Value, +c: Nat, +v: S.Value, -f: @+v:S.Value -> S.Value,
               same: @+zs:List<&2,List<&2,Nat>> -> {tidy(f(K.pair(S.Table{a},S.Table{zs}))) == f(K.pair(S.Table{a},S.Table{zs})) : S.Value}) ->
  {tidy(S.chain(T.write(K.pair(S.Table{a},S.Table{b}),17n,at,c,v),f)) == S.chain(T.write(K.pair(S.Table{a},S.Table{b}),17n,at,c,v),f) : S.Value}:
  %written(b,at,c,v) : {tidy(S.chain(S.update(_,K.pair(S.Table{a},S.Table{b}),17n),f)) == S.chain(S.update(_,K.pair(S.Table{a},S.Table{b}),17n),f) : S.Value}
  past_links(a,b,K.cell(S.Table{b},at,c,v),f,same)

def then_buckets(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +at: S.Value, +c: Nat, +v: S.Value, -f: @+v:S.Value -> S.Value,
               same: @+zs:List<&2,List<&2,Nat>> -> {tidy(f(K.pair(S.Table{zs},S.Table{b}))) == f(K.pair(S.Table{zs},S.Table{b})) : S.Value}) ->
  {tidy(S.chain(T.write(K.pair(S.Table{a},S.Table{b}),16n,at,c,v),f)) == S.chain(T.write(K.pair(S.Table{a},S.Table{b}),16n,at,c,v),f) : S.Value}:
  %written(a,at,c,v) : {tidy(S.chain(S.update(_,K.pair(S.Table{a},S.Table{b}),16n),f)) == S.chain(S.update(_,K.pair(S.Table{a},S.Table{b}),16n),f) : S.Value}
  past_buckets(a,b,K.cell(S.Table{a},at,c,v),f,same)

def closed(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: S.Value, +k: S.Value, +p: S.Value, +at: S.Value) ->
  {tidy(K.closing(K.pair(S.Table{a},S.Table{b}),i,k,p,at)) == K.closing(K.pair(S.Table{a},S.Table{b}),i,k,p,at) : S.Value}:
  then_links(a,b,i,0n,at,
    s => S.choose(S.binary(S.SignedLt{},S.Exact{},p,S.word(0n)),T.write(s,16n,k,0n,i),T.write(s,17n,p,0n,i)),
    +zs => chosen(S.binary(S.SignedLt{},S.Exact{},p,S.word(0n)),T.write(K.pair(S.Table{a},S.Table{zs}),16n,k,0n,i),T.write(K.pair(S.Table{a},S.Table{zs}),17n,p,0n,i),
      at_buckets(a,zs,k,0n,i),at_links(a,zs,p,0n,i)))

def ended(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: S.Value, +k: S.Value, +gap: S.Value) ->
  {tidy(T.ending(K.pair(S.Table{a},S.Table{b}),i,k,gap)) == T.ending(K.pair(S.Table{a},S.Table{b}),i,k,gap) : S.Value}:
  bound(gap,+g => S.bind(S.first(g), +p => S.bind(S.second(g), +at => K.closing(K.pair(S.Table{a},S.Table{b}),i,k,p,at))),
    +g => bound(S.first(S.Good{g}),+p => S.bind(S.second(S.Good{g}), +at => K.closing(K.pair(S.Table{a},S.Table{b}),i,k,p,at)),
      +p => bound(S.second(S.Good{g}),+at => K.closing(K.pair(S.Table{a},S.Table{b}),i,k,S.Good{p},at),
        +at => closed(a,b,i,k,S.Good{p},S.Good{at}))))

def searched(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: S.Value, +k: S.Value, +head: S.Value) ->
  {tidy(K.inner(K.pair(S.Table{a},S.Table{b}),S.Table{b},i,k,head)) == K.inner(K.pair(S.Table{a},S.Table{b}),S.Table{b},i,k,head) : S.Value}:
  bound(head,+at => T.ending(K.pair(S.Table{a},S.Table{b}),i,k,S.trail(S.table(b),0n,True{},i,S.boundary(True{},0n),at)),
    +at => ended(a,b,i,k,S.trail(S.table(b),0n,True{},i,S.boundary(True{},0n),S.Good{at})))

def placed(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: S.Value, +k: S.Value, +head: S.Value, +last: S.Value) ->
  {tidy(K.placing(K.pair(S.Table{a},S.Table{b}),S.Table{b},i,k,head,last)) == K.placing(K.pair(S.Table{a},S.Table{b}),S.Table{b},i,k,head,last) : S.Value}:
  +r = K.pair(S.Table{a},S.Table{b})
  +two = S.chain(T.write(r,17n,last,0n,i), +s => T.write(s,16n,k,1n,i))
  +three = K.inner(r,S.Table{b},i,k,head)
  chosen(S.binary(S.SignedLt{},S.Exact{},last,S.word(0n)),S.chain(T.write(r,16n,k,0n,i), +s => T.write(s,16n,k,1n,i)),
    S.choose(S.binary(S.SignedLt{},S.Exact{},last,i),two,three),
    then_buckets(a,b,k,0n,i,+s => T.write(s,16n,k,1n,i),+zs => at_buckets(zs,b,k,1n,i)),
    chosen(S.binary(S.SignedLt{},S.Exact{},last,i),two,three,
      then_links(a,b,last,0n,i,+s => T.write(s,16n,k,1n,i),+zs => at_buckets(a,zs,k,1n,i)),searched(a,b,i,k,head)))

def linking(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: S.Value, +k: S.Value) ->
  {tidy(T.linking(K.pair(S.Table{a},S.Table{b}),i,k)) == T.linking(K.pair(S.Table{a},S.Table{b}),i,k) : S.Value}:
  +head = S.apply(~S.column,S.table(a),S.apply(~S.pair,k,S.word(0n)))
  bound(S.apply(~S.column,S.table(a),S.apply(~S.pair,k,S.word(1n))),
    +last => K.placing(K.pair(S.Table{a},S.Table{b}),S.Table{b},i,k,head,last),+last => placed(a,b,i,k,head,S.Good{last}))

def link(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: S.Atom, +policy: S.Policy) ->
  {tidy(T.source(K.pair(S.Table{a},S.Table{b}),S.Good{i},policy)) == T.source(K.pair(S.Table{a},S.Table{b}),S.Good{i},policy) : S.Value}:
  +ones = S.boundary(True{},0n)
  bound(T.bucket(K.pair(S.Table{a},S.Table{b}),S.Good{i},T.mask(policy,K.pair(S.Table{a},S.Table{b}))),
    +k => S.chain(T.write(K.pair(S.Table{a},S.Table{b}),17n,S.Good{i},0n,ones), +s => T.linking(s,S.Good{i},k)),
    +k => then_links(a,b,S.Good{i},0n,ones,+s => T.linking(s,S.Good{i},S.Good{k}),+zs => linking(a,zs,S.Good{i},S.Good{k})))
