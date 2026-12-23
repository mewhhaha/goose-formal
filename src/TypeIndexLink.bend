import Base
import ./Semantics.bend as S
import ./TypeIndex.bend as I
import ./TypeLink.bend as T

# type_link sees only the buckets and the links. Lift its result to the
# whole record: the types and the count around them never change.
def pair(x: S.Atom, y: S.Atom) -> S.Value:
  S.Good{S.Field{16n,x,S.Field{17n,y,S.EmptyRecord{}}}}

def full(t: List<&2,List<&2,Nat>>, n: Nat, x: S.Atom, y: S.Atom) -> S.Value:
  S.Good{I.record(t,x,y,S.Word{n})}

def lift(t: List<&2,List<&2,Nat>>, n: Nat, +v: S.Value) -> S.Value:
  S.put(5n,S.table(t),S.put(16n,S.member(v,16n),S.put(17n,S.member(v,17n),S.put(18n,S.word(n),S.blank()))))

def on_choice(+t: List<&2,List<&2,Nat>>, +n: Nat, c: S.Value, +x: S.Value, +y: S.Value) ->
  {lift(t,n,S.choose(c,x,y)) == S.choose(c,lift(t,n,x),lift(t,n,y)) : S.Value}:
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

# The operands before an update are the same in both records.
def on_bind(+t: List<&2,List<&2,Nat>>, +n: Nat, v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value,
            same: @+a:S.Atom -> {lift(t,n,f(S.Good{a})) == g(S.Good{a}) : S.Value}) -> {lift(t,n,S.bind(v,f)) == S.bind(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def on_links(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, v: S.Value) ->
  {lift(t,n,S.update(v,pair(x,y),17n)) == S.update(v,full(t,n,x,y),17n) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def on_buckets(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, v: S.Value) ->
  {lift(t,n,S.update(v,pair(x,y),16n)) == S.update(v,full(t,n,x,y),16n) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def after_links(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value,
                same: @+a:S.Atom -> {lift(t,n,f(pair(x,a))) == g(full(t,n,x,a)) : S.Value}) ->
  {lift(t,n,S.chain(S.update(v,pair(x,y),17n),f)) == S.chain(S.update(v,full(t,n,x,y),17n),g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def after_buckets(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value,
                same: @+a:S.Atom -> {lift(t,n,f(pair(a,y))) == g(full(t,n,a,y)) : S.Value}) ->
  {lift(t,n,S.chain(S.update(v,pair(x,y),16n),f)) == S.chain(S.update(v,full(t,n,x,y),16n),g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

# A new cell value in row at of a table.
def cell(+table: S.Atom, at: S.Value, column: Nat, value: S.Value) -> S.Value:
  S.apply(~S.revise,S.Good{table},S.apply(~S.pair,at,S.apply(~S.pair,S.word(column),value)))

def closing(+r: S.Value, +i: S.Value, +k: S.Value, +p: S.Value, +at: S.Value) -> S.Value:
  S.chain(T.write(r,17n,i,0n,at), +s =>
    S.choose(S.binary(S.SignedLt{},S.Exact{},p,S.word(0n)),T.write(s,16n,k,0n,i),T.write(s,17n,p,0n,i)))

def closed(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Value, +k: S.Value, +p: S.Value, +at: S.Value) ->
  {lift(t,n,closing(pair(x,y),i,k,p,at)) == closing(full(t,n,x,y),i,k,p,at) : S.Value}:
  +low = S.binary(S.SignedLt{},S.Exact{},p,S.word(0n))
  after_links(t,n,x,y,cell(y,i,0n,at),
    s => S.choose(S.binary(S.SignedLt{},S.Exact{},p,S.word(0n)),T.write(s,16n,k,0n,i),T.write(s,17n,p,0n,i)),
    s => S.choose(S.binary(S.SignedLt{},S.Exact{},p,S.word(0n)),T.write(s,16n,k,0n,i),T.write(s,17n,p,0n,i)),
    +a =>
      %on_buckets(t,n,x,a,cell(x,k,0n,i)) : {lift(t,n,S.choose(low,T.write(pair(x,a),16n,k,0n,i),T.write(pair(x,a),17n,p,0n,i))) ==
        S.choose(low,_,T.write(full(t,n,x,a),17n,p,0n,i)) : S.Value}
      %on_links(t,n,x,a,cell(a,p,0n,i)) : {lift(t,n,S.choose(low,T.write(pair(x,a),16n,k,0n,i),T.write(pair(x,a),17n,p,0n,i))) ==
        S.choose(low,lift(t,n,T.write(pair(x,a),16n,k,0n,i)),_) : S.Value}
      on_choice(t,n,low,T.write(pair(x,a),16n,k,0n,i),T.write(pair(x,a),17n,p,0n,i)))

def ended(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Value, +k: S.Value, +gap: S.Value) ->
  {lift(t,n,T.ending(pair(x,y),i,k,gap)) == T.ending(full(t,n,x,y),i,k,gap) : S.Value}:
  on_bind(t,n,gap,
    +g => S.bind(S.first(g), +p => S.bind(S.second(g), +at => closing(pair(x,y),i,k,p,at))),
    +g => S.bind(S.first(g), +p => S.bind(S.second(g), +at => closing(full(t,n,x,y),i,k,p,at))),
    +g => on_bind(t,n,S.first(S.Good{g}),
      +p => S.bind(S.second(S.Good{g}), +at => closing(pair(x,y),i,k,p,at)),
      +p => S.bind(S.second(S.Good{g}), +at => closing(full(t,n,x,y),i,k,p,at)),
      +p => on_bind(t,n,S.second(S.Good{g}),
        +at => closing(pair(x,y),i,k,S.Good{p},at),
        +at => closing(full(t,n,x,y),i,k,S.Good{p},at),
        +at => closed(t,n,x,y,i,k,S.Good{p},S.Good{at}))))

# Append the row to a bucket: an empty one gets a new head as well.
def tail(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Value, +k: S.Value) ->
  {lift(t,n,T.write(pair(x,y),16n,k,1n,i)) == T.write(full(t,n,x,y),16n,k,1n,i) : S.Value}:
  on_buckets(t,n,x,y,cell(x,k,1n,i))

def fresh(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Value, +k: S.Value) ->
  {lift(t,n,S.chain(T.write(pair(x,y),16n,k,0n,i), +s => T.write(s,16n,k,1n,i))) ==
   S.chain(T.write(full(t,n,x,y),16n,k,0n,i), +s => T.write(s,16n,k,1n,i)) : S.Value}:
  after_buckets(t,n,x,y,cell(x,k,0n,i),+s => T.write(s,16n,k,1n,i),+s => T.write(s,16n,k,1n,i),+a => tail(t,n,a,y,i,k))

def behind(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Value, +k: S.Value, +last: S.Value) ->
  {lift(t,n,S.chain(T.write(pair(x,y),17n,last,0n,i), +s => T.write(s,16n,k,1n,i))) ==
   S.chain(T.write(full(t,n,x,y),17n,last,0n,i), +s => T.write(s,16n,k,1n,i)) : S.Value}:
  after_links(t,n,x,y,cell(y,last,0n,i),+s => T.write(s,16n,k,1n,i),+s => T.write(s,16n,k,1n,i),+a => tail(t,n,x,a,i,k))

def inner(+r: S.Value, +y: S.Atom, +i: S.Value, +k: S.Value, +head: S.Value) -> S.Value:
  S.bind(S.boundary(True{},0n), +p => S.bind(head, +at => T.ending(r,i,k,S.trail(S.Good{y},0n,True{},i,p,at))))

def searched(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Value, +k: S.Value, +head: S.Value) ->
  {lift(t,n,inner(pair(x,y),y,i,k,head)) == inner(full(t,n,x,y),y,i,k,head) : S.Value}:
  on_bind(t,n,head,
    +at => T.ending(pair(x,y),i,k,S.trail(S.Good{y},0n,True{},i,S.boundary(True{},0n),at)),
    +at => T.ending(full(t,n,x,y),i,k,S.trail(S.Good{y},0n,True{},i,S.boundary(True{},0n),at)),
    +at => ended(t,n,x,y,i,k,S.trail(S.Good{y},0n,True{},i,S.boundary(True{},0n),S.Good{at})))

def placing(+r: S.Value, +y: S.Atom, +i: S.Value, +k: S.Value, +head: S.Value, +last: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},last,S.word(0n)),
    S.chain(T.write(r,16n,k,0n,i), +s => T.write(s,16n,k,1n,i)),
    S.choose(S.binary(S.SignedLt{},S.Exact{},last,i),
      S.chain(T.write(r,17n,last,0n,i), +s => T.write(s,16n,k,1n,i)),inner(r,y,i,k,head)))

def placed(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Value, +k: S.Value, +head: S.Value, +last: S.Value) ->
  {lift(t,n,placing(pair(x,y),y,i,k,head,last)) == placing(full(t,n,x,y),y,i,k,head,last) : S.Value}:
  +empty = S.binary(S.SignedLt{},S.Exact{},last,S.word(0n))
  +ends = S.binary(S.SignedLt{},S.Exact{},last,i)
  +a1 = S.chain(T.write(pair(x,y),16n,k,0n,i), +s => T.write(s,16n,k,1n,i))
  +a2 = S.chain(T.write(pair(x,y),17n,last,0n,i), +s => T.write(s,16n,k,1n,i))
  +a3 = inner(pair(x,y),y,i,k,head)
  %fresh(t,n,x,y,i,k) : {lift(t,n,placing(pair(x,y),y,i,k,head,last)) == S.choose(empty,_,S.choose(ends,
    S.chain(T.write(full(t,n,x,y),17n,last,0n,i), +s => T.write(s,16n,k,1n,i)),inner(full(t,n,x,y),y,i,k,head))) : S.Value}
  %behind(t,n,x,y,i,k,last) : {lift(t,n,placing(pair(x,y),y,i,k,head,last)) == S.choose(empty,lift(t,n,a1),S.choose(ends,_,inner(full(t,n,x,y),y,i,k,head))) : S.Value}
  %searched(t,n,x,y,i,k,head) : {lift(t,n,placing(pair(x,y),y,i,k,head,last)) == S.choose(empty,lift(t,n,a1),S.choose(ends,lift(t,n,a2),_)) : S.Value}
  %on_choice(t,n,ends,a2,a3) : {lift(t,n,placing(pair(x,y),y,i,k,head,last)) == S.choose(empty,lift(t,n,a1),_) : S.Value}
  on_choice(t,n,empty,a1,S.choose(ends,a2,a3))

def linking(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Value, +k: S.Value) ->
  {lift(t,n,T.linking(pair(x,y),i,k)) == T.linking(full(t,n,x,y),i,k) : S.Value}:
  +head = S.apply(~S.column,S.Good{x},S.apply(~S.pair,k,S.word(0n)))
  on_bind(t,n,S.apply(~S.column,S.Good{x},S.apply(~S.pair,k,S.word(1n))),
    +last => placing(pair(x,y),y,i,k,head,last),+last => placing(full(t,n,x,y),y,i,k,head,last),
    +last => placed(t,n,x,y,i,k,head,S.Good{last}))

def link(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: S.Atom, +y: S.Atom, +i: S.Atom, +policy: S.Policy) ->
  {lift(t,n,T.source(pair(x,y),S.Good{i},policy)) == T.source(full(t,n,x,y),S.Good{i},policy) : S.Value}:
  +ones = S.boundary(True{},0n)
  on_bind(t,n,T.bucket(pair(x,y),S.Good{i},T.mask(policy,pair(x,y))),
    +k => S.chain(T.write(pair(x,y),17n,S.Good{i},0n,ones), +s => T.linking(s,S.Good{i},k)),
    +k => S.chain(T.write(full(t,n,x,y),17n,S.Good{i},0n,ones), +s => T.linking(s,S.Good{i},k)),
    +k => after_links(t,n,x,y,cell(y,S.Good{i},0n,ones),+s => T.linking(s,S.Good{i},S.Good{k}),+s => T.linking(s,S.Good{i},S.Good{k}),
      +a => linking(t,n,x,a,S.Good{i},S.Good{k})))
