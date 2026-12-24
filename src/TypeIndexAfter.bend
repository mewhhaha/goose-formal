import Base
import ./Semantics.bend as S
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeIndexShape.bend as H
import ./TypeLink.bend as T
import ./Wasm.bend as W

# The machine goes on with both tables of a nested update or stops. The
# source does the same with the whole record.
def one_table(+a: List<&2,List<&2,Nat>>, q: S.Value, +t: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +x: W.Slot, +y: W.Slot,
    +d0: X.Place, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, -out: W.IndexTurn -> S.Value, -g: @+v:S.Value -> S.Value,
    bad: {out(W.BadIndex{}) == S.Fault{} : S.Value},
    good: @+a:List<&2,List<&2,Nat>> -> @+b:List<&2,List<&2,Nat>> ->
      {out(W.AgainIndex{X.fields(t,a,b,k,d0,h0,d1,h1,d2,h2),x,y}) == g(K.full(t,n,S.Table{a},S.Table{b})) : S.Value}) ->
  {out(X.again(X.both(S.put(16n,S.table(a),S.put(17n,H.tabled(q),S.blank()))),X.fields(t,X.buckets(S.put(16n,S.table(a),S.put(17n,H.tabled(q),S.blank()))),X.links(S.put(16n,S.table(a),S.put(17n,H.tabled(q),S.blank()))),k,d0,h0,d1,h1,d2,h2),x,y)) == S.chain(K.lift(t,n,S.put(16n,S.table(a),S.put(17n,H.tabled(q),S.blank()))),g) : S.Value}:
  match q:
    case S.Good{S.Table{+b}}: good(a,b)
    case S.Fault{}: bad
    case S.Good{S.Bit{z1}}: bad
    case S.Good{S.Word{z1}}: bad
    case S.Good{S.Limit{z1,z2}}: bad
    case S.Good{S.Power{z1}}: bad
    case S.Good{S.Flags{z1}}: bad
    case S.Good{S.Int{z1,z2}}: bad
    case S.Good{S.Float{z1,z2}}: bad
    case S.Good{S.View{z1,z2,z3}}: bad
    case S.Good{S.Pair{z1,z2}}: bad
    case S.Good{S.Buffer{z1,z2}}: bad
    case S.Good{S.Row{z1}}: bad
    case S.Good{S.PendingRow{z1}}: bad
    case S.Good{S.EmptyRecord{}}: bad
    case S.Good{S.Field{z1,z2,z3}}: bad

def two_tables(p: S.Value, +q: S.Value, +t: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +x: W.Slot, +y: W.Slot,
    +d0: X.Place, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, -out: W.IndexTurn -> S.Value, -g: @+v:S.Value -> S.Value,
    bad: {out(W.BadIndex{}) == S.Fault{} : S.Value},
    good: @+a:List<&2,List<&2,Nat>> -> @+b:List<&2,List<&2,Nat>> ->
      {out(W.AgainIndex{X.fields(t,a,b,k,d0,h0,d1,h1,d2,h2),x,y}) == g(K.full(t,n,S.Table{a},S.Table{b})) : S.Value}) ->
  {out(X.again(X.both(S.put(16n,H.tabled(p),S.put(17n,H.tabled(q),S.blank()))),X.fields(t,X.buckets(S.put(16n,H.tabled(p),S.put(17n,H.tabled(q),S.blank()))),X.links(S.put(16n,H.tabled(p),S.put(17n,H.tabled(q),S.blank()))),k,d0,h0,d1,h1,d2,h2),x,y)) == S.chain(K.lift(t,n,S.put(16n,H.tabled(p),S.put(17n,H.tabled(q),S.blank()))),g) : S.Value}:
  match p:
    case S.Good{S.Table{+a}}: one_table(a,q,t,n,k,x,y,d0,h0,d1,h1,d2,h2,out,g,bad,good)
    case S.Fault{}: bad
    case S.Good{S.Bit{z1}}: bad
    case S.Good{S.Word{z1}}: bad
    case S.Good{S.Limit{z1,z2}}: bad
    case S.Good{S.Power{z1}}: bad
    case S.Good{S.Flags{z1}}: bad
    case S.Good{S.Int{z1,z2}}: bad
    case S.Good{S.Float{z1,z2}}: bad
    case S.Good{S.View{z1,z2,z3}}: bad
    case S.Good{S.Pair{z1,z2}}: bad
    case S.Good{S.Buffer{z1,z2}}: bad
    case S.Good{S.Row{z1}}: bad
    case S.Good{S.PendingRow{z1}}: bad
    case S.Good{S.EmptyRecord{}}: bad
    case S.Good{S.Field{z1,z2,z3}}: bad

def shaped(+v: S.Value, same: {H.tidy(v) == v : S.Value}, +t: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +x: W.Slot, +y: W.Slot,
    +d0: X.Place, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, -out: W.IndexTurn -> S.Value, -g: @+v:S.Value -> S.Value,
    bad: {out(W.BadIndex{}) == S.Fault{} : S.Value},
    good: @+a:List<&2,List<&2,Nat>> -> @+b:List<&2,List<&2,Nat>> ->
      {out(W.AgainIndex{X.fields(t,a,b,k,d0,h0,d1,h1,d2,h2),x,y}) == g(K.full(t,n,S.Table{a},S.Table{b})) : S.Value}) ->
  {out(X.again(X.both(v),X.fields(t,X.buckets(v),X.links(v),k,d0,h0,d1,h1,d2,h2),x,y)) == S.chain(K.lift(t,n,v),g) : S.Value}:
  %same : {out(X.again(X.both(_),X.fields(t,X.buckets(_),X.links(_),k,d0,h0,d1,h1,d2,h2),x,y)) == S.chain(K.lift(t,n,_),g) : S.Value}
  two_tables(S.member(v,16n),S.member(v,17n),t,n,k,x,y,d0,h0,d1,h1,d2,h2,out,g,bad,good)

def after(+v: S.Value, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +policy: S.Policy,
    ran: {T.source(K.pair(S.Table{a},S.Table{b}),S.word(i),policy) == v : S.Value}, +t: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +x: W.Slot, +y: W.Slot,
    +d0: X.Place, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, -out: W.IndexTurn -> S.Value, -g: @+v:S.Value -> S.Value,
    bad: {out(W.BadIndex{}) == S.Fault{} : S.Value},
    good: @+a:List<&2,List<&2,Nat>> -> @+b:List<&2,List<&2,Nat>> ->
      {out(W.AgainIndex{X.fields(t,a,b,k,d0,h0,d1,h1,d2,h2),x,y}) == g(K.full(t,n,S.Table{a},S.Table{b})) : S.Value}) ->
  {out(X.again(X.both(v),X.fields(t,X.buckets(v),X.links(v),k,d0,h0,d1,h1,d2,h2),x,y)) == S.chain(T.source(K.full(t,n,S.Table{a},S.Table{b}),S.word(i),policy),g) : S.Value}:
  +r = T.source(K.pair(S.Table{a},S.Table{b}),S.word(i),policy)
  %ran : {out(X.again(X.both(_),X.fields(t,X.buckets(_),X.links(_),k,d0,h0,d1,h1,d2,h2),x,y)) == S.chain(T.source(K.full(t,n,S.Table{a},S.Table{b}),S.word(i),policy),g) : S.Value}
  %K.link(t,n,S.Table{a},S.Table{b},S.Word{i},policy) : {out(X.again(X.both(r),X.fields(t,X.buckets(r),X.links(r),k,d0,h0,d1,h1,d2,h2),x,y)) == S.chain(_,g) : S.Value}
  shaped(r,H.link(a,b,S.Word{i},policy),t,n,k,x,y,d0,h0,d1,h1,d2,h2,out,g,bad,good)
