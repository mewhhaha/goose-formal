import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./RowSlot.bend as R
import ./ListLinks.bend as L
import ./FactRow.bend as Q

# The source reads and writes the record through these steps. They work on
# values, so the checked model and the source tree share them.
def cell(+r: S.Value, +key: Nat, +v: S.Value, +c: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,key),S.apply(~S.pair,v,S.word(c)))

def change(+r: S.Value, +key: Nat, +v: S.Value, +c: Nat, +x: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.member(r,key),S.apply(~S.pair,v,S.apply(~S.pair,S.word(c),x))),r,key)

def join(+r: S.Value, +key: Nat, +v: S.Value, +c: Nat, +f: S.Value) -> S.Value:
  change(r,key,v,c,S.binary(S.BitOr{32n},S.Exact{},cell(r,key,v,c),f))

def add(+r: S.Value, +key: Nat, +v: S.Value, +c: Nat, +d: S.Value, +p: S.Policy) -> S.Value:
  change(r,key,v,c,S.calculate_at(31n,S.Plus{},False{},p,cell(r,key,v,c),d))

def two(+r: S.Value, +key: Nat, +v: S.Value, +c: Nat, +f: S.Value, +d: S.Value, +p: S.Policy) -> S.Value:
  S.chain(join(r,key,v,c,f),+u => S.chain(add(u,key,v,1n+c,d,p),+w => w))

# One of the two tables whose rows hold facts.
type Side is Data:
  Symbols{}
  Entries{}

def field(w: Side) -> Nat:
  match w:
    case Symbols{}: 3n
    case Entries{}: 5n

def rows(t: Q.Facts, w: Side) -> List<&2,List<&2,Nat>>:
  match t w:
    case Q.Facts{xs,ys,zs,n,o} Symbols{}: xs
    case Q.Facts{xs,ys,zs,n,o} Entries{}: ys

def second(+t: Q.Facts, +w: Side, +j: Nat, +c: Nat, +d: Nat, +p: S.Policy, u: S.Value) -> S.Value:
  S.chain(S.update(u,Q.record(t),field(w)),+u => S.chain(add(u,field(w),S.word(j),1n+c,S.word(d),p),+w => w))

def chained(+r: S.Value) -> {S.chain(r,+w => w) == r : S.Value}:
  match r:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def cover3(x: S.Value, +xs: List<&2,List<&2,Nat>>, +us: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool) ->
  {S.update(x,Q.record(Q.Facts{us,ys,zs,n,o}),3n) == S.update(x,Q.record(Q.Facts{xs,ys,zs,n,o}),3n) : S.Value}:
  match x:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def cover5(x: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +us: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool) ->
  {S.update(x,Q.record(Q.Facts{xs,us,zs,n,o}),5n) == S.update(x,Q.record(Q.Facts{xs,ys,zs,n,o}),5n) : S.Value}:
  match x:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def moved(+x: S.Value, +key: Nat, +t: Q.Facts, +u: Q.Facts, same: {S.update(x,Q.record(u),key) == S.update(x,Q.record(t),key) : S.Value}) ->
  {S.chain(S.update(x,Q.record(u),key),+w => w) == S.update(x,Q.record(t),key) : S.Value}:
  %same : {S.chain(S.update(x,Q.record(u),key),+w => w) == _ : S.Value}
  chained(S.update(x,Q.record(u),key))

def again(+t: Q.Facts, +w: Side, +us: List<&2,List<&2,Nat>>, +j: Nat, +c: Nat, +d: Nat, +p: S.Policy) ->
  {second(t,w,j,c,d,p,S.table(us)) ==
   S.update(Q.stored(us,j,1n+c,S.calculate_at(31n,S.Plus{},False{},p,S.within(Nat.is_lt(j,S.rows(us)),S.word(S.cell(S.row_at(us,j),1n+c))),S.word(d))),Q.record(t),field(w)) : S.Value}:
  match t w:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Symbols{}:
      +x = Q.stored(us,j,1n+c,S.calculate_at(31n,S.Plus{},False{},p,S.within(Nat.is_lt(j,S.rows(us)),S.word(S.cell(S.row_at(us,j),1n+c))),S.word(d)))
      moved(x,3n,Q.Facts{xs,ys,zs,n,o},Q.Facts{us,ys,zs,n,o},cover3(x,xs,us,ys,zs,n,o))
    case Q.Facts{+xs,+ys,+zs,+n,+o} Entries{}:
      +x = Q.stored(us,j,1n+c,S.calculate_at(31n,S.Plus{},False{},p,S.within(Nat.is_lt(j,S.rows(us)),S.word(S.cell(S.row_at(us,j),1n+c))),S.word(d)))
      moved(x,5n,Q.Facts{xs,ys,zs,n,o},Q.Facts{xs,us,zs,n,o},cover5(x,xs,ys,us,zs,n,o))

def marks(+ys: List<&2,List<&2,Nat>>, +j: Nat, +c: Nat, +f: Nat, b: Bool) -> S.Value:
  S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(j),S.apply(~S.pair,S.word(c),
    S.binary(S.BitOr{32n},S.Exact{},S.within(b,S.word(S.cell(S.row_at(ys,j),c))),S.word(f)))))

def opened(+t: Q.Facts, +w: Side, +j: Nat, +c: Nat, +f: Nat, +d: Nat, +p: S.Policy) ->
  {two(Q.record(t),field(w),S.word(j),c,S.word(f),S.word(d),p) ==
   second(t,w,j,c,d,p,marks(rows(t,w),j,c,f,Nat.is_lt(j,S.rows(rows(t,w))))) : S.Value}:
  match t w:
    case Q.Facts{xs,ys,zs,n,o} Symbols{}: {==}
    case Q.Facts{xs,ys,zs,n,o} Entries{}: {==}

def vanished(+t: Q.Facts, +w: Side, +j: Nat, +c: Nat, +f: Nat, +d: Nat, +p: S.Policy) ->
  {second(t,w,j,c,d,p,S.Fault{}) == S.update(S.Fault{},Q.record(t),field(w)) : S.Value}:
  match t w:
    case Q.Facts{xs,ys,zs,n,o} Symbols{}: {==}
    case Q.Facts{xs,ys,zs,n,o} Entries{}: {==}

def decided(b: Bool, +t: Q.Facts, +w: Side, +j: Nat, +c: Nat, +f: Nat, +d: Nat, +p: S.Policy, +here: {Nat.is_lt(j,S.rows(rows(t,w))) == b : Bool}) ->
  {second(t,w,j,c,d,p,marks(rows(t,w),j,c,f,b)) ==
   S.update(S.within(b,(+us => Q.stored(us,j,1n+c,Q.added(us,j,1n+c,d,p)))(Q.flagged(rows(t,w),j,c,f))),Q.record(t),field(w)) : S.Value}:
  match b:
    case False{}: vanished(t,w,j,c,f,d,p)
    case True{}:
      +ys = rows(t,w)
      +e = Q.either(S.cell(S.row_at(ys,j),c),f)
      +us = Q.flagged(ys,j,c,f)
      +still : {Nat.is_lt(j,S.rows(us)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(us),S.rows(ys),R.size(ys,j,c,e)) : {Nat.is_lt(j,_) == True{} : Bool} here
      +end = S.update(Q.stored(us,j,1n+c,Q.added(us,j,1n+c,d,p)),Q.record(t),field(w))
      %Equal.sym(S.Value,S.set_row(ys,j,c,e),S.table(us),L.allowed(ys,j,c,e,here)) : {second(t,w,j,c,d,p,_) == end : S.Value}
      %Equal.sym(S.Value,second(t,w,j,c,d,p,S.table(us)),
          S.update(Q.stored(us,j,1n+c,S.calculate_at(31n,S.Plus{},False{},p,S.within(Nat.is_lt(j,S.rows(us)),S.word(S.cell(S.row_at(us,j),1n+c))),S.word(d))),Q.record(t),field(w)),
          again(t,w,us,j,c,d,p)) : {_ == end : S.Value}
      %Equal.sym(Bool,Nat.is_lt(j,S.rows(us)),True{},still) :
        {S.update(Q.stored(us,j,1n+c,S.calculate_at(31n,S.Plus{},False{},p,S.within(_,S.word(S.cell(S.row_at(us,j),1n+c))),S.word(d))),Q.record(t),field(w)) == end : S.Value}
      {==}

def merged(+t: Q.Facts, +w: Side, +j: Nat, +c: Nat, +f: Nat, +d: Nat, +p: S.Policy) ->
  {two(Q.record(t),field(w),S.word(j),c,S.word(f),S.word(d),p) == S.update(Q.merged(rows(t,w),j,c,f,d,p),Q.record(t),field(w)) : S.Value}:
  %decided(Nat.is_lt(j,S.rows(rows(t,w))),t,w,j,c,f,d,p,{==}) : {two(Q.record(t),field(w),S.word(j),c,S.word(f),S.word(d),p) == _ : S.Value}
  opened(t,w,j,c,f,d,p)
