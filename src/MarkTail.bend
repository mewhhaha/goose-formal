import Base
import ./Bits.bend as Bits
import ./Bounds.bend as D
import ./Links.bend as H
import ./ListLinks.bend as L
import ./MarkRow.bend as R
import ./Residue.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as G
import ./Token.bend as T

# A recursive query answers for the row's tail first. The rows it
# returns include every answer cached on the way, and the caller caches
# its own answer in those rows.
type Reply is Data:
  Failed{}
  Found{answer: Bool, rows: List<&2,List<&2,Nat>>}

def owner(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{0n,S.Table{xs},S.Field{1n,S.Table{ys},S.EmptyRecord{}}}

def value(xs: List<&2,List<&2,Nat>>, r: Reply) -> S.Value:
  match r:
    case Failed{}: S.Fault{}
    case Found{b,ys}: S.Good{S.Pair{S.Bit{b},owner(xs,ys)}}

def cell(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def code(b: Bool) -> Nat:
  Bool.pick(Nat,b,2n,1n)

def cached(+b: Bool, ys: List<&2,List<&2,Nat>>, i: Nat) -> Reply:
  Found{b,S.replaced(ys,i,1n,code(b))}

def publish(r: Reply, i: Nat) -> Reply:
  match r:
    case Failed{}: Failed{}
    case Found{b,ys}: cached(b,ys,i)

def inside(b: Bool, r: Reply) -> Reply:
  Bool.pick(Reply,b,r,Failed{})

# A cached answer returns at once. A negative first link has no tail.
# Otherwise the second link names the tail, or is negative too.
def round(b: Bool, fresh: Bool, hit: Reply, first: Bool, none: Reply, a: Bool, second: Bool,
          empty: Reply, tail: Reply, i: Nat) -> Reply:
  inside(b,Bool.pick(Reply,fresh,Bool.pick(Reply,first,none,
    inside(a,publish(Bool.pick(Reply,second,empty,tail),i))),hit))

# Nothing is written before the recursive call, so every level reads
# the rows from the entry.
def search(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> Reply:
  match n:
    case 0n: Failed{}
    case 1n+k:
      +old = cell(ys,i,1n)
      +node = cell(ys,i,0n)
      +next = cell(xs,node,1n)
      round(Nat.is_lt(i,S.rows(ys)),Nat.is_eq(old,0n),Found{Nat.is_eq(old,2n),ys},Cmp.is_lt(Z.compare(node,0n)),cached(True{},ys,i),
        Nat.is_lt(node,S.rows(xs)),Cmp.is_lt(Z.compare(next,0n)),Found{True{},ys},search(k,xs,ys,next),i)

def result(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat) -> Reply:
  search(1n+S.rows(ys),xs,ys,i)

# Links run strictly backwards in both tables, so every tail has a
# smaller index and the search never runs out of depth.
def Ok(r: Reply) -> Type:
  match r:
    case Failed{}: Empty
    case Found{b,ys}: Unit

def truth(b: Bool, ok: {b == True{} : Bool}) -> D.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : D.Truth(_)
  Unit{}

def proved(b: Bool, ok: D.Truth(b)) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def strict(neg: Bool, b: Bool, ok: D.Truth(Bool.or(neg,b)), here: {neg == False{} : Bool}) -> {b == True{} : Bool}:
  match neg:
    case True{}: Empty.absurd({b == True{} : Bool},%here : D.Truth(_) Unit{})
    case False{}: proved(b,ok)

def low(+x: Nat, +y: Nat, ok: {Nat.is_lt(x,y) == True{} : Bool}) -> Z.Below(x,y):
  B.below(x,y,truth(Nat.is_lt(x,y),ok))

def shrink(+x: Nat, +y: Nat, +n: Nat, a: {Nat.is_lt(x,y) == True{} : Bool}, b: {Nat.is_lt(y,1n+n) == True{} : Bool}) ->
  {Nat.is_lt(x,n) == True{} : Bool}:
  H.smaller(x,n,G.grow(x,y,n,low(x,y,a),low(y,1n+n,b)))

def within(+i: Nat, +a: Nat, +b: Nat, below: D.Truth(Nat.is_lt(i,a)), le: D.Truth(Nat.is_le(a,b))) -> D.Truth(Nat.is_lt(i,b)):
  match i a b:
    case 0n 0n _: match below:
    case 1n+x 0n _: match below:
    case _ 1n+y 0n: match le:
    case 0n 1n+y 1n+z: Unit{}
    case 1n+x 1n+y 1n+z: within(x,y,z,below,le)

def later(i: Nat, n: Nat, ok: D.Truth(Nat.is_lt(i,n))) -> D.Truth(Nat.is_lt(i,1n+n)):
  match i n:
    case 0n _: Unit{}
    case 1n+x 0n: match ok:
    case 1n+x 1n+y: later(x,y,ok)

def before(+x: Nat, +y: Nat, +n: Nat, a: {Nat.is_lt(x,y) == True{} : Bool}, b: {Nat.is_lt(y,n) == True{} : Bool}) ->
  {Nat.is_lt(x,n) == True{} : Bool}:
  shrink(x,y,n,a,proved(Nat.is_lt(y,1n+n),later(y,n,truth(Nat.is_lt(y,n),b))))

def widen(+i: Nat, +a: Nat, +b: Nat, below: {Nat.is_lt(i,a) == True{} : Bool}, le: {Nat.is_le(a,b) == True{} : Bool}) ->
  {Nat.is_lt(i,b) == True{} : Bool}:
  proved(Nat.is_lt(i,b),within(i,a,b,truth(Nat.is_lt(i,a),below),truth(Nat.is_le(a,b),le)))

def back(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, sorted: {S.descending(xs,0n,k,False{}) == True{} : Bool},
         inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, sign: {Cmp.is_lt(Z.compare(cell(xs,i,k),0n)) == False{} : Bool}) ->
  {Nat.is_lt(cell(xs,i,k),i) == True{} : Bool}:
  +x = cell(xs,i,k)
  strict(Cmp.is_lt(Z.compare(x,0n)),Nat.is_lt(x,i),
    H.link(xs,k,False{},i,truth(S.descending(xs,0n,k,False{}),sorted),low(i,S.rows(xs),inside)),sign)

def answered(b: Bool, fresh: Bool, +hit: Bool, +ys: List<&2,List<&2,Nat>>, first: Bool, a: Bool, second: Bool, tail: Reply, +i: Nat,
             here: {b == True{} : Bool}, node: {first == False{} : Bool} -> {a == True{} : Bool},
             next: {first == False{} : Bool} -> {second == False{} : Bool} -> Ok(tail)) ->
  Ok(round(b,fresh,Found{hit,ys},first,cached(True{},ys,i),a,second,Found{True{},ys},tail,i)):
  match b fresh first a second tail:
    case False{} _ _ _ _ _: %here : D.Truth(Bool.not(_)) Unit{}
    case True{} False{} _ _ _ _: Unit{}
    case True{} True{} True{} _ _ _: Unit{}
    case True{} True{} False{} False{} _ _: %node({==}) : D.Truth(Bool.not(_)) Unit{}
    case True{} True{} False{} True{} True{} _: Unit{}
    case True{} True{} False{} True{} False{} Found{v,zs}: Unit{}
    case True{} True{} False{} True{} False{} Failed{}: next({==},{==})

def reach(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          +keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool}, +le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool},
          sign: {Cmp.is_lt(Z.compare(cell(ys,i,0n),0n)) == False{} : Bool}) ->
  {Nat.is_lt(cell(ys,i,0n),S.rows(xs)) == True{} : Bool}:
  +node = cell(ys,i,0n)
  widen(node,S.rows(ys),S.rows(xs),before(node,i,S.rows(ys),back(ys,i,0n,keys,inside,sign),inside),le)

def tail(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         +keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool}, +links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
         +le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool},
         +first: {Cmp.is_lt(Z.compare(cell(ys,i,0n),0n)) == False{} : Bool},
         second: {Cmp.is_lt(Z.compare(cell(xs,cell(ys,i,0n),1n),0n)) == False{} : Bool}) ->
  {Nat.is_lt(cell(xs,cell(ys,i,0n),1n),i) == True{} : Bool}:
  +node = cell(ys,i,0n)
  before(cell(xs,node,1n),node,i,back(xs,node,1n,links,reach(xs,ys,i,inside,keys,le,first),second),back(ys,i,0n,keys,inside,first))

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
           +small: {Nat.is_lt(i,n) == True{} : Bool}, +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           +keys: {S.descending(ys,0n,0n,False{}) == True{} : Bool}, +links: {S.descending(xs,0n,1n,False{}) == True{} : Bool},
           +le: {Nat.is_le(S.rows(ys),S.rows(xs)) == True{} : Bool}) -> Ok(search(n,xs,ys,i)):
  match n:
    case 0n: Empty.absurd(Empty,Bits.impossible(i,B.below(i,0n,truth(Nat.is_lt(i,0n),small))))
    case 1n+ +k:
      +node = cell(ys,i,0n)
      +next = cell(xs,node,1n)
      answered(Nat.is_lt(i,S.rows(ys)),Nat.is_eq(cell(ys,i,1n),0n),Nat.is_eq(cell(ys,i,1n),2n),ys,Cmp.is_lt(Z.compare(node,0n)),
        Nat.is_lt(node,S.rows(xs)),Cmp.is_lt(Z.compare(next,0n)),search(k,xs,ys,next),i,inside,
        first => reach(xs,ys,i,inside,keys,le,first),
        +first => +second => finite(k,xs,ys,next,
          shrink(next,i,k,tail(xs,ys,i,inside,keys,links,le,first,second),small),
          before(next,i,S.rows(ys),tail(xs,ys,i,inside,keys,links,le,first,second),inside),keys,links,le))

def entry(a: Bool, b: Bool, c: Bool, d: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.binary(S.And{},S.Exact{},S.bit(c),S.bit(d)))

def facts(-P: Type, a: Bool, b: Bool, c: Bool, d: Bool, ok: T.Active(entry(a,b,c,d)),
          f: {a == True{} : Bool} -> {b == True{} : Bool} -> {c == True{} : Bool} -> {d == True{} : Bool} -> P) -> P:
  match a b c d:
    case True{} True{} True{} True{}: f({==},{==},{==},{==})
    case False{} _ _ _: match ok:
    case True{} False{} _ _: match ok:
    case True{} True{} False{} _: match ok:
    case True{} True{} True{} False{}: match ok:

def safe(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
         ok: {entry(S.descending(ys,0n,0n,False{}),S.descending(xs,0n,1n,False{}),Nat.is_le(S.rows(ys),S.rows(xs)),
           Nat.is_lt(i,S.rows(ys))) == S.bit(True{}) : S.Value}) -> Ok(result(xs,ys,i)):
  +keys = S.descending(ys,0n,0n,False{})
  +links = S.descending(xs,0n,1n,False{})
  +le = Nat.is_le(S.rows(ys),S.rows(xs))
  +inside = Nat.is_lt(i,S.rows(ys))
  facts(Ok(result(xs,ys,i)),keys,links,le,inside,T.yes(entry(keys,links,le,inside),ok),
    a => b => c => +d => finite(1n+S.rows(ys),xs,ys,i,
      proved(Nat.is_lt(i,1n+S.rows(ys)),later(i,S.rows(ys),truth(inside,d))),d,a,b,c))

def defined(r: Reply, xs: List<&2,List<&2,Nat>>, ok: Ok(r)) -> (&answer:S.Atom -> {value(xs,r) == S.Good{answer} : S.Value}):
  match r:
    case Failed{}: match ok:
    case Found{+b,+ys}:
      +xs = xs
      (S.Pair{S.Bit{b},owner(xs,ys)},{==})
