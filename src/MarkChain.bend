import Base
import ./ListLinks.bend as L
import ./Refine.bend as F
import ./Bounds.bend as D
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TableRoles.bend as R
import ./Token.bend as T

# A cursor reads links from the first table. Each visit marks its row
# in the second table before the next link is read. Both the hit and
# the exhausted result carry every write made on the way.
def marked(ys: List<&2,List<&2,Nat>>, i: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ys,i,1n,1n)

def answer(b: Bool, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Pair{S.Bit{b},R.owner(xs,ys)}

# A negative cursor ends the walk without a read. The type row must
# exist to be marked. The node row must exist only after a miss.
def visit(sign: Cmp, b: Bool, hit: Bool, yes: S.Value, no: S.Value, next: S.Value) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(b,Bool.pick(S.Value,hit,yes,next)))

def search(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +zs = marked(ys,i)
      visit(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),Nat.is_eq(R.value(ys,i,1n),1n),
        S.Good{answer(False{},xs,zs)},S.Good{answer(True{},xs,ys)},
        S.within(Nat.is_lt(i,S.rows(xs)),search(k,xs,zs,R.value(xs,i,1n))))

def result(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  search(1n+S.rows(xs),xs,ys,i)

# One call reads the old width, writes the new one and compares the
# old value. The first argument is that read; the second is the table
# after its checked write.
def call(+w: S.Value, u: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: S.Policy) -> S.Value:
  S.seq(w,S.chain(S.update(u,S.Good{R.owner(xs,ys)},1n),
    +v => S.apply(~S.pair,S.binary(S.Eq{},p,w,S.word(1n)),v)))

def called(+b: Bool, +old: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>,
           +p: S.Policy) ->
  {call(S.within(b,S.word(old)),S.within(b,S.table(zs)),xs,ys,p) ==
   S.within(b,S.Good{answer(Nat.is_eq(old,1n),xs,zs)}) : S.Value}:
  match b p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} _: {==}

def mark(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {call(S.within(Nat.is_lt(i,S.rows(ys)),S.word(R.value(ys,i,1n))),S.set_row(ys,i,1n,1n),xs,ys,p) ==
   S.within(Nat.is_lt(i,S.rows(ys)),S.Good{answer(Nat.is_eq(R.value(ys,i,1n),1n),xs,marked(ys,i))}) : S.Value}:
  +b = Nat.is_lt(i,S.rows(ys))
  +old = R.value(ys,i,1n)
  +zs = marked(ys,i)
  %Equal.sym(S.Value,S.set_row(ys,i,1n,1n),S.within(b,S.table(zs)),L.edit(ys,i,1n,1n)) :
    {call(S.within(b,S.word(old)),_,xs,ys,p) == S.within(b,S.Good{answer(Nat.is_eq(old,1n),xs,zs)}) : S.Value}
  called(b,old,xs,ys,zs,p)

# Entry checks repeat the bound that the read and the write already
# need. A call outside the table faults with or without them.
def guarded(+b: Bool, +w: S.Value, u: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: S.Policy) -> S.Value:
  S.choose(S.bit(b),S.seq(w,S.chain(S.choose(S.bit(b),S.update(u,S.Good{R.owner(xs,ys)},1n),S.Fault{}),
    +v => S.apply(~S.pair,S.binary(S.Eq{},p,w,S.word(1n)),v))),S.Fault{})

def unguarded(+b: Bool, +old: Nat, +u: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: S.Policy) ->
  {guarded(b,S.within(b,S.word(old)),u,xs,ys,p) == call(S.within(b,S.word(old)),u,xs,ys,p) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def checked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {guarded(Nat.is_lt(i,S.rows(ys)),S.within(Nat.is_lt(i,S.rows(ys)),S.word(R.value(ys,i,1n))),
     S.set_row(ys,i,1n,1n),xs,ys,p) ==
   S.within(Nat.is_lt(i,S.rows(ys)),S.Good{answer(Nat.is_eq(R.value(ys,i,1n),1n),xs,marked(ys,i))}) : S.Value}:
  +b = Nat.is_lt(i,S.rows(ys))
  +old = R.value(ys,i,1n)
  +w = S.within(b,S.word(old))
  +u = S.set_row(ys,i,1n,1n)
  +done : S.Value = S.within(b,S.Good{answer(Nat.is_eq(old,1n),xs,marked(ys,i))})
  Equal.trans(S.Value,guarded(b,w,u,xs,ys,p),call(w,u,xs,ys,p),done,unguarded(b,old,u,xs,ys,p),mark(xs,ys,i,p))

# The first table never changes, and a mark keeps the length of the
# second. Its bound therefore holds again at every later visit.
def chain(n: Nat, xs: List<&2,List<&2,Nat>>, seen: List<&2,Nat>, i: Nat) -> Bool:
  S.acyclic(n,xs,1n,False{},S.Always{},seen,i)

def within_bound(i: Nat, a: Nat, b: Nat, below: D.Truth(Nat.is_lt(i,a)), le: D.Truth(Nat.is_le(a,b))) ->
  D.Truth(Nat.is_lt(i,b)):
  match i a b:
    case 0n 0n _: match below:
    case 1n+x 0n _: match below:
    case _ 1n+y 0n: match le:
    case 0n 1n+y 1n+z: Unit{}
    case 1n+x 1n+y 1n+z: within_bound(x,y,z,below,le)

def impossible(-P: Type, absurd: Empty) -> P:
  match absurd:

def one(+sign: Cmp, +a: Bool, +seen: Bool, +more: Bool, +b: Bool, +hit: Bool, +yes: S.Atom, +no: S.Atom, +next: S.Value,
        ok: D.Truth(Bool.or(Cmp.is_lt(sign),Bool.and(a,Bool.and(Bool.not(seen),more)))),
        bound: D.Truth(a) -> D.Truth(b), take: D.Truth(more) -> F.Defined(next)) ->
  F.Defined(visit(sign,b,hit,S.Good{yes},S.Good{no},S.within(a,next))):
  match sign a seen b hit:
    case LT{} _ _ _ _: Unit{}
    case EQ{} False{} _ _ _: match ok:
    case GT{} False{} _ _ _: match ok:
    case EQ{} True{} True{} _ _: match ok:
    case GT{} True{} True{} _ _: match ok:
    case EQ{} True{} False{} False{} _: impossible(Empty,bound(Unit{}))
    case GT{} True{} False{} False{} _: impossible(Empty,bound(Unit{}))
    case EQ{} True{} False{} True{} True{}: Unit{}
    case GT{} True{} False{} True{} True{}: Unit{}
    case EQ{} True{} False{} True{} False{}: take(ok)
    case GT{} True{} False{} True{} False{}: take(ok)

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +seen: List<&2,Nat>, +j: Nat,
           +le: {Nat.is_le(S.rows(xs),S.rows(ys)) == True{} : Bool}, ok: D.Truth(chain(n,xs,seen,j))) ->
  F.Defined(search(n,xs,ys,j)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +next = R.value(xs,j,1n)
      +zs = marked(ys,j)
      one(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),S.seen(seen,j),chain(k,xs,j <> seen,next),
        Nat.is_lt(j,S.rows(ys)),Nat.is_eq(R.value(ys,j,1n),1n),answer(False{},xs,zs),answer(True{},xs,ys),
        search(k,xs,zs,next),ok,
        here => within_bound(j,S.rows(xs),S.rows(ys),here,%Equal.sym(Bool,Nat.is_le(S.rows(xs),S.rows(ys)),True{},le) : D.Truth(_) Unit{}),
        more => finite(k,xs,zs,j <> seen,next,
          %Equal.sym(Nat,S.rows(zs),S.rows(ys),M.length(ys,j,1n,1n)) : {Nat.is_le(S.rows(xs),_) == True{} : Bool}
          le,more))

def bounded(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Nat.is_le(S.rows(xs),S.rows(ys))),S.bit(chain(1n+S.rows(xs),xs,Nil{},i)))

def both(-P: Type, +a: Bool, +b: Bool, ok: T.Active(S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b))),
         f: {a == True{} : Bool} -> D.Truth(b) -> P) -> P:
  match a b:
    case True{} True{}: f({==},Unit{})
    case True{} False{}: match ok:
    case False{} _: match ok:

def safe(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
         ok: {bounded(xs,ys,i) == S.bit(True{}) : S.Value}) -> F.Defined(result(xs,ys,i)):
  both(F.Defined(result(xs,ys,i)),Nat.is_le(S.rows(xs),S.rows(ys)),chain(1n+S.rows(xs),xs,Nil{},i),
    T.yes(bounded(xs,ys,i),ok),le => path => finite(1n+S.rows(xs),xs,ys,Nil{},i,le,path))

# The second visit to a self-linked row sees the first one's mark.
def seen_twice(+hit: Bool, done: S.Value) -> {Bool.pick(S.Value,hit,done,done) == done : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}
