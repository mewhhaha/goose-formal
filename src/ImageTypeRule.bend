import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./SizeClass.bend as D
import ./ImageRule.bend as I
import ./MemoRows.bend as M
import ./MemoInsert.bend as A
import ./Signed.bend as Z

# The two-bit image query shares each memo word with the size class.
# Invalid keys return false. A matching nonzero pair is authoritative
# even on a stale cache. Only code 2 means true.
type Reply is Data:
  Failed{}
  Flagged{answer: Bool, rows: List<&2,List<&2,Nat>>}

def value(xs: List<&2,List<&2,Nat>>,r: Reply) -> S.Value:
  match r:
    case Failed{}: S.Fault{}
    case Flagged{b,ys}: S.Good{S.Pair{S.Bit{b},D.record(xs,ys)}}

def outside(+i: Nat,ys: List<&2,List<&2,Nat>>) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))

def lookup(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,D.Class>:
  +old = B.half(B.half(M.bits(ys,i)))
  D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))

def code(b: Bool) -> Nat:
  Bool.pick(Nat,b,2n,1n)

def changed(ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool) -> List<&2,List<&2,Nat>>:
  A.replace(M.clean(ys,i,B.low(32n,i)),i,2n,code(b))

def write(+ys: List<&2,List<&2,Nat>>,+i: Nat,result: Maybe<&2,Bool>) -> Reply:
  match result:
    case None{}: Failed{}
    case Some{+b}:
      Bool.pick(Reply,Nat.is_lt(i,S.rows(ys)),Flagged{b,changed(ys,i,b)},Failed{})

# A size miss can change many type rows. Every remaining operation
# must use the table returned by that query, including the final write.
def after(+xs: List<&2,List<&2,Nat>>,+i: Nat,enumeration: Bool,r: D.Reply) -> Reply:
  match r:
    case D.Failed{}: Failed{}
    case D.Sized{c,+ys}:
      write(ys,i,I.pick(Nat.is_eq(D.size(c),1n),I.pick(enumeration,Some{True{}},I.result(xs,ys,i)),Some{False{}}))

def classify(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,p: S.Policy) -> D.Reply:
  D.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),p,xs,ys,D.At{i},D.Class0{})

def miss(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +p: S.Policy,+row: List<&2,Nat>) -> Reply:
  +kind = S.cell(row,0n)
  +en = Nat.is_eq(kind,9n)
  Bool.pick(Reply,Nat.is_eq(kind,5n),write(ys,i,Some{I.open(S.cell(row,9n),S.cell(row,2n))}),
    Bool.pick(Reply,Bool.or(Nat.is_eq(kind,8n),en),
      after(xs,i,en,classify(xs,ys,i,p)),write(ys,i,Some{False{}})))

def select(+ys: List<&2,List<&2,Nat>>,hit: Maybe<&2,D.Class>,fallback: Reply) -> Reply:
  match hit:
    case Some{c}: Flagged{Nat.is_eq(D.size(c),1n),ys}
    case None{}: fallback

def run(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Reply:
  Bool.pick(Reply,outside(i,ys),Flagged{False{},ys},
    Bool.pick(Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
      select(ys,lookup(ys,i),miss(xs,ys,i,p,S.row_at(ys,i))),Failed{}))

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  value(xs,run(p,xs,ys,i))
