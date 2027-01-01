import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./ListLinks.bend as Link
import ./Model.bend as M
import ./Requires.bend as Req
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def checker(vs: Rows(), work: Rows(), ids: Rows(), tag: Nat, n: Nat) -> S.Atom:
  S.Field{8n,S.Table{vs},S.Field{55n,S.Table{work},S.Field{60n,S.Table{ids},
    S.Field{87n,S.Word{tag},S.Field{90n,S.Word{n},S.EmptyRecord{}}}}}}

def list(first: Nat, last: Nat, count: Nat) -> S.Atom:
  S.Field{0n,S.Word{first},S.Field{1n,S.Word{last},S.Field{2n,S.Word{count},S.EmptyRecord{}}}}

def cell(xs: Rows(), i: Nat, key: Nat) -> Nat:
  S.cell(S.row_at(xs,i),key)

def next(i: Nat) -> Nat:
  S.sum(64n,i,1n)

def empty(last: Nat) -> Bool:
  Cmp.is_lt(Z.compare(last,0n))

def item(symbol: Nat) -> List<&2,S.Cell>:
  [S.Scalar{symbol},S.Ones{64n}]

def append(+work: Rows(), last: Nat, symbol: Nat, fresh: Bool) -> Rows():
  S.extend_cells(Bool.pick(Rows(),fresh,work,Link.replace(work,last,1n,S.rows(work))),item(symbol))

def skip(+vs: Rows(), +id: Nat, tag: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(cell(vs,id,5n),0n)),Nat.is_eq(cell(vs,id,12n),tag))

type CaptureResult is Data:
  CapturedRows{vs: Rows(), work: Rows(), ids: Rows(), write: Nat, first: Nat, last: Nat, count: Nat}

# Compact the active prefix in place. A repeated row is marked with the
# current clock, so only its first retained occurrence appends a symbol.
def scan(left: Nat, +vs: Rows(), +work: Rows(), +ids: Rows(), +tag: Nat, +n: Nat,
         +read: Nat, +write: Nat, +first: Nat, +last: Nat, +count: Nat) -> CaptureResult:
  match left:
    case 0n:
      CapturedRows{vs,work,ids,write,first,last,count}
    case 1n+ +rest:
      +id = cell(ids,read,0n)
      +fresh = empty(last)
      +changed = S.replaced(vs,id,12n,tag)
      Bool.pick(CaptureResult,Cmp.is_lt(Z.compare(read,n)),
        Bool.pick(CaptureResult,skip(vs,id,tag),
          scan(rest,vs,work,ids,tag,n,1n+read,write,first,last,count),
          scan(rest,changed,append(work,last,cell(changed,id,0n),fresh),S.replaced(ids,write,0n,id),
            tag,n,1n+read,1n+write,Bool.pick(Nat,fresh,S.rows(work),first),S.rows(work),next(count))),
        CapturedRows{vs,work,ids,write,first,last,count})

def result(+tag: Nat, done: CaptureResult) -> S.Atom:
  match done:
    case CapturedRows{vs,work,ids,write,first,last,count}:
      S.Pair{checker(vs,work,ids,tag,write),list(first,last,count)}

law captured:
  for +vs: Rows()
  for +work: Rows()
  for +ids: Rows()
  for +clock: Nat
  for +n: Nat
  for +first: Nat
  for +last: Nat
  for +count: Nat
  for ok: {G.eval(Req.entry(),C.inputs(vs,work,ids,clock,n,first,last,count),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(vs,work,ids,clock,n,first,last,count) ==
    S.Good{result(next(clock),scan(1n+S.rows(ids),vs,work,ids,next(clock),n,0n,0n,first,last,count))} : S.Value}
