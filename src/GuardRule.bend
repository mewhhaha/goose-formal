import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./MemoRows.bend as M
import ./MemoInsert.bend as A
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./ImageRule.bend as I

# The second field of the two-bit memo word belongs to cc_image_type.
# The next field belongs to this query. A stale hit is authoritative.
def lookup(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,D.Class>:
  +old = B.half(B.half(B.half(B.half(M.bits(ys,i)))))
  D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))

def changed(ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool) -> List<&2,List<&2,Nat>>:
  A.replace(M.clean(ys,i,B.low(32n,i)),i,4n,X.code(b))

def answer(ys: List<&2,List<&2,Nat>>,result: Maybe<&2,Bool>) -> X.Reply:
  match result:
    case None{}: X.Failed{}
    case Some{b}: X.Flagged{b,ys}

def write(+ys: List<&2,List<&2,Nat>>,+i: Nat,result: Maybe<&2,Bool>) -> X.Reply:
  match result:
    case None{}: X.Failed{}
    case Some{+b}:
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,changed(ys,i,b)},X.Failed{})

def reference(+t: List<&2,Nat>,i: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(S.cell(t,0n),7n),Nat.is_eq(S.cell(t,1n),i)),
    Cmp.is_gt(Z.compare(S.cell(t,11n),0n))),Cmp.is_lt(Z.compare(S.cell(t,13n),0n))),
    Nat.is_eq(B.single(1n,S.cell(t,5n)),0n))

def terminal(+t: List<&2,Nat>,next: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(Nat.is_eq(S.cell(t,0n),5n),Nat.is_eq(S.cell(t,9n),1n)),
    Nat.is_eq(S.cell(t,1n),6n)),Cmp.is_lt(Z.compare(next,0n)))

def invalid(+t: List<&2,Nat>) -> Bool:
  Bool.or(Bool.and(Nat.is_ne(S.cell(t,0n),3n),Nat.is_ne(S.cell(t,0n),2n)),Nat.is_ne(S.cell(t,10n),0n))

# An invalid field exits the walk. The caller must still publish false.
type Action is Data:
  Faulted{}
  Break{}
  Advance{self: Bool,text: Bool}

def choose(+t: List<&2,Nat>,i: Nat,next: Nat,+self: Bool,+text: Bool) -> Action:
  Bool.pick(Action,reference(t,i),Advance{True{},text},
    Bool.pick(Action,terminal(t,next),Advance{self,True{}},
      Bool.pick(Action,invalid(t),Break{},Advance{self,text})))

# Read the next link even on padding. Read the type only on the active
# path and test for the final text field using the advanced cursor.
def visit(+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,i: Nat,+self: Bool,+text: Bool) -> Action:
  +k = D.wide(row,10n)
  Bool.pick(Action,D.active(row),Bool.pick(Action,Nat.is_lt(k,S.rows(ys)),
    choose(S.row_at(ys,k),i,D.wide(row,6n),self,text),Faulted{}),Advance{self,text})

def resume(action: Action,next: Nat,rest: @+j: Nat -> @+a: Bool -> @+b: Bool -> Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match action:
    case Faulted{}: None{}
    case Break{}: Some{False{}}
    case Advance{a,b}: rest(next,a,b)

def walk(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+self: Bool,+text: Bool) -> Maybe<&2,Bool>:
  match n:
    case 0n: None{}
    case 1n+fuel:
      I.pick(D.nonnegative(j),I.pick(Nat.is_lt(j,S.rows(xs)),
        resume(visit(ys,S.row_at(xs,j),i,self,text),D.wide(S.row_at(xs,j),6n),+k => +a => +b => walk(fuel,xs,ys,i,k,a,b)),None{}),
        Some{Bool.and(self,text)})

def scan(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,Bool>:
  +d = S.cell(S.row_at(ys,i),3n)
  +first = D.wide(S.row_at(xs,d),4n)
  I.pick(Nat.is_lt(i,S.rows(ys)),I.pick(Nat.is_lt(d,S.rows(xs)),
    walk(1n+S.rows(xs),xs,ys,i,first,False{},False{}),None{}),None{})

def after(+xs: List<&2,List<&2,Nat>>,+i: Nat,r: D.Reply) -> X.Reply:
  match r:
    case D.Failed{}: X.Failed{}
    case D.Sized{c,+ys}:
      write(ys,i,I.pick(Nat.is_eq(D.size(c),1n),scan(xs,ys,i),Some{False{}}))

def miss(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,p: S.Policy,row: List<&2,Nat>) -> X.Reply:
  Bool.pick(X.Reply,Nat.is_eq(S.cell(row,0n),8n),
    after(xs,i,X.classify(xs,ys,i,p)),write(ys,i,Some{False{}}))

def run(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> X.Reply:
  Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
      X.select(ys,lookup(ys,i),miss(xs,ys,i,p,S.row_at(ys,i))),X.Failed{}))

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  X.value(xs,run(p,xs,ys,i))
