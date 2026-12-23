import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LinkedGuard.bend as K
import ./IntervalSpec.bend as I
import ./IntervalTotal.bend as T
import ./EffectSpec.bend as E

# The walks answer when no step fails.
def Settled(+r: E.Answer()) -> Type:
  (&b:Bool -> {r == Some{b} : E.Answer()})

# A valid row holds an occupied run of the target table.
def run_at(sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, i: Nat, ok: {S.runs(sets,0n,1n,S.rows(xs)) == True{} : Bool}, inside: {Nat.is_lt(i,S.rows(sets)) == True{} : Bool}) ->
  {T.span(xs,S.cell(S.row_at(sets,i),0n),S.cell(S.row_at(sets,i),1n)) == True{} : Bool}:
  match sets i:
    case Nil{} 0n: T.impossible({T.span(xs,0n,0n) == True{} : Bool},inside)
    case Nil{} 1n+j: T.impossible({T.span(xs,0n,0n) == True{} : Bool},inside)
    case +row <> +more 0n: T.left(T.span(xs,S.cell(row,0n),S.cell(row,1n)),S.runs(more,0n,1n,S.rows(xs)),ok)
    case +row <> +more 1n+ +j: run_at(more,xs,j,T.right(T.span(xs,S.cell(row,0n),S.cell(row,1n)),S.runs(more,0n,1n,S.rows(xs)),ok),inside)

def picked(b: Bool, +r: E.Answer(), +q: E.Answer(), x: Settled(r), y: Settled(q)) -> Settled(Bool.pick(E.Answer(),b,r,q)):
  match b:
    case True{}: x
    case False{}: y

def needed(+ok: Bool, +r: E.Answer(), yes: {ok == True{} : Bool}, go: Settled(r)) -> Settled(E.need(ok,r)):
  %Equal.sym(Bool,ok,True{},yes) : Settled(E.need(_,r))
  go

def ended(v: Bool, +b: E.Answer(), y: Settled(b)) -> Settled(E.either(Some{v},b)):
  match v:
    case True{}: (True{},{==})
    case False{}: y

def joined(+a: E.Answer(), +b: E.Answer(), x: Settled(a), y: Settled(b)) -> Settled(E.either(a,b)):
  (v,eq) = x
  %Equal.sym(E.Answer(),a,Some{v},eq) : Settled(E.either(_,b))
  ended(v,b,y)

def works(v: S.Value) -> Bool:
  match v:
    case S.Fault{}: False{}
    case S.Good{x}: True{}

def broken(+q: E.Answer(), x: T.Answers(I.Broken{})) -> Settled(None{}):
  (v,eq) = x
  T.impossible(Settled(None{}),%eq : {False{} == works(_) : Bool} {==})

def found(+r: I.Reply, +q: E.Answer(), x: T.Answers(r), y: Settled(q)) -> Settled(E.found(r,q)):
  match r:
    case I.Broken{}: broken(q,x)
    case I.Missing{}: y
    case I.At{i}: picked(Cmp.is_ge(Z.compare(i,0n)),Some{True{}},q,(True{},{==}),y)

# A walk ends at a negative cursor. Any other cursor is a row.
def stepped(+c: Cmp, +rest: Bool, +r: E.Answer(), ok: {Bool.or(Cmp.is_lt(c),rest) == True{} : Bool}, go: @yes: {rest == True{} : Bool} -> Settled(r)) ->
  Settled(Bool.pick(E.Answer(),Cmp.is_ge(c),r,Some{False{}})):
  match c:
    case LT{}: (False{},{==})
    case EQ{}: go(ok)
    case GT{}: go(ok)

def both_hold(a: Bool, +b: Bool, x: {a == True{} : Bool}, y: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  match a:
    case True{}: y
    case False{}: x

def cells(k: Nat, +n: Nat, +same: {1n+n == 65n : Nat}, +p: S.Policy, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +root: Nat, +i: Nat,
          +runs: {S.runs(sets,0n,1n,S.rows(xs)) == True{} : Bool}, +ok: {S.linked(k,cs,18n,True{},4n,True{},S.rows(sets),i) == True{} : Bool}) ->
  Settled(E.cells(k,1n+n,p,sets,xs,cs,root,i)):
  match k:
    case 0n: T.impossible(Settled(None{}),ok)
    case 1n+ +j:
      +row = S.row_at(cs,i)
      +set = D.wide(S.cell(row,4n))
      +there = D.wide(S.cell(row,18n))
      +inside = Nat.is_lt(i,S.rows(cs))
      +in_set = Nat.is_lt(set,S.rows(sets))
      +onward = S.linked(j,cs,18n,True{},4n,True{},S.rows(sets),there)
      +search = I.find(1n+n,p,sets,xs,set,root)
      +next = E.cells(j,1n+n,p,sets,xs,cs,root,there)
      stepped(Z.compare(i,0n),Bool.and(inside,Bool.and(in_set,onward)),E.need(inside,E.found(search,next)),ok,+yes =>
        +both = T.right(inside,Bool.and(in_set,onward),yes)
        +row_ok = T.left(in_set,onward,both)
        needed(inside,E.found(search,next),T.left(inside,Bool.and(in_set,onward),yes),found(search,next,
          T.answered(n,same,p,sets,xs,set,root,both_hold(in_set,T.span(xs,S.cell(S.row_at(sets,set),0n),S.cell(S.row_at(sets,set),1n)),row_ok,run_at(sets,xs,set,runs,row_ok))),
          cells(j,n,same,p,sets,xs,cs,root,there,runs,T.right(in_set,onward,both)))))

def again(+r: E.Answer(), +b: Bool, eq: {r == Some{b} : E.Answer()}) -> Settled(r):
  (b,eq)

def known(+same: Bool, +some: Bool, +holds: Bool, +a: E.Answer(), +r: E.Answer(), yes: {holds == True{} : Bool}, x: Settled(a), +b: Bool, +eq: {r == Some{b} : E.Answer()}) ->
  Settled(Bool.pick(E.Answer(),some,E.need(holds,Bool.pick(E.Answer(),same,E.either(a,r),r)),r)):
  picked(some,E.need(holds,Bool.pick(E.Answer(),same,E.either(a,r),r)),r,
    needed(holds,Bool.pick(E.Answer(),same,E.either(a,r),r),yes,picked(same,E.either(a,r),r,joined(a,r,x,again(r,b,eq)),again(r,b,eq))),again(r,b,eq))

# The next alternative is walked after either answer.
def shared(+same: Bool, +some: Bool, +holds: Bool, +a: E.Answer(), +r: E.Answer(), yes: {holds == True{} : Bool}, x: Settled(a), y: Settled(r)) ->
  Settled(Bool.pick(E.Answer(),some,E.need(holds,Bool.pick(E.Answer(),same,E.either(a,r),r)),r)):
  (b,eq) = y
  known(same,some,holds,a,r,yes,x,b,eq)

def alternatives(k: Nat, +m: Nat, +n: Nat, +same: {1n+n == 65n : Nat}, +p: S.Policy, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
                 +frames: List<&2,List<&2,Nat>>, +frame: Nat, +i: Nat, +runs: {S.runs(sets,0n,1n,S.rows(xs)) == True{} : Bool},
                 +seen: {Nat.is_lt(frame,S.rows(frames)) == True{} : Bool}, +linked: {S.linked(m,cs,18n,True{},4n,True{},S.rows(sets),S.cell(S.row_at(frames,frame),16n)) == True{} : Bool},
                 +ok: {S.linked(k,xs,4n,True{},0n,True{},S.rows(roots),D.wide(i)) == True{} : Bool}) ->
  Settled(E.alternatives(k,m,1n+n,p,roots,sets,xs,cs,frames,frame,i)):
  match k:
    case 0n: T.impossible(Settled(None{}),ok)
    case 1n+ +j:
      +row = S.row_at(xs,D.wide(i))
      +root = S.cell(row,0n)
      +to = S.cell(row,4n)
      +inside = Nat.is_lt(D.wide(i),S.rows(xs))
      +in_roots = Nat.is_lt(D.wide(root),S.rows(roots))
      +onward = S.linked(j,xs,4n,True{},0n,True{},S.rows(roots),D.wide(to))
      +next = E.alternatives(j,m,1n+n,p,roots,sets,xs,cs,frames,frame,to)
      +matches = Nat.is_eq(E.wide(roots,D.wide(root),1n),frame)
      +walk = E.cells(m,1n+n,p,sets,xs,cs,D.wide(root),S.cell(S.row_at(frames,frame),16n))
      +asked = E.need(Nat.is_lt(frame,S.rows(frames)),walk)
      +body = Bool.pick(E.Answer(),Nat.is_ne(root,0n),E.need(in_roots,Bool.pick(E.Answer(),matches,E.either(asked,next),next)),next)
      stepped(Z.compare32(i,0n),Bool.and(inside,Bool.and(in_roots,onward)),E.need(inside,body),
        (%Equal.sym(Cmp,Z.compare32(i,0n),Z.compare(D.wide(i),0n),K.zero(i)) : {Bool.or(Cmp.is_lt(_),Bool.and(inside,Bool.and(in_roots,onward))) == True{} : Bool} ok),+yes =>
        +both = T.right(inside,Bool.and(in_roots,onward),yes)
        needed(inside,body,T.left(inside,Bool.and(in_roots,onward),yes),shared(matches,Nat.is_ne(root,0n),in_roots,asked,next,T.left(in_roots,onward,both),
          needed(Nat.is_lt(frame,S.rows(frames)),walk,seen,cells(m,n,same,p,sets,xs,cs,D.wide(root),S.cell(S.row_at(frames,frame),16n),runs,linked)),
          alternatives(j,m,n,same,p,roots,sets,xs,cs,frames,frame,to,runs,seen,linked,T.right(in_roots,onward,both)))))

# What the entry condition says. The place and the frame are rows, both
# chains stay in their tables and end, and every set names a run.
def entry(+roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat) -> Bool:
  Bool.and(Bool.and(Nat.is_lt(place,S.rows(sets)),Nat.is_lt(frame,S.rows(frames))),
    Bool.and(S.linked(1n+S.rows(xs),xs,4n,True{},0n,True{},S.rows(roots),D.wide(S.cell(S.row_at(sets,place),0n))),
      Bool.and(S.linked(1n+S.rows(cs),cs,18n,True{},4n,True{},S.rows(sets),S.cell(S.row_at(frames,frame),16n)),S.runs(sets,0n,1n,S.rows(xs)))))

def answered(+n: Nat, +same: {1n+n == 65n : Nat}, +p: S.Policy, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
             +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat, +ok: {entry(roots,sets,xs,cs,frames,place,frame) == True{} : Bool}) ->
  Settled(E.walk(1n+S.rows(xs),1n+S.rows(cs),1n+n,p,roots,sets,xs,cs,frames,place,frame)):
  +k : Nat = 1n+S.rows(xs)
  +m : Nat = 1n+S.rows(cs)
  +i = S.cell(S.row_at(sets,place),0n)
  +a = Nat.is_lt(place,S.rows(sets))
  +b = Nat.is_lt(frame,S.rows(frames))
  +c = S.linked(k,xs,4n,True{},0n,True{},S.rows(roots),D.wide(i))
  +d = S.linked(m,cs,18n,True{},4n,True{},S.rows(sets),S.cell(S.row_at(frames,frame),16n))
  +e = S.runs(sets,0n,1n,S.rows(xs))
  +ab = T.left(Bool.and(a,b),Bool.and(c,Bool.and(d,e)),ok)
  +cde = T.right(Bool.and(a,b),Bool.and(c,Bool.and(d,e)),ok)
  +de = T.right(c,Bool.and(d,e),cde)
  needed(a,E.alternatives(k,m,1n+n,p,roots,sets,xs,cs,frames,frame,i),T.left(a,b,ab),
    alternatives(k,m,n,same,p,roots,sets,xs,cs,frames,frame,i,T.right(d,e,de),T.right(a,b,ab),T.left(d,e,de),T.left(c,Bool.and(d,e),cde)))

def rounds(+n: Nat, +same: {1n+n == 65n : Nat}, +p: S.Policy, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
           +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat, +ok: {entry(roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) == True{} : Bool}) ->
  Settled(E.result(p,roots,sets,xs,cs,frames,place,frame)):
  %Equal.trans(Nat,1n+n,65n,S.paced(S.rows(xs),65n),same,Equal.sym(Nat,S.paced(S.rows(xs),65n),65n,T.paced(S.rows(xs),65n))) :
    Settled(E.walk(1n+S.rows(xs),1n+S.rows(cs),_,p,roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)))
  answered(n,same,p,roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame),ok)

def total(+p: S.Policy, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
          +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat, +ok: {entry(roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) == True{} : Bool}) ->
  Settled(E.result(p,roots,sets,xs,cs,frames,place,frame)):
  rounds(64n,{==},p,roots,sets,xs,cs,frames,place,frame,ok)
