import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Token.bend as T
import ./Unwrap.bend as U
import ./Capture.bend as C
import ./Requires.bend as R
import ./TableWalks.bend as A
import ./TableWalksSource.bend as P

def Total(v: S.Value) -> Type:
  &answer:S.Atom -> {v == S.Good{answer} : S.Value}

def Holds(v: S.Value) -> Type:
  {v == S.bit(True{}) : S.Value}

def gate() -> S.Gate:
  S.TagIs{1n,False{},18n}

def fault(+v: S.Value, ok: {S.Fault{} == S.bit(True{}) : S.Value}) -> Total(v):
  Empty.absurd(Total(v),T.yes(S.Fault{},ok))

# The endpoint in the entry condition is the row where a walk stops.
def follow(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> {S.follow(n,xs,2n,True{},gate(),i) == A.walk(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %follow(k,xs,A.link(xs,i)) :
        {S.follow(1n+k,xs,2n,True{},gate(),i) == Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),
          Bool.pick(S.Value,Nat.is_eq(D.value(xs,i,1n),18n),_,S.word(i)))) : S.Value}
      {==}

def ends(+xs: List<&2,List<&2,Nat>>, v: S.Value) -> S.Value:
  S.path_end(v,S.table(xs),2n,True{},gate())

def negative(+v: S.Value) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},v,S.word(0n))

# The condition only asks that both walks stop.
def stops(v: S.Value) -> S.Value:
  S.choose(negative(v),S.bit(True{}),S.bit(True{}))

def allowed(+v: S.Value, +ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(negative(v),S.bit(True{}),stops(ends(ys,v)))

def ended(v: S.Value, p: U.Shape(v), ok: Holds(stops(v))) -> Total(v):
  match v:
    case S.Fault{}: fault(S.Fault{},ok)
    case S.Good{S.Word{u}}: (S.Word{u},{==})
    case S.Good{S.Bit{_}}: match p:
    case S.Good{S.Limit{_,_}}: match p:
    case S.Good{S.Power{_}}: match p:
    case S.Good{S.Flags{_}}: match p:
    case S.Good{S.Int{_,_}}: match p:
    case S.Good{S.Float{_,_}}: match p:
    case S.Good{S.View{_,_,_}}: match p:
    case S.Good{S.Pair{_,_}}: match p:
    case S.Good{S.Buffer{_,_}}: match p:
    case S.Good{S.Table{_}}: match p:
    case S.Good{S.Row{_}}: match p:
    case S.Good{S.PendingRow{_}}: match p:
    case S.Good{S.EmptyRecord{}}: match p:
    case S.Good{S.Field{_,_,_}}: match p:

def crossing(+c: Cmp, +v: S.Value, p: U.Shape(v), ok: Holds(S.choose(S.bit(Cmp.is_lt(c)),S.bit(True{}),stops(v)))) ->
  Total(Bool.pick(S.Value,Cmp.is_lt(c),S.boundary(True{},0n),v)):
  match c:
    case LT{}: (S.Limit{True{},0n},{==})
    case EQ{}: ended(v,p,ok)
    case GT{}: ended(v,p,ok)

def reached(+u: Nat, +ys: List<&2,List<&2,Nat>>, ok: Holds(allowed(S.word(u),ys))) -> Total(A.next(ys,u)):
  +n = S.visits(S.table(ys))
  crossing(Z.compare(u,0n),A.endpoint(ys,u),P.shaped(n,ys,u),
    %follow(n,ys,u) : Holds(S.choose(S.bit(Cmp.is_lt(Z.compare(u,0n))),S.bit(True{}),stops(_)))
    ok)

def both(v: S.Value, +ys: List<&2,List<&2,Nat>>, p: U.Shape(v), ok: Holds(allowed(v,ys))) -> Total(A.then(v,+u => A.next(ys,u))):
  match v:
    case S.Fault{}: fault(S.Fault{},ok)
    case S.Good{S.Word{+u}}: reached(u,ys,ok)
    case S.Good{S.Bit{_}}: match p:
    case S.Good{S.Limit{_,_}}: match p:
    case S.Good{S.Power{_}}: match p:
    case S.Good{S.Flags{_}}: match p:
    case S.Good{S.Int{_,_}}: match p:
    case S.Good{S.Float{_,_}}: match p:
    case S.Good{S.View{_,_,_}}: match p:
    case S.Good{S.Pair{_,_}}: match p:
    case S.Good{S.Buffer{_,_}}: match p:
    case S.Good{S.Table{_}}: match p:
    case S.Good{S.Row{_}}: match p:
    case S.Good{S.PendingRow{_}}: match p:
    case S.Good{S.EmptyRecord{}}: match p:
    case S.Good{S.Field{_,_,_}}: match p:

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, ok: Holds(G.eval(R.entry(),C.inputs(xs,ys,i),S.Exact{}))) -> Total(A.result(xs,ys,i)):
  +n = S.visits(S.table(xs))
  both(A.endpoint(xs,i),ys,P.shaped(n,xs,i),
    %follow(n,xs,i) : Holds(allowed(_,ys))
    ok)
