import Base
import ./LayoutSchedule.bend as Sch
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U
import ./SizeGuarded.bend as G
import ./ScheduleOrder.bend as O
import ./SizeFresh.bend as V
import ./FreshStore.bend as K
import ./ClassWrite.bend as W
import ./Finite.bend as Fin

# A key mismatch or a zero code is a miss. Only a matching tag
# with a live two-bit entry is required to match the fresh result.
def equal(x: D.Class, y: D.Class) -> Bool:
  match x y:
    case D.Class0{} D.Class0{}: True{}
    case D.Class1{} D.Class1{}: True{}
    case D.Class2{} D.Class2{}: True{}
    case _ _: False{}

def reflexive(+c: D.Class) -> {equal(c,c) == True{} : Bool}:
  match c:
    case D.Class0{}: {==}
    case D.Class1{}: {==}
    case D.Class2{}: {==}

def reflect(+x: D.Class, +y: D.Class, ok: {equal(x,y) == True{} : Bool}) ->
  {x == y : D.Class}:
  match x y:
    case D.Class0{} D.Class0{}: {==}
    case D.Class0{} D.Class1{}: U.impossible({D.Class0{} == D.Class1{} : D.Class},ok)
    case D.Class0{} D.Class2{}: U.impossible({D.Class0{} == D.Class2{} : D.Class},ok)
    case D.Class1{} D.Class0{}: U.impossible({D.Class1{} == D.Class0{} : D.Class},ok)
    case D.Class1{} D.Class1{}: {==}
    case D.Class1{} D.Class2{}: U.impossible({D.Class1{} == D.Class2{} : D.Class},ok)
    case D.Class2{} D.Class0{}: U.impossible({D.Class2{} == D.Class0{} : D.Class},ok)
    case D.Class2{} D.Class1{}: U.impossible({D.Class2{} == D.Class1{} : D.Class},ok)
    case D.Class2{} D.Class2{}: {==}

def agrees(hit: Maybe<&2,D.Class>, fresh: D.Class) -> Bool:
  match hit:
    case None{}: True{}
    case Some{c}: equal(c,fresh)

def item(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  agrees(D.lookup(ys,i),V.fresh(xs,ys,i))

def prefix(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> Bool:
  match n:
    case 0n: True{}
    case 1n+ +k: Bool.and(item(xs,ys,k),prefix(k,xs,ys))

def sound(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> Bool:
  prefix(S.rows(ys),xs,ys)

def Valid(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> Data:
  {sound(xs,ys) == True{} : Bool}

def index(+i: Nat, +j: Nat, ok: {Nat.is_eq(i,j) == True{} : Bool}) -> {i == j : Nat}:
  Fin.reflect(i,j,%Equal.sym(Bool,Nat.is_eq(i,j),True{},ok) : Fin.Passed(Some{_}) Unit{})

def zero(+i: Nat, bad: {Nat.is_lt(i,0n) == True{} : Bool}) -> Empty:
  match i:
    case 0n: U.impossible(Empty,bad)
    case 1n+_: U.impossible(Empty,bad)

def lt(+i: Nat, +k: Nat, ok: {Nat.is_lt(i,1n+k) == True{} : Bool},
       apart: {Nat.is_eq(i,k) == False{} : Bool}) -> {Nat.is_lt(i,k) == True{} : Bool}:
  match i k:
    case 0n 0n: U.impossible({False{} == True{} : Bool},Equal.sym(Bool,True{},False{},apart))
    case 0n 1n+_: {==}
    case 1n+ +j 0n: Sch.absurd({False{} == True{} : Bool},zero(j,ok))
    case 1n+ +j 1n+ +n: lt(j,n,ok,apart)

def pick(+i: Nat, +k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +same: Bool, test: {Nat.is_eq(i,k) == same : Bool},
         inside: {Nat.is_lt(i,1n+k) == True{} : Bool}, valid: {prefix(1n+k,xs,ys) == True{} : Bool},
         tail: {Nat.is_lt(i,k) == True{} : Bool} -> {prefix(k,xs,ys) == True{} : Bool} ->
           {item(xs,ys,i) == True{} : Bool}) ->
  {item(xs,ys,i) == True{} : Bool}:
  match same:
    case True{}:
      %Equal.sym(Nat,i,k,index(i,k,test)) : {item(xs,ys,_) == True{} : Bool}
        U.left(item(xs,ys,k),prefix(k,xs,ys),valid)
    case False{}: tail(lt(i,k,inside,test),U.right(item(xs,ys,k),prefix(k,xs,ys),valid))

def get(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, inside: {Nat.is_lt(i,n) == True{} : Bool},
        valid: {prefix(n,xs,ys) == True{} : Bool}) ->
  {item(xs,ys,i) == True{} : Bool}:
  match n:
    case 0n: Sch.absurd({item(xs,ys,i) == True{} : Bool},zero(i,inside))
    case 1n+ +k:
      pick(i,k,xs,ys,Nat.is_eq(i,k),{==},inside,valid,bound => ok => get(k,xs,ys,i,bound,ok))

def changed_at(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +c: D.Class, +same: Bool,
               test: {Nat.is_eq(i,j) == same : Bool},
               inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
               correct: {c == V.fresh(xs,ys,i) : D.Class}, prior: {item(xs,ys,j) == True{} : Bool}) ->
  {agrees(D.lookup(D.changed(ys,i,c),j),V.fresh(xs,ys,j)) == True{} : Bool}:
  match same:
    case True{}:
      +out = D.changed(ys,i,c)
      %index(i,j,test) : {agrees(D.lookup(out,_),V.fresh(xs,ys,_)) == True{} : Bool}
      %Equal.sym(Maybe<&2,D.Class>,D.lookup(out,i),Some{c},W.read(ys,i,c,inside)) :
        {agrees(_,V.fresh(xs,ys,i)) == True{} : Bool}
      %correct : {equal(c,_) == True{} : Bool} reflexive(c)
    case False{}:
      %Equal.sym(Maybe<&2,D.Class>,D.lookup(D.changed(ys,i,c),j),D.lookup(ys,j),W.unchanged(ys,i,j,c,test)) :
        {agrees(_,V.fresh(xs,ys,j)) == True{} : Bool} prior

def publish(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +c: D.Class,
            +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            +correct: {c == V.fresh(xs,ys,i) : D.Class}, +valid: {prefix(n,xs,ys) == True{} : Bool}) ->
  {prefix(n,xs,D.changed(ys,i,c)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +out = D.changed(ys,i,c)
      prior = U.left(item(xs,ys,k),prefix(k,xs,ys),valid)
      tail = U.right(item(xs,ys,k),prefix(k,xs,ys),valid)
      same = K.fresh(A.Write{i,c},xs,ys,out,c,k,{==})
      here : {item(xs,out,k) == True{} : Bool} =
        %Equal.sym(D.Class,V.fresh(xs,out,k),V.fresh(xs,ys,k),same) :
          {agrees(D.lookup(out,k),_) == True{} : Bool}
          changed_at(xs,ys,i,k,c,Nat.is_eq(i,k),{==},inside,correct,prior)
      O.both(item(xs,out,k),prefix(k,xs,out),here,publish(k,xs,ys,i,c,inside,correct,tail))

def update(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +c: D.Class,
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           correct: {c == V.fresh(xs,ys,i) : D.Class}, valid: Valid(xs,ys)) ->
  Valid(xs,D.changed(ys,i,c)):
  +out = D.changed(ys,i,c)
  n = A.read(A.Write{i,c},xs,ys,out,c,F.Count{},{==},{==})
  %Equal.sym(Nat,S.rows(out),S.rows(ys),n) : {prefix(_,xs,out) == True{} : Bool}
    publish(S.rows(ys),xs,ys,i,c,inside,correct,valid)

# Totality is proved independently by SizeSafety. This predicate
# records both obligations for every successful return.
def Correct(+xs: List<&2,List<&2,Nat>>, +want: D.Class, r: D.Reply) -> Type:
  match r:
    case D.Failed{}: Unit
    case D.Sized{c,zs}: {c == want : D.Class} & Valid(xs,zs)

def Fits(q: Bool,s: S.Schedule,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> Data:
  {Bool.pick(Bool,q,O.fits(s,G.root(xs,ys)),True{}) == True{} : Bool}

def Goal(+q: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+a: D.Class ->
  @valid: Valid(xs,ys) -> @budget: G.Covers(s,xs,ys) ->
  @fit: Fits(q,s,xs,ys) -> @ok: U.safe(s,xs,ys,at) ->
  Correct(xs,V.eval(s,xs,ys,at,a),U.answer(s,xs,ys,at,a))
