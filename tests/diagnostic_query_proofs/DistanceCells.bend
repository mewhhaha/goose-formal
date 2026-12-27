import Base
import ./Semantics.bend as S
import ./ListLinks.bend as L

# A scratch row is a table with one word at every index. Its bound is
# inclusive, so a zero-filled row starts with bound zero.
def valid(n: Nat, xs: List<&2,List<&2,Nat>>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t:
      +n = n
      Bool.and(Nat.is_lt(S.cell(h,0n),1n+n),valid(n,t))

def get(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def put(xs: List<&2,List<&2,Nat>>, i: Nat, x: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,0n,x)

def Affirm(ok: Bool) -> Type:
  match ok:
    case False{}: Empty
    case True{}: Unit

def fail(-p: Type, bad: {False{} == True{} : Bool}) -> p:
  Empty.absurd(p,%Equal.sym(Bool,False{},True{},bad) : Affirm(_) Unit{})

def left(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def right(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: fail({b == True{} : Bool},ok)

def pair(+a: Bool, +b: Bool, fst: {a == True{} : Bool}, snd: {b == True{} : Bool}) ->
  {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},fst) : {Bool.and(_,b) == True{} : Bool}
  snd

def small(+x: Nat, +n: Nat, ok: {Nat.is_lt(x,n) == True{} : Bool}) ->
  {Nat.is_lt(x,1n+n) == True{} : Bool}:
  match x n:
    case 0n _: {==}
    case 1n+y 0n: fail({Nat.is_lt(1n+y,1n) == True{} : Bool},ok)
    case 1n+y 1n+k: small(y,k,ok)

def weaker(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ok: {valid(n,xs) == True{} : Bool}) ->
  {valid(1n+n,xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      +x = S.cell(h,0n)
      +a = Nat.is_lt(x,1n+n)
      +b = valid(n,t)
      pair(Nat.is_lt(x,2n+n),valid(1n+n,t),small(x,1n+n,left(a,b,ok)),weaker(n,t,right(a,b,ok)))

def weight(+n: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,
           ok: {valid(n,xs) == True{} : Bool},
           fit: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {Nat.is_lt(get(xs,i),1n+n) == True{} : Bool}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+k: {==}
    case +h <> +t 0n:
      left(Nat.is_lt(S.cell(h,0n),1n+n),valid(n,t),ok)
    case +h <> +t 1n+k:
      weight(n,t,k,right(Nat.is_lt(S.cell(h,0n),1n+n),valid(n,t),ok),fit)

def read(+xs: List<&2,List<&2,Nat>>,+i: Nat,fit: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(0n))) == S.word(get(xs,i)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},fit) :
    {S.within(_,S.word(get(xs,i))) == S.word(get(xs,i)) : S.Value}
  {==}

def replace(+xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,fit: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),S.word(x)))) ==
   S.table(put(xs,i,x)) : S.Value}:
  L.allowed(xs,i,0n,x,fit)

def width(+xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat) ->
  {S.rows(put(xs,i,x)) == S.rows(xs) : Nat}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> +t 1n++k:
      %width(t,k,x) : {S.rows(put(h <> t,1n+k,x)) == 1n+_ : Nat}
      {==}

def cell(+h: List<&2,Nat>,+x: Nat) ->
  {S.cell(S.set_cell(h,0n,x),0n) == x : Nat}:
  match h:
    case Nil{}: {==}
    case v <> rest: {==}

def changed(+n: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,
            +ok: {valid(n,xs) == True{} : Bool},+fit: {Nat.is_lt(x,1n+n) == True{} : Bool}) ->
  {valid(n,put(xs,i,x)) == True{} : Bool}:
  match xs i:
    case Nil{} _: {==}
    case +h <> +t 0n:
      %Equal.sym(Nat,S.cell(S.set_cell(h,0n,x),0n),x,cell(h,x)) :
        {Bool.and(Nat.is_lt(_,1n+n),valid(n,t)) == True{} : Bool}
      pair(Nat.is_lt(x,1n+n),valid(n,t),fit,right(Nat.is_lt(S.cell(h,0n),1n+n),valid(n,t),ok))
    case +h <> +t 1n++k:
      +a = Nat.is_lt(S.cell(h,0n),1n+n)
      +b = valid(n,t)
      pair(a,valid(n,put(t,k,x)),left(a,b,ok),changed(n,t,k,x,right(a,b,ok),fit))

def zero() -> List<&2,List<&2,Nat>>:
  S.repeated_rows(65n,[0n])

def ready(+n: Nat) -> {valid(n,zero()) == True{} : Bool}: {==}
def count() -> {S.rows(zero()) == 65n : Nat}: {==}
def initial() ->
  {S.apply(~S.resize,S.table(Nil{}),S.apply(~S.pair,S.word(65n),
     S.apply(~S.row_cell,S.word(0n),S.Good{S.PendingRow{Nil{}}}))) == S.table(zero()) : S.Value}:
  {==}
