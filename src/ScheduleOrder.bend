import Base
import ./Semantics.bend as S
import ./SizeTotal.bend as U

# A recursive call keeps the remaining path budget but its contract
# starts from the whole table again. Compare these schedules without
# flattening their two independent bounds.
def fits(s: S.Schedule,t: S.Schedule) -> Bool:
  match s t:
    case S.NoChild{} _: True{}
    case S.Exhausted{} _: True{}
    case S.Query{x} S.Query{y}: fits(x,y)
    case S.Visit{a,b} S.Visit{c,d}: Bool.and(fits(a,c),fits(b,d))
    case _ _: False{}

def within(s: S.Schedule,+root: S.Schedule) -> Bool:
  match s:
    case S.NoChild{}: True{}
    case S.Exhausted{}: True{}
    case S.Query{x}: within(x,root)
    case S.Visit{+a,b}: Bool.and(fits(a,root),Bool.and(within(a,root),within(b,root)))

def both(+a: Bool,+b: Bool,p: {a == True{} : Bool},q: {b == True{} : Bool}) ->
  {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},p) : {Bool.and(_,b) == True{} : Bool}
  q

def refl(+s: S.Schedule) -> {fits(s,s) == True{} : Bool}:
  match s:
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}
    case S.Query{+x}: refl(x)
    case S.Visit{+a,+b}: both(fits(a,a),fits(b,b),refl(a),refl(b))

def compose(+s: S.Schedule,+t: S.Schedule,+u: S.Schedule,
            +a: {fits(s,t) == True{} : Bool},+b: {fits(t,u) == True{} : Bool}) ->
  {fits(s,u) == True{} : Bool}:
  match s t u:
    case S.NoChild{} _ _: {==}
    case S.Exhausted{} _ _: {==}
    case S.Query{+x} S.Query{+y} S.Query{+z}: compose(x,y,z,a,b)
    case S.Query{_} S.Query{_} S.NoChild{}: U.impossible({False{} == True{} : Bool},b)
    case S.Query{_} S.Query{_} S.Exhausted{}: U.impossible({False{} == True{} : Bool},b)
    case S.Query{_} S.Query{_} S.Visit{_,_}: U.impossible({False{} == True{} : Bool},b)
    case S.Query{+x} S.NoChild{} +z: U.impossible({fits(S.Query{x},z) == True{} : Bool},a)
    case S.Query{+x} S.Exhausted{} +z: U.impossible({fits(S.Query{x},z) == True{} : Bool},a)
    case S.Query{+x} S.Visit{_,_} +z: U.impossible({fits(S.Query{x},z) == True{} : Bool},a)
    case S.Visit{+i,+j} S.Visit{+k,+l} S.Visit{+m,+n}:
      both(fits(i,m),fits(j,n),
        compose(i,k,m,U.left(fits(i,k),fits(j,l),a),U.left(fits(k,m),fits(l,n),b)),
        compose(j,l,n,U.right(fits(i,k),fits(j,l),a),U.right(fits(k,m),fits(l,n),b)))
    case S.Visit{_,_} S.Visit{_,_} S.NoChild{}: U.impossible({False{} == True{} : Bool},b)
    case S.Visit{_,_} S.Visit{_,_} S.Exhausted{}: U.impossible({False{} == True{} : Bool},b)
    case S.Visit{_,_} S.Visit{_,_} S.Query{_}: U.impossible({False{} == True{} : Bool},b)
    case S.Visit{+i,+j} S.NoChild{} +z: U.impossible({fits(S.Visit{i,j},z) == True{} : Bool},a)
    case S.Visit{+i,+j} S.Exhausted{} +z: U.impossible({fits(S.Visit{i,j},z) == True{} : Bool},a)
    case S.Visit{+i,+j} S.Query{_} +z: U.impossible({fits(S.Visit{i,j},z) == True{} : Bool},a)

def fields(+n: Nat,+s: S.Schedule,+t: S.Schedule,+ok: {fits(s,t) == True{} : Bool}) ->
  {fits(S.passes(n,s),S.passes(n,t)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++n: both(fits(s,t),fits(S.passes(n,s),S.passes(n,t)),ok,fields(n,s,t,ok))

def grow(+depth: Nat,+links: Nat) ->
  {fits(S.schedule(depth,links),S.schedule(1n+depth,links)) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++n: fields(links,S.schedule(n,links),S.schedule(1n+n,links),grow(n,links))

def scan(+n: Nat,+s: S.Schedule,+root: S.Schedule,+fit: {fits(s,root) == True{} : Bool},
         +ok: {within(s,root) == True{} : Bool}) ->
  {within(S.passes(n,s),root) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++n:
      +left = within(s,root)
      +right = within(S.passes(n,s),root)
      both(fits(s,root),Bool.and(left,right),fit,both(left,right,ok,scan(n,s,root,fit,ok)))

def nested(+depth: Nat,+links: Nat,+root: S.Schedule,
           ok: {fits(S.schedule(depth,links),root) == True{} : Bool}) ->
  {within(S.schedule(depth,links),root) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++n:
      +s = S.schedule(n,links)
      +fit = compose(s,S.schedule(1n+n,links),root,grow(n,links),ok)
      scan(links,s,root,fit,nested(n,links,root,fit))

def full(+depth: Nat,+links: Nat) ->
  {within(S.schedule(depth,links),S.schedule(depth,links)) == True{} : Bool}:
  +s = S.schedule(depth,links)
  nested(depth,links,s,refl(s))
