import Base
import ./Goose.bend as G
import ./Semantics.bend as S

# A callee keeps its own proof when a caller gives it other slots. Each
# entry sends one slot to another. Slots without an entry are refused.
type Names is Data:
  NoSlots{}
  Slot{from: Nat, to: Nat, rest: Names}

# Call and constant ordinals only label a tree. They have maps of their own.
type Moves is Data:
  Moves{slots: Names, calls: Names, tags: Names}

def slots(m: Moves) -> Names:
  match m:
    case Moves{a,_,_}: a

def calls(m: Moves) -> Names:
  match m:
    case Moves{_,b,_}: b

def tags(m: Moves) -> Names:
  match m:
    case Moves{_,_,c}: c

def name(m: Names,+x: Nat) -> Nat:
  match m:
    case NoSlots{}: x
    case Slot{a,b,rest}: Bool.pick(Nat,Nat.is_eq(a,x),b,name(rest,x))

def known(m: Names,+x: Nat) -> Bool:
  match m:
    case NoSlots{}: False{}
    case Slot{a,b,rest}: Bool.or(Nat.is_eq(a,x),known(rest,x))

def agree(a: Bool,+b: Bool) -> Bool:
  Bool.pick(Bool,a,b,Bool.not(b))

# No other slot shares the image of a slot that is about to be bound.
def fresh(m: Names,+x: Nat,+y: Nat) -> Bool:
  match m:
    case NoSlots{}: True{}
    case Slot{a,b,rest}: Bool.and(agree(Nat.is_eq(x,a),Nat.is_eq(y,b)),fresh(rest,x,y))

def bound(+m: Names,+x: Nat) -> Bool:
  Bool.and(known(m,x),fresh(m,x,name(m,x)))

def move(e: G.Expr,+m: Moves) -> G.Expr:
  match e:
    case G.Name{x}: G.Name{name(slots(m),x)}
    case G.Member{x,k}: G.Member{name(slots(m),x),k}
    case G.Update{x,k,v}: G.Update{name(slots(m),x),k,move(v,m)}
    case G.Constant{t,v}: G.Constant{name(tags(m),t),v}
    case G.NamedPower{t,k}: G.NamedPower{name(tags(m),t),k}
    case G.Length{x}: G.Length{move(x,m)}
    case G.Index{x,y}: G.Index{move(x,m),move(y,m)}
    case G.Column{x,y}: G.Column{move(x,m),move(y,m)}
    case G.RankedLayout{r,t,n,k,s}: G.RankedLayout{name(slots(m),r),t,n,name(slots(m),k),s}
    case G.RankedRegion{r,t,n,k,s,a,u,f,w}: G.RankedRegion{name(slots(m),r),t,n,name(slots(m),k),s,a,u,f,w}
    case G.RankedTail{r,t,n,k,s,a,u,f,w,c,l}: G.RankedTail{name(slots(m),r),t,n,name(slots(m),k),s,a,u,f,w,c,l}
    case G.RankedFrame{r,t,n,k,s,a,u,f,w,c,l,z}: G.RankedFrame{name(slots(m),r),t,n,name(slots(m),k),s,a,u,f,w,c,l,z}
    case G.RankedStorage{r,t,n,k,s,a,u,f,w}: G.RankedStorage{name(slots(m),r),t,n,name(slots(m),k),s,a,u,f,w}
    case G.RankedImage{r,t,n,k,s,a}: G.RankedImage{name(slots(m),r),t,n,name(slots(m),k),s,a}
    case G.Walk{r,f,c,a,b,d,s,t}: G.Walk{name(slots(m),r),f,name(slots(m),c),move(a,m),move(b,m),move(d,m),move(s,m),move(t,m)}
    case G.Revise{x,y}: G.Revise{move(x,m),move(y,m)}
    case G.Narrow{w,x}: G.Narrow{w,move(x,m)}
    case G.CheckedNarrow{w,x}: G.CheckedNarrow{w,move(x,m)}
    case G.WidenUnsigned{a,b,x}: G.WidenUnsigned{a,b,move(x,m)}
    case G.Shr{x,y}: G.Shr{move(x,m),move(y,m)}
    case G.Cast32{x}: G.Cast32{move(x,m)}
    case G.Widen32{x}: G.Widen32{move(x,m)}
    case G.Not{x}: G.Not{move(x,m)}
    case G.Compute{op,check,x,y}: G.Compute{op,check,move(x,m),move(y,m)}
    case G.Binary{op,x,y}: G.Binary{op,move(x,m),move(y,m)}
    case G.Pair{x,y}: G.Pair{move(x,m),move(y,m)}
    case G.First{x}: G.First{move(x,m)}
    case G.Second{x}: G.Second{move(x,m)}
    case G.If{c,y,n}: G.If{move(c,m),move(y,m),move(n,m)}
    case G.Let{x,v,rest}: G.Let{name(slots(m),x),move(v,m),move(rest,m)}
    case G.Return{x}: G.Return{move(x,m)}
    case G.Block{x}: G.Block{move(x,m)}
    case G.Share{x}: G.Share{move(x,m)}
    case G.Call{i,x}: G.Call{name(calls(m),i),move(x,m)}
    case G.Expanded{x}: G.Expanded{move(x,m)}
    case G.ShortFold{o,c,a,t,g,s}:
      G.ShortFold{name(slots(m),o),name(slots(m),c),name(slots(m),a),name(slots(m),t),move(g,m),move(s,m)}
    case G.Fold{o,c,a,t,g,s}:
      G.Fold{name(slots(m),o),name(slots(m),c),name(slots(m),a),name(slots(m),t),move(g,m),move(s,m)}
    case other: other

def both(a: Bool,b: Bool) -> Bool:
  Bool.and(a,b)

# The shapes that a nested query uses. Any other one is refused.
def good(e: G.Expr,+m: Names) -> Bool:
  match e:
    case G.Name{x}: known(m,x)
    case G.Member{x,k}: known(m,x)
    case G.Update{x,k,v}: both(known(m,x),good(v,m))
    case G.Constant{t,v}: True{}
    case G.NamedPower{t,k}: True{}
    case G.Integer{v}: True{}
    case G.Boolean{b}: True{}
    case G.Boundary{b,k}: True{}
    case G.Power{k}: True{}
    case G.Literal32{xs}: True{}
    case G.Abort{}: True{}
    case G.Recur{}: True{}
    case G.Length{x}: good(x,m)
    case G.Index{x,y}: both(good(x,m),good(y,m))
    case G.Column{x,y}: both(good(x,m),good(y,m))
    case G.RankedLayout{r,t,n,k,s}: both(known(m,r),known(m,k))
    case G.RankedRegion{r,t,n,k,s,a,u,f,w}: both(known(m,r),known(m,k))
    case G.RankedTail{r,t,n,k,s,a,u,f,w,c,l}: both(known(m,r),known(m,k))
    case G.RankedFrame{r,t,n,k,s,a,u,f,w,c,l,z}: both(known(m,r),known(m,k))
    case G.RankedStorage{r,t,n,k,s,a,u,f,w}: both(known(m,r),known(m,k))
    case G.RankedImage{r,t,n,k,s,a}: both(known(m,r),known(m,k))
    case G.Walk{r,f,c,a,b,d,s,t}:
      both(bound(m,c),both(good(a,m),both(good(b,m),both(good(d,m),both(good(s,m),good(t,m))))))
    case G.Revise{x,y}: both(good(x,m),good(y,m))
    case G.Narrow{w,x}: good(x,m)
    case G.CheckedNarrow{w,x}: good(x,m)
    case G.WidenUnsigned{a,b,x}: good(x,m)
    case G.Shr{x,y}: both(good(x,m),good(y,m))
    case G.Cast32{x}: good(x,m)
    case G.Widen32{x}: good(x,m)
    case G.Not{x}: good(x,m)
    case G.Compute{op,check,x,y}: both(good(x,m),good(y,m))
    case G.Binary{op,x,y}: both(good(x,m),good(y,m))
    case G.Pair{x,y}: both(good(x,m),good(y,m))
    case G.First{x}: good(x,m)
    case G.Second{x}: good(x,m)
    case G.If{c,y,n}: both(good(c,m),both(good(y,m),good(n,m)))
    case G.Let{x,v,rest}: both(bound(m,x),both(good(v,m),good(rest,m)))
    case G.Return{x}: good(x,m)
    case G.Block{x}: good(x,m)
    case G.Share{x}: good(x,m)
    case G.Call{i,x}: good(x,m)
    case G.Expanded{x}: good(x,m)
    case G.ShortFold{o,c,a,t,g,s}:
      both(bound(m,o),both(bound(m,c),both(bound(m,a),both(bound(m,t),both(good(g,m),good(s,m))))))
    case G.Fold{o,c,a,t,g,s}:
      both(bound(m,o),both(bound(m,c),both(bound(m,a),both(bound(m,t),both(good(g,m),good(s,m))))))
    case other: False{}

# What the two environments hold in the slots that correspond. One
# equation between these lists is all that a call has to supply.
def before(m: Names,+env: G.Env) -> List<&2,S.Value>:
  match m:
    case NoSlots{}: Nil{}
    case Slot{a,b,rest}: G.lookup(env,a) <> before(rest,env)

def after(m: Names,+env: G.Env) -> List<&2,S.Value>:
  match m:
    case NoSlots{}: Nil{}
    case Slot{a,b,rest}: G.lookup(env,b) <> after(rest,env)

def Same(m: Names,new: G.Env,old: G.Env) -> Data:
  {after(m,new) == before(m,old) : List<&2,S.Value>}

def at(m: Names,+x: Nat,vs: List<&2,S.Value>) -> S.Value:
  match m vs:
    case Slot{a,b,rest} v<>more: Bool.pick(S.Value,Nat.is_eq(a,x),v,at(rest,x,more))
    case _ _: S.Fault{}

def put(m: Names,+x: Nat,+v: S.Value,vs: List<&2,S.Value>) -> List<&2,S.Value>:
  match m vs:
    case Slot{a,b,rest} old<>more: S.choose(S.bit(Nat.is_eq(x,a)),v,old) <> put(rest,x,v,more)
    case _ _: Nil{}
