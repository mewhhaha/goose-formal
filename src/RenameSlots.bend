import Base
import ./Finite.bend as F
import ./Goose.bend as G
import ./Rename.bend as R
import ./Semantics.bend as S
import ./SizeTotal.bend as U

def index(+i: Nat,+j: Nat,ok: {Nat.is_eq(i,j) == True{} : Bool}) -> {i == j : Nat}:
  F.reflect(i,j,%Equal.sym(Bool,Nat.is_eq(i,j),True{},ok) : F.Passed(Some{_}) Unit{})

# A slot with an entry reads its place in the list of kept values.
def found(+t: Bool,+a: Nat,+b: Nat,+rest: R.Names,+x: Nat,+env: G.Env,+same: {Nat.is_eq(a,x) == t : Bool},
          ok: {Bool.or(t,R.known(rest,x)) == True{} : Bool},
          next: @ok: {R.known(rest,x) == True{} : Bool} ->
            {G.lookup(env,R.name(rest,x)) == R.at(rest,x,R.after(rest,env)) : S.Value}) ->
  {G.lookup(env,Bool.pick(Nat,t,b,R.name(rest,x))) ==
   Bool.pick(S.Value,t,G.lookup(env,b),R.at(rest,x,R.after(rest,env))) : S.Value}:
  match t:
    case True{}: {==}
    case False{}: next(ok)

def target(+m: R.Names,+x: Nat,+env: G.Env,ok: {R.known(m,x) == True{} : Bool}) ->
  {G.lookup(env,R.name(m,x)) == R.at(m,x,R.after(m,env)) : S.Value}:
  match m:
    case R.NoSlots{}: U.impossible({G.lookup(env,x) == S.Fault{} : S.Value},ok)
    case R.Slot{+a,+b,+rest}:
      found(Nat.is_eq(a,x),a,b,rest,x,env,{==},ok,ok => target(rest,x,env,ok))

def origin(+t: Bool,+a: Nat,+rest: R.Names,+x: Nat,+env: G.Env,+same: {Nat.is_eq(a,x) == t : Bool},
          ok: {Bool.or(t,R.known(rest,x)) == True{} : Bool},
          next: @ok: {R.known(rest,x) == True{} : Bool} ->
            {G.lookup(env,x) == R.at(rest,x,R.before(rest,env)) : S.Value}) ->
  {G.lookup(env,x) ==
   Bool.pick(S.Value,t,G.lookup(env,a),R.at(rest,x,R.before(rest,env))) : S.Value}:
  match t:
    case True{}:
      %index(a,x,same) : {G.lookup(env,_) == G.lookup(env,a) : S.Value}
      {==}
    case False{}: next(ok)

def source(+m: R.Names,+x: Nat,+env: G.Env,ok: {R.known(m,x) == True{} : Bool}) ->
  {G.lookup(env,x) == R.at(m,x,R.before(m,env)) : S.Value}:
  match m:
    case R.NoSlots{}: U.impossible({G.lookup(env,x) == S.Fault{} : S.Value},ok)
    case R.Slot{+a,+b,+rest}:
      origin(Nat.is_eq(a,x),a,rest,x,env,{==},ok,ok => source(rest,x,env,ok))

def read(+m: R.Names,+x: Nat,+new: G.Env,+old: G.Env,+ok: {R.known(m,x) == True{} : Bool},same: R.Same(m,new,old)) ->
  {G.lookup(new,R.name(m,x)) == G.lookup(old,x) : S.Value}:
  %Equal.sym(S.Value,G.lookup(new,R.name(m,x)),R.at(m,x,R.after(m,new)),target(m,x,new,ok)) :
    {_ == G.lookup(old,x) : S.Value}
  %Equal.sym(S.Value,G.lookup(old,x),R.at(m,x,R.before(m,old)),source(m,x,old,ok)) :
    {R.at(m,x,R.after(m,new)) == _ : S.Value}
  %same : {R.at(m,x,R.after(m,new)) == R.at(m,x,_) : S.Value}
  {==}

def stored(+m: R.Names,+x: Nat,+v: S.Value,+env: G.Env) ->
  {R.before(m,G.Bind{x,v,env}) == R.put(m,x,v,R.before(m,env)) : List<&2,S.Value>}:
  match m:
    case R.NoSlots{}: {==}
    case R.Slot{+a,+b,+rest}:
      +head = S.choose(S.bit(Nat.is_eq(x,a)),v,G.lookup(env,a))
      %stored(rest,x,v,env) : {head <> R.before(rest,G.Bind{x,v,env}) == head <> _ : List<&2,S.Value>}
      {==}

def agreed(+a: Bool,+b: Bool,ok: {R.agree(a,b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: Equal.sym(Bool,False{},True{},ok)
    case False{} True{}: ok
    case False{} False{}: {==}

def placed(+m: R.Names,+x: Nat,+y: Nat,+v: S.Value,+env: G.Env,+ok: {R.fresh(m,x,y) == True{} : Bool}) ->
  {R.after(m,G.Bind{y,v,env}) == R.put(m,x,v,R.after(m,env)) : List<&2,S.Value>}:
  match m:
    case R.NoSlots{}: {==}
    case R.Slot{+a,+b,+rest}:
      +s = Nat.is_eq(x,a)
      +t = Nat.is_eq(y,b)
      +more = R.fresh(rest,x,y)
      +old = G.lookup(env,b)
      +tail = R.after(rest,G.Bind{y,v,env})
      %placed(rest,x,y,v,env,U.right(R.agree(s,t),more,ok)) :
        {S.choose(S.bit(t),v,old) <> tail == S.choose(S.bit(s),v,old) <> _ : List<&2,S.Value>}
      %Equal.sym(Bool,s,t,agreed(s,t,U.left(R.agree(s,t),more,ok))) :
        {S.choose(S.bit(t),v,old) <> tail == S.choose(S.bit(_),v,old) <> tail : List<&2,S.Value>}
      {==}

def bind(+m: R.Names,+x: Nat,+v: S.Value,+new: G.Env,+old: G.Env,+ok: {R.bound(m,x) == True{} : Bool},
         +same: R.Same(m,new,old)) -> R.Same(m,G.Bind{R.name(m,x),v,new},G.Bind{x,v,old}):
  +y = R.name(m,x)
  %Equal.sym(List<&2,S.Value>,R.after(m,G.Bind{y,v,new}),R.put(m,x,v,R.after(m,new)),
    placed(m,x,y,v,new,U.right(R.known(m,x),R.fresh(m,x,y),ok))) :
    {_ == R.before(m,G.Bind{x,v,old}) : List<&2,S.Value>}
  %Equal.sym(List<&2,S.Value>,R.before(m,G.Bind{x,v,old}),R.put(m,x,v,R.before(m,old)),stored(m,x,v,old)) :
    {R.put(m,x,v,R.after(m,new)) == _ : List<&2,S.Value>}
  %same : {R.put(m,x,v,R.after(m,new)) == R.put(m,x,v,_) : List<&2,S.Value>}
  {==}

# Two slots coincide exactly when their images do.
def met(+t: Bool,+a: Nat,+b: Nat,+rest: R.Names,+x: Nat,+y: Nat,+q: Nat,+same: {Nat.is_eq(a,q) == t : Bool},
        one: {Nat.is_eq(x,a) == Nat.is_eq(y,b) : Bool},
        next: @ok: {R.known(rest,q) == True{} : Bool} ->
          {Nat.is_eq(y,R.name(rest,q)) == Nat.is_eq(x,q) : Bool},
        ok: {Bool.or(t,R.known(rest,q)) == True{} : Bool}) ->
  {Nat.is_eq(y,Bool.pick(Nat,t,b,R.name(rest,q))) == Nat.is_eq(x,q) : Bool}:
  match t:
    case True{}:
      %index(a,q,same) : {Nat.is_eq(y,b) == Nat.is_eq(x,_) : Bool}
      Equal.sym(Bool,Nat.is_eq(x,a),Nat.is_eq(y,b),one)
    case False{}: next(ok)

def prior(+m: R.Names,+x: Nat,+y: Nat,+q: Nat,ok: {R.known(m,q) == True{} : Bool},+apart: {R.fresh(m,x,y) == True{} : Bool}) ->
  {Nat.is_eq(y,R.name(m,q)) == Nat.is_eq(x,q) : Bool}:
  match m:
    case R.NoSlots{}: U.impossible({Nat.is_eq(y,q) == Nat.is_eq(x,q) : Bool},ok)
    case R.Slot{+a,+b,+rest}:
      +s = Nat.is_eq(x,a)
      +t = Nat.is_eq(y,b)
      +more = R.fresh(rest,x,y)
      met(Nat.is_eq(a,q),a,b,rest,x,y,q,{==},agreed(s,t,U.left(R.agree(s,t),more,apart)),
        ok => prior(rest,x,y,q,ok,U.right(R.agree(s,t),more,apart)),ok)
