import Base
import ./RegionCache.bend as C
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D

# A branch carries both the chosen width and the latest owner. Sharing
# the pair before reassembly preserves a failed computation as well.
def pass(v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r => S.bind(S.first(x),+a => S.apply(~S.pair,a,r))))

def passed(+xs: List<&2,List<&2,Nat>>,+r: C.Reply) ->
  {pass(C.value(xs,r)) == C.value(xs,r) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{w,ys}: {==}

def declared(+xs: List<&2,List<&2,Nat>>,+d: Nat) -> D.Cursor:
  Bool.pick(D.Cursor,Nat.is_lt(d,S.rows(xs)),D.At{D.wide(S.row_at(xs,d),4n)},D.Outside{})

def choose(+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> C.Reply:
  R.choose(xs,ys,i,+m => +zs => +j => R.run(plan,p,m,xs,zs,j,0n))

def eq(v: S.Value,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(k))

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def fixed(+a: S.Value) -> S.Value:
  either(either(eq(a,0n),eq(a,1n)),eq(a,2n))

def arms(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +k: S.Value,+d: S.Value,a: S.Value,s: S.Value,t: S.Value,e: S.Value) -> S.Value:
  +r : S.Value = S.Good{D.record(xs,ys)}
  +ok = S.binary(S.SignedGe{},S.Exact{},d,S.word(0n))
  S.choose(eq(k,5n),S.apply(~S.pair,S.choose(fixed(a),S.word(0n),S.word(1n)),r),
    S.choose(S.binary(S.And{},S.Exact{},eq(k,8n),ok),s,
      S.choose(eq(k,13n),t,
        S.choose(S.binary(S.And{},S.Exact{},eq(k,9n),ok),e,S.apply(~S.pair,S.word(0n),r)))))

def choice(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,s: S.Value,t: S.Value,e: S.Value) -> S.Value:
  +ok = Nat.is_lt(i,S.rows(ys))
  +row = S.row_at(ys,i)
  arms(xs,ys,S.within(ok,S.word(S.cell(row,0n))),S.within(ok,S.word(S.cell(row,3n))),
    S.within(ok,S.word(S.cell(row,9n))),s,t,e)

def array_case(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat) ->
  {S.apply(~S.pair,S.choose(fixed(S.word(a)),S.word(0n),S.word(1n)),S.Good{D.record(xs,ys)}) ==
   C.value(xs,C.Width{R.array(a),ys}) : S.Value}:
  match a:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n+j: {==}

def declaration(+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
                +m: Nat,+d: Nat,+ok: Bool) ->
  {S.choose(S.bit(ok),C.value(xs,R.run(plan,p,m,xs,ys,declared(xs,d),0n)),C.value(xs,C.Width{0n,ys})) ==
   C.value(xs,Bool.pick(C.Reply,Bool.pick(Bool,Nat.is_eq(m,0n),Bool.or(ok,False{}),ok),R.run(plan,p,m,xs,ys,
      Bool.pick(D.Cursor,ok,declared(xs,d),D.NoFields{}),0n),C.Width{0n,ys})) : S.Value}:
  match m ok:
    case 0n True{}: {==}
    case 1n+n True{}: {==}
    case 0n False{}: {==}
    case 1n+n False{}: {==}

def select(+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +k: Nat,+d: Nat,+a: Nat,+first: Nat) ->
  {arms(xs,ys,S.word(k),S.word(d),S.word(a),
      C.value(xs,R.run(plan,p,0n,xs,ys,declared(xs,d),0n)),
      C.value(xs,R.run(plan,p,1n,xs,ys,D.At{first},0n)),
      C.value(xs,R.run(plan,p,2n,xs,ys,declared(xs,d),0n))) ==
   C.value(xs,Bool.pick(C.Reply,Nat.is_eq(k,5n),C.Width{R.array(a),ys},
     Bool.pick(C.Reply,R.container(k,d),R.run(plan,p,R.mode(k),xs,ys,
       Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{first},D.first(xs,k,d)),0n),C.Width{0n,ys}))) : S.Value}:
  match k:
    case 5n: array_case(xs,ys,a)
    case 8n: declaration(plan,p,xs,ys,0n,d,D.nonnegative(d))
    case 9n: declaration(plan,p,xs,ys,2n,d,D.nonnegative(d))
    case 13n: {==}
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 6n: {==}
    case 7n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 14n+n: {==}

def branch(+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +s: S.Value,+t: S.Value,+e: S.Value,inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           struct: {s == C.value(xs,R.run(plan,p,0n,xs,ys,declared(xs,S.cell(S.row_at(ys,i),3n)),0n)) : S.Value},
           tuple: {t == C.value(xs,R.run(plan,p,1n,xs,ys,D.At{S.cell(S.row_at(ys,i),4n)},0n)) : S.Value},
           enum: {e == C.value(xs,R.run(plan,p,2n,xs,ys,declared(xs,S.cell(S.row_at(ys,i),3n)),0n)) : S.Value}) ->
  {choice(xs,ys,i,s,t,e) == C.value(xs,choose(plan,p,xs,ys,i)) : S.Value}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +a = S.cell(row,9n)
  +first = S.cell(row,4n)
  +j = declared(xs,d)
  +u = C.value(xs,R.run(plan,p,0n,xs,ys,j,0n))
  +v = C.value(xs,R.run(plan,p,1n,xs,ys,D.At{first},0n))
  +w = C.value(xs,R.run(plan,p,2n,xs,ys,j,0n))
  +goal = C.value(xs,choose(plan,p,xs,ys,i))
  %Equal.sym(S.Value,s,u,struct) : {choice(xs,ys,i,_,t,e) == goal : S.Value}
  %Equal.sym(S.Value,t,v,tuple) : {choice(xs,ys,i,u,_,e) == goal : S.Value}
  %Equal.sym(S.Value,e,w,enum) : {choice(xs,ys,i,u,v,_) == goal : S.Value}
  +selected = Bool.pick(C.Reply,Nat.is_eq(k,5n),C.Width{R.array(a),ys},
    Bool.pick(C.Reply,R.container(k,d),R.run(plan,p,R.mode(k),xs,ys,R.first(xs,row),0n),C.Width{0n,ys}))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {arms(xs,ys,S.within(_,S.word(k)),S.within(_,S.word(d)),S.within(_,S.word(a)),u,v,w) ==
     C.value(xs,Bool.pick(C.Reply,_,selected,C.Failed{})) : S.Value}
  select(plan,p,xs,ys,k,d,a,first)
