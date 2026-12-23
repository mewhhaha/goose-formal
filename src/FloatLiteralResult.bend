import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./LinkedGuard.bend as J
import ./LiteralTree.bend as L
import ./LiteralResult.bend as R
import ./LiteralScalar.bend as Sc
import ./FloatTree.bend as F
import ./FloatTreeResult.bend as FR
import ./FloatLiteralTree.bend as T
import ./Visits.bend as V

def record(xs: List<&2,List<&2,Nat>>,ts: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  FR.record(xs,ts,ys)

def routes() -> List<&2,S.Route>:
  T.routes()

def Sound(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Data:
  V.Sound(True{},n,routes(),record(xs,ts,ys),S.enter(S.table(xs),i))

# What a row says about one of its routes.
def along(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
          +gate: Bool,+steps: List<&2,S.Step>,+returns: Bool) -> Bool:
  S.walked(True{},n,routes(),routes(),record(xs,ts,ys),S.depart(gate,steps,record(xs,ts,ys),returns,S.Found{i,h}))

def kind(+h: List<&2,Nat>,+k: Nat) -> Bool:
  Nat.is_eq(L.link(h,2n),k)

def child(+c: Nat) -> List<&2,S.Step>:
  [S.Step{4n,c,True{}}]

def typing() -> List<&2,S.Step>:
  [S.Step{5n,10n,True{}}]

def operand(+c: Nat) -> List<&2,S.Step>:
  S.Need{4n,c,True{}} <> typing()

def Rows(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Type:
  V.Yes(along(n,xs,ts,ys,i,h,Bool.or(kind(h,18n),kind(h,19n)),child(7n),True{})) &
  V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),child(8n),True{})) &
  V.Yes(along(n,xs,ts,ys,i,h,kind(h,17n),L.names(),True{})) &
  V.Yes(along(n,xs,ts,ys,i,h,Bool.or(kind(h,17n),kind(h,19n)),typing(),False{})) &
  V.Yes(along(n,xs,ts,ys,i,h,kind(h,11n),child(5n),True{})) &
  V.Yes(along(n,xs,ts,ys,i,h,kind(h,27n),child(8n),True{})) &
  V.Yes(along(n,xs,ts,ys,i,h,kind(h,27n),child(9n),True{})) &
  V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(7n),False{})) &
  V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(8n),False{}))

def walk(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+todo: List<&2,S.Route>) -> Bool:
  S.walked(True{},1n+n,todo,routes(),record(xs,ts,ys),S.Found{i,h})

def parts(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
          +ok: V.Sound(True{},1n+n,routes(),record(xs,ts,ys),S.Found{i,h})) -> Rows(n,xs,ts,ys,i,h):
  +a = along(n,xs,ts,ys,i,h,Bool.or(kind(h,18n),kind(h,19n)),child(7n),True{})
  +b = along(n,xs,ts,ys,i,h,kind(h,19n),child(8n),True{})
  +c = along(n,xs,ts,ys,i,h,kind(h,17n),L.names(),True{})
  +d = along(n,xs,ts,ys,i,h,Bool.or(kind(h,17n),kind(h,19n)),typing(),False{})
  +e = along(n,xs,ts,ys,i,h,kind(h,11n),child(5n),True{})
  +f = along(n,xs,ts,ys,i,h,kind(h,27n),child(8n),True{})
  +g = along(n,xs,ts,ys,i,h,kind(h,27n),child(9n),True{})
  +x = along(n,xs,ts,ys,i,h,kind(h,19n),operand(7n),False{})
  +y = along(n,xs,ts,ys,i,h,kind(h,19n),operand(8n),False{})
  +t2 = walk(n,xs,ts,ys,i,h,T.binary())
  +t3 = walk(n,xs,ts,ys,i,h,T.naming())
  +t4 = walk(n,xs,ts,ys,i,h,T.typing())
  +t5 = walk(n,xs,ts,ys,i,h,T.blocks())
  +t6 = walk(n,xs,ts,ys,i,h,T.then())
  +t7 = walk(n,xs,ts,ys,i,h,T.otherwise())
  +t8 = walk(n,xs,ts,ys,i,h,T.left_type())
  +t9 = walk(n,xs,ts,ys,i,h,T.last_route())
  +o2 = V.second(a,t2,ok)
  +o3 = V.second(b,t3,o2)
  +o4 = V.second(c,t4,o3)
  +o5 = V.second(d,t5,o4)
  +o6 = V.second(e,t6,o5)
  +o7 = V.second(f,t7,o6)
  +o8 = V.second(g,t8,o7)
  +o9 = V.second(x,t9,o8)
  (V.first(a,t2,ok),(V.first(b,t3,o2),(V.first(c,t4,o3),(V.first(d,t5,o4),(V.first(e,t6,o5),(V.first(f,t7,o6),(V.first(g,t8,o7),(V.first(x,t9,o8),
    V.first(y,walk(n,xs,ts,ys,i,h,Nil{}),o9)))))))))

# The integer check visits fewer rows, and it starts one call later.
def Fewer(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  @+at: S.Place -> @ok: V.Sound(True{},1n+n,routes(),record(xs,ts,ys),at) -> V.Sound(True{},n,L.routes(),R.record(xs,ys),at)

def shift(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+gate: Bool,+steps: List<&2,S.Step>,+at: S.Place,
          held: Sc.Held(steps,record(xs,ts,ys),R.record(xs,ys)),ih: Fewer(n,xs,ts,ys),
          ok: V.Sound(True{},1n+n,routes(),record(xs,ts,ys),S.depart(gate,steps,record(xs,ts,ys),True{},at))) ->
  V.Sound(True{},n,L.routes(),R.record(xs,ys),S.depart(gate,steps,R.record(xs,ys),True{},at)):
  +r = record(xs,ts,ys)
  %Sc.departs(gate,steps,r,R.record(xs,ys),at,held) : V.Sound(True{},n,L.routes(),R.record(xs,ys),_)
  ih(S.depart(gate,steps,r,True{},at),ok)

def fewer_at(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
             rows: Rows(1n+k,xs,ts,ys,i,h),ia: Fewer(k,xs,ts,ys),ib: Fewer(k,xs,ts,ys),ic: Fewer(k,xs,ts,ys)) ->
  V.Sound(True{},1n+k,L.routes(),R.record(xs,ys),S.Found{i,h}):
  (a,b,c,_,_,_,_,_,_) = rows
  +here : S.Place = S.Found{i,h}
  Sc.join(R.left_of(k,xs,ys,i,h),Bool.and(R.right_of(k,xs,ys,i,h),Bool.and(R.name_of(k,xs,ys,i,h),True{})),
    shift(k,xs,ts,ys,Bool.or(kind(h,18n),kind(h,19n)),child(7n),here,({==},Unit{}),ia,a),
    Sc.join(R.right_of(k,xs,ys,i,h),Bool.and(R.name_of(k,xs,ys,i,h),True{}),
      shift(k,xs,ts,ys,kind(h,19n),child(8n),here,({==},Unit{}),ib,b),
      Sc.join(R.name_of(k,xs,ys,i,h),True{},
        shift(k,xs,ts,ys,kind(h,17n),L.names(),here,({==},({==},({==},Unit{}))),ic,c),{==})))

def fewer(n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: S.Place,
          +ok: V.Sound(True{},1n+n,routes(),record(xs,ts,ys),at)) -> V.Sound(True{},n,L.routes(),R.record(xs,ys),at):
  match n at:
    case 0n S.Ended{}: {==}
    case 1n+_ S.Ended{}: {==}
    case 0n S.Missing{}: ok
    case 1n+_ S.Missing{}: ok
    case 0n S.Found{_,_}: {==}
    case 1n+ +k S.Found{+i,+h}:
      fewer_at(k,xs,ts,ys,i,h,parts(1n+k,xs,ts,ys,i,h,ok),+at => ok => fewer(k,xs,ts,ys,at,ok),
        +at => ok => fewer(k,xs,ts,ys,at,ok),+at => ok => fewer(k,xs,ts,ys,at,ok))

# The integer check at the row itself, at the next depth.
def whole(+on: Bool,+m: Nat,+size: {66n == m : Nat},+k: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+e: Nat,+i: Nat,
          +room: {Nat.add(e,k) == 65n : Nat},+sel: Sound(1n+k,xs,ts,ys,i)) ->
  {L.trial(on,m,S.Exact{},record(xs,ts,ys),S.word(i),S.word(e)) == S.bit(L.literal(k,xs,ys,i)) : S.Value}:
  +p : S.Policy = S.Exact{}
  +n = Nat.sub(65n,e)
  +same : {n == k : Nat} =
    %room : {Nat.sub(_,e) == k : Nat}
    R.left_over(e,k)
  %Equal.sym(S.Value,L.trial(on,m,p,record(xs,ts,ys),S.word(i),S.word(e)),L.trial(on,m,p,R.record(xs,ys),S.word(i),S.word(e)),
    Sc.same(m,on,p,xs,ts,ys,S.word(i),S.word(e))) : {_ == S.bit(L.literal(k,xs,ys,i)) : S.Value}
  %same : {L.trial(on,m,p,R.record(xs,ys),S.word(i),S.word(e)) == S.bit(L.literal(_,xs,ys,i)) : S.Value}
  R.anywhere(on,Nat.is_lt(e,65n),xs,ys,e,i,m,size,{==},R.positive(e,k,room),
    %Equal.sym(Nat,n,k,same) : V.Sound(True{},_,L.routes(),R.record(xs,ys),S.enter(S.table(xs),i))
    fewer(k,xs,ts,ys,S.enter(S.table(xs),i),sel))

def both(x: S.Value,y: S.Value) -> S.Value:
  L.both(S.Exact{},x,y)

def joint(+a: Bool,+b: Bool) -> {both(S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

# The four remaining kinds of node, given the answers that each one needs.
def ladder(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+z: S.Value,+y: S.Value,+q: S.Value,+x: S.Value,+w: S.Value,
           +uz: Bool,+uy: Bool,+uq: Bool,+ux: Bool,+uw: Bool,
           last: @on: V.Yes(a) -> {z == S.bit(uz) : S.Value},right: @on: V.Yes(b) -> {y == S.bit(uy) : S.Value},third: @on: V.Yes(b) -> {q == S.bit(uq) : S.Value},
           left: @on: V.Yes(c) -> {x == S.bit(ux) : S.Value},sum: @on: V.Yes(d) -> {w == S.bit(uw) : S.Value}) ->
  {S.choose(S.bit(a),z,S.choose(S.bit(b),both(y,q),S.choose(S.bit(c),x,S.choose(S.bit(d),w,S.bit(False{}))))) ==
   S.bit(Bool.pick(Bool,a,uz,Bool.pick(Bool,b,Bool.and(uy,uq),Bool.pick(Bool,c,ux,Bool.pick(Bool,d,uw,False{}))))) : S.Value}:
  match a b c d:
    case True{} _ _ _: last({==})
    case False{} True{} _ _: R.joined(y,q,uy,uq,right({==}),third({==}))
    case False{} False{} True{} _: left({==})
    case False{} False{} False{} True{}: sum({==})
    case False{} False{} False{} False{}: {==}

def summed(+f: Bool,+g: Bool,+h: Bool,+u: Bool,+v: Bool,+q: Bool) ->
  {S.choose(S.invert(S.bit(f)),S.bit(q),both(S.choose(S.bit(g),S.bit(True{}),S.bit(u)),S.choose(S.bit(h),S.bit(True{}),S.bit(v)))) ==
   S.bit(Bool.pick(Bool,Bool.not(f),q,Bool.and(Bool.or(g,u),Bool.or(h,v)))) : S.Value}:
  match f g h u:
    case False{} _ _ _: {==}
    case True{} True{} True{} _: {==}
    case True{} True{} False{} _: {==}
    case True{} False{} True{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} False{} False{}: {==}

def numbers(+t: Nat) -> {Sc.whole(S.Exact{},S.word(t)) == S.bit(Sc.integral(t)) : S.Value}:
  joint(Cmp.is_ge(Z.compare(t,2n)),Cmp.is_le(Z.compare(t,9n)))

def floats(+t: Nat) -> {F.float(S.Exact{},S.word(t)) == S.bit(Sc.floating(t)) : S.Value}:
  FR.either(Nat.is_eq(t,10n),Nat.is_eq(t,11n))

# Arithmetic, once the types of the row and its operands are known.
def computed(+r: S.Value,+n: S.Value,+t: Nat,+tl: Nat,+tr: Nat,+a: Nat,+b: Nat,+x: S.Value,+y: S.Value,+w: S.Value,+u: Bool,+v: Bool,+q: Bool,
             +ka: {T.kind_of(r,L.child(n,7n)) == S.word(a) : S.Value},+kb: {T.kind_of(r,L.child(n,8n)) == S.word(b) : S.Value},
             left: {x == S.bit(u) : S.Value},right: {y == S.bit(v) : S.Value},whole: {w == S.bit(q) : S.Value}) ->
  {T.arithmetics(S.Exact{},r,n,T.Asked{S.word(t),S.word(tl),S.word(tr)},x,y,w) ==
   S.bit(Bool.pick(Bool,Bool.not(Sc.floating(t)),q,Bool.and(Bool.or(Sc.integral(tl),u),Bool.or(Sc.integral(tr),v)))) : S.Value}:
  +p : S.Policy = S.Exact{}
  +want = S.bit(Bool.pick(Bool,Bool.not(Sc.floating(t)),q,Bool.and(Bool.or(Sc.integral(tl),u),Bool.or(Sc.integral(tr),v))))
  +tail = S.choose(S.invert(F.float(p,S.word(t))),w,L.both(p,L.either(p,Sc.whole(p,S.word(tl)),x),L.either(p,Sc.whole(p,S.word(tr)),y)))
  %Equal.sym(S.Value,T.kind_of(r,L.child(n,7n)),S.word(a),ka) : {S.seq(_,S.seq(T.kind_of(r,L.child(n,8n)),tail)) == want : S.Value}
  %Equal.sym(S.Value,T.kind_of(r,L.child(n,8n)),S.word(b),kb) : {S.seq(_,tail) == want : S.Value}
  %Equal.sym(S.Value,F.float(p,S.word(t)),S.bit(Sc.floating(t)),floats(t)) :
    {S.choose(S.invert(_),w,L.both(p,L.either(p,Sc.whole(p,S.word(tl)),x),L.either(p,Sc.whole(p,S.word(tr)),y))) == want : S.Value}
  %Equal.sym(S.Value,Sc.whole(p,S.word(tl)),S.bit(Sc.integral(tl)),numbers(tl)) :
    {S.choose(S.invert(S.bit(Sc.floating(t))),w,L.both(p,L.either(p,_,x),L.either(p,Sc.whole(p,S.word(tr)),y))) == want : S.Value}
  %Equal.sym(S.Value,Sc.whole(p,S.word(tr)),S.bit(Sc.integral(tr)),numbers(tr)) :
    {S.choose(S.invert(S.bit(Sc.floating(t))),w,L.both(p,L.either(p,S.bit(Sc.integral(tl)),x),L.either(p,_,y))) == want : S.Value}
  %Equal.sym(S.Value,x,S.bit(u),left) :
    {S.choose(S.invert(S.bit(Sc.floating(t))),w,L.both(p,L.either(p,S.bit(Sc.integral(tl)),_),L.either(p,S.bit(Sc.integral(tr)),y))) == want : S.Value}
  %Equal.sym(S.Value,y,S.bit(v),right) :
    {S.choose(S.invert(S.bit(Sc.floating(t))),w,L.both(p,L.either(p,S.bit(Sc.integral(tl)),S.bit(u)),L.either(p,S.bit(Sc.integral(tr)),_))) == want : S.Value}
  %Equal.sym(S.Value,w,S.bit(q),whole) :
    {S.choose(S.invert(S.bit(Sc.floating(t))),_,L.both(p,L.either(p,S.bit(Sc.integral(tl)),S.bit(u)),L.either(p,S.bit(Sc.integral(tr)),S.bit(v)))) == want : S.Value}
  summed(Sc.floating(t),Sc.integral(tl),Sc.integral(tr),u,v,q)

# An operand's row exists, and so does its type.
def reads(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+c: Nat,
          on: V.Yes(kind(h,19n)),ok: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(c),False{}))) ->
  V.Yes(Nat.is_lt(L.link(h,c),S.rows(xs))):
  +r = record(xs,ts,ys)
  +l = L.link(h,c)
  V.selects(True{},n,routes(),r,typing(),False{},L.negative(l),Nat.is_lt(l,S.rows(xs)),l,S.row_at(xs,l),
    V.taken(True{},n,routes(),r,operand(c),False{},S.Found{i,h},kind(h,19n),on,ok))

def kinded(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+c: Nat,
           on: V.Yes(kind(h,19n)),ok: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(c),False{}))) ->
  {T.kind_of(record(xs,ts,ys),S.word(L.link(h,c))) == S.word(S.cell(S.row_at(xs,L.link(h,c)),10n)) : S.Value}:
  +l = L.link(h,c)
  +want = S.word(S.cell(S.row_at(xs,l),10n))
  %Equal.sym(Bool,Nat.is_lt(l,S.rows(xs)),True{},reads(n,xs,ts,ys,i,h,c,on,ok)) : {S.within(_,want) == want : S.Value}
  {==}

def operand_type(+on: Bool,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+c: Nat,
                 +yes: V.Yes(kind(h,19n)),+ok: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(c),False{}))) ->
  {F.asked(on,S.Exact{},record(xs,ts,ys),S.widen32(T.kind_of(record(xs,ts,ys),S.word(L.link(h,c))))) ==
   S.word(T.typed(ts,S.row_at(xs,L.link(h,c)))) : S.Value}:
  +r = record(xs,ts,ys)
  +l = L.link(h,c)
  +g = S.row_at(xs,l)
  +id = L.link(g,10n)
  %Equal.sym(S.Value,T.kind_of(r,S.word(l)),S.word(S.cell(g,10n)),kinded(n,xs,ts,ys,i,h,c,yes,ok)) :
    {F.asked(on,S.Exact{},r,S.widen32(_)) == S.word(T.typed(ts,g)) : S.Value}
  FR.numeric(on,xs,ts,ys,id,V.linked(True{},n,routes(),r,Nil{},False{},L.negative(id),Nat.is_lt(id,S.rows(ts)),id,S.row_at(ts,id),
    V.leads(True{},n,routes(),r,typing(),False{},L.negative(l),Nat.is_lt(l,S.rows(xs)),l,g,
      V.taken(True{},n,routes(),r,operand(c),False{},S.Found{i,h},kind(h,19n),yes,ok))))

def own_type(+on: Bool,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
             yes: V.Yes(Bool.or(kind(h,17n),kind(h,19n))),ok: V.Yes(along(n,xs,ts,ys,i,h,Bool.or(kind(h,17n),kind(h,19n)),typing(),False{}))) ->
  {F.asked(on,S.Exact{},record(xs,ts,ys),S.word(L.link(h,10n))) == S.word(T.typed(ts,h)) : S.Value}:
  +r = record(xs,ts,ys)
  +id = L.link(h,10n)
  FR.numeric(on,xs,ts,ys,id,V.linked(True{},n,routes(),r,Nil{},False{},L.negative(id),Nat.is_lt(id,S.rows(ts)),id,S.row_at(ts,id),
    V.taken(True{},n,routes(),r,typing(),False{},S.Found{i,h},Bool.or(kind(h,17n),kind(h,19n)),yes,ok)))

# The tests on a declaration, which exists once its index is not negative.
def declared(+a: Bool,+b: Bool,+c: Bool,+value: S.Value,+v: Bool,+other: S.Value,+o: Bool,
             ok: {value == S.bit(v) : S.Value},rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(both(S.bit(a),S.bit(b)),S.bit(c)),value,other) == S.bit(Bool.pick(Bool,Bool.and(Bool.and(a,b),c),v,o)) : S.Value}:
  match a b c:
    case True{} True{} True{}: ok
    case True{} True{} False{}: rest
    case True{} False{} _: rest
    case False{} _ _: rest

def reading(+in: Bool,+a: Bool,+u: Nat,+w: Nat,+value: S.Value,+v: Bool,+other: S.Value,+o: Bool,on: V.Yes(in),
            ok: {value == S.bit(v) : S.Value},rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(both(S.bit(a),L.equals(S.Exact{},S.widen32(S.within(in,S.word(u))),10n)),
     S.binary(S.SignedLt32{},S.Exact{},S.within(in,S.word(w)),S.word(0n))),value,other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(a,Nat.is_eq(S.link(True{},u),10n)),L.negative(S.link(True{},w))),v,o)) : S.Value}:
  +want = S.bit(Bool.pick(Bool,Bool.and(Bool.and(a,Nat.is_eq(S.link(True{},u),10n)),L.negative(S.link(True{},w))),v,o))
  %Equal.sym(Bool,in,True{},on) :
    {S.choose(both(both(S.bit(a),L.equals(S.Exact{},S.widen32(S.within(_,S.word(u))),10n)),
       S.binary(S.SignedLt32{},S.Exact{},S.within(_,S.word(w)),S.word(0n))),value,other) == want : S.Value}
  %Equal.sym(Cmp,Z.compare32(w,0n),Z.compare(S.link(True{},w),0n),J.zero(w)) :
    {S.choose(both(both(S.bit(a),S.bit(Nat.is_eq(S.link(True{},u),10n))),S.bit(Cmp.is_lt(_))),value,other) == want : S.Value}
  declared(a,Nat.is_eq(S.link(True{},u),10n),L.negative(S.link(True{},w)),value,v,other,o,ok,rest)

def tested(+neg: Bool,+in: Bool,+a: Bool,+u: Nat,+w: Nat,+value: S.Value,+v: Bool,+other: S.Value,+o: Bool,
           inside: @no: {neg == False{} : Bool} -> V.Yes(in),ok: @no: {neg == False{} : Bool} -> @on: V.Yes(in) -> {value == S.bit(v) : S.Value},
           rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(both(both(S.bit(Bool.not(neg)),S.bit(a)),L.equals(S.Exact{},S.widen32(S.within(in,S.word(u))),10n)),
     S.binary(S.SignedLt32{},S.Exact{},S.within(in,S.word(w)),S.word(0n))),value,other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(Bool.and(Bool.not(neg),a),Nat.is_eq(S.link(True{},u),10n)),L.negative(S.link(True{},w))),v,o)) : S.Value}:
  match neg:
    case True{}: rest
    case False{}:
      +on = inside({==})
      reading(in,a,u,w,value,v,other,o,on,ok({==},on),rest)

# A name whose symbol is in range.
def symbol(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+l: Nat,+value: S.Value,+c: Bool,
           +other: S.Value,+o: Bool,+on: V.Yes(Nat.is_lt(l,S.rows(ys))),decl: V.Yes(S.optional_link(S.cell(S.row_at(ys,l),2n),S.rows(xs))),
           ok: R.Good(xs,S.cell(S.row_at(ys,l),2n),value,c),rest: {other == S.bit(o) : S.Value}) ->
  {T.named(S.Exact{},record(xs,ts,ys),L.row(record(xs,ts,ys),11n,S.word(l)),value,other) ==
   S.bit(Bool.pick(Bool,F.variable(xs,S.row_at(ys,l)),c,o)) : S.Value}:
  +r = record(xs,ts,ys)
  +s = S.row_at(ys,l)
  +j = S.cell(s,2n)
  +neg = L.negative(j)
  +in = Nat.is_lt(j,S.rows(xs))
  +row = S.row_at(xs,j)
  +u = S.cell(row,2n)
  +w = S.cell(row,7n)
  +a = Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n)
  +want = S.bit(Bool.pick(Bool,F.variable(xs,s),c,o))
  %Equal.sym(Bool,Nat.is_lt(l,S.rows(ys)),True{},on) :
    {T.named(S.Exact{},r,S.within(_,S.Good{S.Row{s}}),value,other) == want : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(j,0n)),Bool.not(neg),R.upward(Z.compare(j,0n))) :
    {S.choose(both(both(both(S.bit(_),S.bit(a)),L.equals(S.Exact{},S.widen32(S.within(in,S.word(u))),10n)),
       S.binary(S.SignedLt32{},S.Exact{},S.within(in,S.word(w)),S.word(0n))),value,other) == want : S.Value}
  tested(neg,in,a,u,w,value,c,other,o,no => R.beyond(neg,in,decl,no),ok,rest)

def chosen(+k: Bool,+neg: Bool,+f: Bool,+t: S.Value,+body: S.Value,+c: Bool,+v: Bool,+other: S.Value,+o: Bool,typed: @on: V.Yes(k) -> {t == S.bit(f) : S.Value},
           ok: @on: V.Yes(k) -> @no: {neg == False{} : Bool} -> {body == S.bit(Bool.pick(Bool,c,v,o)) : S.Value},+rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(both(S.bit(k),S.bit(Bool.not(neg))),t),body,other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(Bool.and(k,Bool.not(neg)),f),c),v,o)) : S.Value}:
  match k neg f:
    case True{} False{} True{}:
      %Equal.sym(S.Value,t,S.bit(True{}),typed({==})) : {S.choose(_,body,other) == S.bit(Bool.pick(Bool,c,v,o)) : S.Value}
      ok({==},{==})
    case True{} False{} False{}:
      %Equal.sym(S.Value,t,S.bit(False{}),typed({==})) : {S.choose(_,body,other) == S.bit(o) : S.Value}
      rest
    case True{} True{} _: rest
    case False{} _ _: rest

# A name whose symbol exists, given the answer for its declaration.
def Value(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,+value: S.Value,+c: Bool) -> Type:
  @on: V.Yes(Nat.is_lt(L.link(h,11n),S.rows(ys))) -> @low: {L.negative(S.cell(S.row_at(ys,L.link(h,11n)),2n)) == False{} : Bool} ->
    @in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,L.link(h,11n)),2n),S.rows(xs))) ->
    @sel: Sound(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(h,11n)),2n)),8n)) -> {value == S.bit(c) : S.Value}

def following(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,
              +value: S.Value,+c: Bool,+other: S.Value,+o: Bool,+no: {L.negative(L.link(h,11n)) == False{} : Bool},
              +path: R.Path(n,routes(),record(xs,ts,ys),ys,h),ok: Value(n,xs,ts,ys,h,value,c),rest: {other == S.bit(o) : S.Value}) ->
  {T.named(S.Exact{},record(xs,ts,ys),L.row(record(xs,ts,ys),11n,S.word(L.link(h,11n))),value,other) ==
   S.bit(Bool.pick(Bool,F.variable(xs,S.row_at(ys,L.link(h,11n))),c,o)) : S.Value}:
  +l = L.link(h,11n)
  +r = record(xs,ts,ys)
  +on = R.beyond(L.negative(l),Nat.is_lt(l,S.rows(ys)),R.owner(n,routes(),r,ys,h,path),no)
  symbol(xs,ts,ys,l,value,c,other,o,on,R.declared(n,routes(),r,xs,ys,h,{==},no,on,path),
    +low => +in => ok(on,low,in,R.valued(n,routes(),r,xs,ys,h,{==},no,on,low,in,path)),rest)

def named(+n: Nat,+k: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,+t: S.Value,
          +value: S.Value,+c: Bool,+other: S.Value,+o: Bool,typed: @on: V.Yes(k) -> {t == S.word(T.typed(ts,h)) : S.Value},
          path: @on: V.Yes(k) -> R.Path(n,routes(),record(xs,ts,ys),ys,h),ok: Value(n,xs,ts,ys,h,value,c),+rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(both(S.bit(k),S.bit(Cmp.is_ge(Z.compare32(S.cell(h,11n),0n)))),F.float(S.Exact{},t)),
     T.named(S.Exact{},record(xs,ts,ys),L.row(record(xs,ts,ys),11n,S.word(L.link(h,11n))),value,other),other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(Bool.and(k,Bool.not(L.negative(L.link(h,11n)))),Sc.floating(T.typed(ts,h))),
     F.variable(xs,S.row_at(ys,L.link(h,11n)))),c,o)) : S.Value}:
  +x = S.cell(h,11n)
  +l = L.link(h,11n)
  +neg = L.negative(l)
  +r = record(xs,ts,ys)
  +f = Sc.floating(T.typed(ts,h))
  +fits = F.variable(xs,S.row_at(ys,l))
  +body = T.named(S.Exact{},r,L.row(r,11n,S.word(l)),value,other)
  +want = S.bit(Bool.pick(Bool,Bool.and(Bool.and(Bool.and(k,Bool.not(neg)),f),fits),c,o))
  %Equal.sym(Cmp,Z.compare32(x,0n),Z.compare(l,0n),J.zero(x)) :
    {S.choose(both(both(S.bit(k),S.bit(Cmp.is_ge(_))),F.float(S.Exact{},t)),body,other) == want : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(l,0n)),Bool.not(neg),R.upward(Z.compare(l,0n))) :
    {S.choose(both(both(S.bit(k),S.bit(_)),F.float(S.Exact{},t)),body,other) == want : S.Value}
  chosen(k,neg,f,F.float(S.Exact{},t),body,fits,c,other,o,
    on =>
      %Equal.sym(S.Value,t,S.word(T.typed(ts,h)),typed(on)) : {F.float(S.Exact{},_) == S.bit(f) : S.Value}
      floats(T.typed(ts,h)),
    on => no => following(n,xs,ts,ys,h,value,c,other,o,no,path(on),ok,rest),rest)

def rungs(+a: S.Value,+b: S.Value,+c: S.Value,+d: S.Value,+z: S.Value,+y: S.Value,+q: S.Value,+x: S.Value,+w: S.Value) -> S.Value:
  S.choose(a,z,S.choose(b,both(y,q),S.choose(c,x,S.choose(d,w,S.bit(False{})))))

def settled(+a: S.Value,+b: S.Value,+c: S.Value,+d: S.Value,+z: S.Value,+y: S.Value,+q: S.Value,+x: S.Value,+w: S.Value,+want: S.Value,
            +ta: Bool,+tb: Bool,+tc: Bool,+td: Bool,ga: {a == S.bit(ta) : S.Value},gb: {b == S.bit(tb) : S.Value},gc: {c == S.bit(tc) : S.Value},
            gd: {d == S.bit(td) : S.Value},ok: {rungs(S.bit(ta),S.bit(tb),S.bit(tc),S.bit(td),z,y,q,x,w) == want : S.Value}) ->
  {rungs(a,b,c,d,z,y,q,x,w) == want : S.Value}:
  %Equal.sym(S.Value,a,S.bit(ta),ga) : {rungs(_,b,c,d,z,y,q,x,w) == want : S.Value}
  %Equal.sym(S.Value,b,S.bit(tb),gb) : {rungs(S.bit(ta),_,c,d,z,y,q,x,w) == want : S.Value}
  %Equal.sym(S.Value,c,S.bit(tc),gc) : {rungs(S.bit(ta),S.bit(tb),_,d,z,y,q,x,w) == want : S.Value}
  %Equal.sym(S.Value,d,S.bit(td),gd) : {rungs(S.bit(ta),S.bit(tb),S.bit(tc),_,z,y,q,x,w) == want : S.Value}
  ok

def operators(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool) ->
  {L.either(S.Exact{},L.either(S.Exact{},L.either(S.Exact{},L.either(S.Exact{},S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)),S.bit(e)) ==
   S.bit(Bool.or(Bool.or(Bool.or(Bool.or(a,b),c),d),e)) : S.Value}:
  match a b c d:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{}: {==}

def second(+a: Bool,+b: S.Value,+t: Bool,ok: {b == S.bit(t) : S.Value}) -> {both(S.bit(a),b) == S.bit(Bool.and(a,t)) : S.Value}:
  %Equal.sym(S.Value,b,S.bit(t),ok) : {both(S.bit(a),_) == S.bit(Bool.and(a,t)) : S.Value}
  joint(a,t)

def present(+x: Nat) -> {S.binary(S.SignedGe32{},S.Exact{},S.word(x),S.word(0n)) == S.bit(Bool.not(L.negative(S.link(True{},x)))) : S.Value}:
  +l = S.link(True{},x)
  %Equal.sym(Cmp,Z.compare32(x,0n),Z.compare(l,0n),J.zero(x)) : {S.bit(Cmp.is_ge(_)) == S.bit(Bool.not(L.negative(l))) : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(l,0n)),Bool.not(L.negative(l)),R.upward(Z.compare(l,0n))) : {S.bit(_) == S.bit(Bool.not(L.negative(l))) : S.Value}
  {==}

# The answer at one row, given the answer at every row it can reach.
def Answer(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat) -> Type:
  {T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(T.number(n,xs,ts,ys,i)) : S.Value}

def reach(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat) -> Type:
  @+j: Nat -> @sel: Sound(n,xs,ts,ys,j) -> Answer(chk,m,n,f,xs,ts,ys,d,j)

# The value of a declaration that the symbol's row selects.
def value(+chk: F.Checks,+m: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+l: Nat) -> S.Value:
  +r = record(xs,ts,ys)
  T.trial(chk,m,f,S.Exact{},r,S.widen32(L.column(r,L.row(r,11n,S.word(l)),8n)),S.word(d))

def initial(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+l: Nat,
            +on: V.Yes(Nat.is_lt(l,S.rows(ys))),+in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,l),2n),S.rows(xs))),
            sel: Sound(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,l),2n)),8n)),ih: reach(chk,m,n,f,xs,ts,ys,d)) ->
  {value(chk,m,f,xs,ts,ys,d,l) == S.bit(T.number(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,l),2n)),8n))) : S.Value}:
  +r = record(xs,ts,ys)
  +s = S.row_at(ys,l)
  +j = S.cell(s,2n)
  +w = S.cell(S.row_at(xs,j),8n)
  +want = S.bit(T.number(n,xs,ts,ys,L.link(S.row_at(xs,j),8n)))
  %Equal.sym(Bool,Nat.is_lt(l,S.rows(ys)),True{},on) :
    {T.trial(chk,m,f,S.Exact{},r,S.widen32(L.column(r,S.within(_,S.Good{S.Row{s}}),8n)),S.word(d)) == want : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},in) :
    {T.trial(chk,m,f,S.Exact{},r,S.widen32(S.within(_,S.word(w))),S.word(d)) == want : S.Value}
  ih(S.link(True{},w),sel)

# The answer at a linked row, for the kinds of node that ask for it.
def linked(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,+h: List<&2,Nat>,
           +c: Nat,+gate: Bool,on: V.Yes(gate),ok: V.Yes(along(n,xs,ts,ys,i,h,gate,child(c),True{})),ih: reach(chk,m,n,f,xs,ts,ys,d)) ->
  Answer(chk,m,n,f,xs,ts,ys,d,L.link(h,c)):
  ih(L.link(h,c),R.operand(n,routes(),record(xs,ts,ys),xs,i,h,c,{==},gate,on,ok))

def left_first(+a: Bool,+b: Bool,ok: V.Yes(a)) -> V.Yes(Bool.or(a,b)):
  match a:
    case True{}: {==}
    case False{}: Empty.absurd(V.Yes(b),V.never(ok))

def arithmetic(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,+h: List<&2,Nat>,
               +w: S.Value,+lit: Bool,whole: {w == S.bit(lit) : S.Value},+on: V.Yes(kind(h,19n)),
               +pl: V.Yes(along(n,xs,ts,ys,i,h,Bool.or(kind(h,18n),kind(h,19n)),child(7n),True{})),
               +pr: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),child(8n),True{})),
               +pt: V.Yes(along(n,xs,ts,ys,i,h,Bool.or(kind(h,17n),kind(h,19n)),typing(),False{})),
               +ta: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(7n),False{})),
               +tb: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(8n),False{})),
               ia: reach(chk,m,n,f,xs,ts,ys,d),ib: reach(chk,m,n,f,xs,ts,ys,d)) ->
  {T.arithmetics(S.Exact{},record(xs,ts,ys),S.Good{S.Row{h}},T.asks(chk,S.Exact{},record(xs,ts,ys),S.Good{S.Row{h}}),
     T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(L.link(h,7n)),S.word(d)),T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(L.link(h,8n)),S.word(d)),w) ==
   S.bit(T.operands(xs,ts,h,T.number(n,xs,ts,ys,L.link(h,7n)),T.number(n,xs,ts,ys,L.link(h,8n)),lit)) : S.Value}:
  +p : S.Policy = S.Exact{}
  +r = record(xs,ts,ys)
  +v : S.Value = S.Good{S.Row{h}}
  +o = F.on_types(chk)
  +a = T.number(n,xs,ts,ys,L.link(h,7n))
  +b = T.number(n,xs,ts,ys,L.link(h,8n))
  +x = T.trial(chk,m,f,p,r,S.word(L.link(h,7n)),S.word(d))
  +y = T.trial(chk,m,f,p,r,S.word(L.link(h,8n)),S.word(d))
  +t = T.typed(ts,h)
  +tl = T.typed(ts,S.row_at(xs,L.link(h,7n)))
  +tr = T.typed(ts,S.row_at(xs,L.link(h,8n)))
  +ql = F.asked(o,p,r,S.widen32(T.kind_of(r,S.word(L.link(h,7n)))))
  +qr = F.asked(o,p,r,S.widen32(T.kind_of(r,S.word(L.link(h,8n)))))
  +want = S.bit(T.operands(xs,ts,h,a,b,lit))
  %Equal.sym(S.Value,F.asked(o,p,r,S.word(L.link(h,10n))),S.word(t),own_type(o,n,xs,ts,ys,i,h,R.lifted(kind(h,17n),kind(h,19n),on),pt)) :
    {T.arithmetics(p,r,v,T.Asked{_,ql,qr},x,y,w) == want : S.Value}
  %Equal.sym(S.Value,ql,S.word(tl),operand_type(o,n,xs,ts,ys,i,h,7n,on,ta)) : {T.arithmetics(p,r,v,T.Asked{S.word(t),_,qr},x,y,w) == want : S.Value}
  %Equal.sym(S.Value,qr,S.word(tr),operand_type(o,n,xs,ts,ys,i,h,8n,on,tb)) : {T.arithmetics(p,r,v,T.Asked{S.word(t),S.word(tl),_},x,y,w) == want : S.Value}
  computed(r,v,t,tl,tr,S.cell(S.row_at(xs,L.link(h,7n)),10n),S.cell(S.row_at(xs,L.link(h,8n)),10n),x,y,w,a,b,lit,
    kinded(n,xs,ts,ys,i,h,7n,on,ta),kinded(n,xs,ts,ys,i,h,8n,on,tb),
    linked(chk,m,n,f,xs,ts,ys,d,i,h,7n,Bool.or(kind(h,18n),kind(h,19n)),R.lifted(kind(h,18n),kind(h,19n),on),pl,ia),
    linked(chk,m,n,f,xs,ts,ys,d,i,h,8n,kind(h,19n),on,pr,ib),whole)

# The last four kinds of node.
def remaining(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,+h: List<&2,Nat>,
              +w: S.Value,+lit: Bool,whole: {w == S.bit(lit) : S.Value},
              +pl: V.Yes(along(n,xs,ts,ys,i,h,Bool.or(kind(h,18n),kind(h,19n)),child(7n),True{})),
              +pr: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),child(8n),True{})),
              +pt: V.Yes(along(n,xs,ts,ys,i,h,Bool.or(kind(h,17n),kind(h,19n)),typing(),False{})),
              +pb: V.Yes(along(n,xs,ts,ys,i,h,kind(h,11n),child(5n),True{})),
              +py: V.Yes(along(n,xs,ts,ys,i,h,kind(h,27n),child(8n),True{})),
              +pz: V.Yes(along(n,xs,ts,ys,i,h,kind(h,27n),child(9n),True{})),
              +ta: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(7n),False{})),
              +tb: V.Yes(along(n,xs,ts,ys,i,h,kind(h,19n),operand(8n),False{})),
              ia: reach(chk,m,n,f,xs,ts,ys,d),ib: reach(chk,m,n,f,xs,ts,ys,d),ic: reach(chk,m,n,f,xs,ts,ys,d),
              id: reach(chk,m,n,f,xs,ts,ys,d),ie: reach(chk,m,n,f,xs,ts,ys,d),ig: reach(chk,m,n,f,xs,ts,ys,d)) ->
  {T.rest(S.Exact{},record(xs,ts,ys),S.Good{S.Row{h}},T.asks(chk,S.Exact{},record(xs,ts,ys),S.Good{S.Row{h}}),
     T.Of{T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(L.link(h,5n)),S.word(d)),T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(L.link(h,8n)),S.word(d)),
       T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(L.link(h,9n)),S.word(d)),T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(L.link(h,7n)),S.word(d)),
       T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(L.link(h,7n)),S.word(d)),T.trial(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(L.link(h,8n)),S.word(d)),w}) ==
   S.bit(T.other(xs,ts,h,T.number(n,xs,ts,ys,L.link(h,7n)),T.number(n,xs,ts,ys,L.link(h,8n)),T.number(n,xs,ts,ys,L.link(h,9n)),
     T.number(n,xs,ts,ys,L.link(h,5n)),lit)) : S.Value}:
  +p : S.Policy = S.Exact{}
  +r = record(xs,ts,ys)
  +v : S.Value = S.Good{S.Row{h}}
  +op = S.cell(h,0n)
  +o = F.on_types(chk)
  +a = T.number(n,xs,ts,ys,L.link(h,7n))
  +b = T.number(n,xs,ts,ys,L.link(h,8n))
  +c = T.number(n,xs,ts,ys,L.link(h,9n))
  +e = T.number(n,xs,ts,ys,L.link(h,5n))
  +x = T.trial(chk,m,f,p,r,S.word(L.link(h,7n)),S.word(d))
  +y = T.trial(chk,m,f,p,r,S.word(L.link(h,8n)),S.word(d))
  +z = T.trial(chk,m,f,p,r,S.word(L.link(h,9n)),S.word(d))
  +u = T.trial(chk,m,f,p,r,S.word(L.link(h,5n)),S.word(d))
  +ga = Bool.and(kind(h,11n),T.tail(h))
  +gb = Bool.and(kind(h,27n),Bool.not(L.negative(L.link(h,9n))))
  +gc = Bool.and(kind(h,18n),Nat.is_eq(op,22n))
  +gd = Bool.and(kind(h,19n),T.arithmetic(op))
  +sum = T.arithmetics(p,r,v,T.asks(chk,p,r,v),x,y,w)
  +uw = T.operands(xs,ts,h,a,b,lit)
  +numeric = T.numeric_op(p,S.word(op))
  settled(both(S.bit(kind(h,11n)),S.bit(T.tail(h))),both(S.bit(kind(h,27n)),S.binary(S.SignedGe32{},p,S.word(S.cell(h,9n)),S.word(0n))),
    both(S.bit(kind(h,18n)),S.bit(Nat.is_eq(op,22n))),both(S.bit(kind(h,19n)),numeric),u,y,z,x,sum,
    S.bit(T.other(xs,ts,h,a,b,c,e,lit)),ga,gb,gc,gd,
    joint(kind(h,11n),T.tail(h)),second(kind(h,27n),S.binary(S.SignedGe32{},p,S.word(S.cell(h,9n)),S.word(0n)),Bool.not(L.negative(L.link(h,9n))),present(S.cell(h,9n))),
    joint(kind(h,18n),Nat.is_eq(op,22n)),
    second(kind(h,19n),numeric,T.arithmetic(op),operators(Nat.is_eq(op,21n),Nat.is_eq(op,22n),Nat.is_eq(op,23n),Nat.is_eq(op,24n),Nat.is_eq(op,25n))),
    ladder(ga,gb,gc,gd,u,y,z,x,sum,e,b,c,a,uw,
      on => linked(chk,m,n,f,xs,ts,ys,d,i,h,5n,kind(h,11n),V.first(kind(h,11n),T.tail(h),on),pb,ia),
      on => linked(chk,m,n,f,xs,ts,ys,d,i,h,8n,kind(h,27n),V.first(kind(h,27n),Bool.not(L.negative(L.link(h,9n))),on),py,ib),
      on => linked(chk,m,n,f,xs,ts,ys,d,i,h,9n,kind(h,27n),V.first(kind(h,27n),Bool.not(L.negative(L.link(h,9n))),on),pz,ic),
      on => linked(chk,m,n,f,xs,ts,ys,d,i,h,7n,Bool.or(kind(h,18n),kind(h,19n)),
        left_first(kind(h,18n),kind(h,19n),V.first(kind(h,18n),Nat.is_eq(op,22n),on)),pl,id),
      +on => arithmetic(chk,m,n,f,xs,ts,ys,d,i,h,w,lit,whole,V.first(kind(h,19n),T.arithmetic(op),on),pl,pr,pt,ta,tb,ie,ig)))

def Row(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat) -> Type:
  {T.part(chk,m,f,S.Exact{},record(xs,ts,ys),S.word(i),S.word(d),L.row(record(xs,ts,ys),4n,S.word(i))) ==
   S.bit(T.answer(xs,ts,ys,S.row_at(xs,i),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),7n)),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),8n)),
     T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),9n)),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),5n)),
     T.number(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(S.row_at(xs,i),11n)),2n)),8n)),L.literal(n,xs,ys,i))) : S.Value}

# A row that is in range, given the answers at its links.
def selected(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
             +inside: V.Yes(Nat.is_lt(i,S.rows(xs))),
             whole: {L.trial(F.on_types(chk),m,S.Exact{},record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(L.literal(n,xs,ys,i)) : S.Value},
             +pl: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),Bool.or(kind(S.row_at(xs,i),18n),kind(S.row_at(xs,i),19n)),child(7n),True{})),
             +pr: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),kind(S.row_at(xs,i),19n),child(8n),True{})),
             +pn: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),kind(S.row_at(xs,i),17n),L.names(),True{})),
             +pt: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),Bool.or(kind(S.row_at(xs,i),17n),kind(S.row_at(xs,i),19n)),typing(),False{})),
             +pb: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),kind(S.row_at(xs,i),11n),child(5n),True{})),
             +py: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),kind(S.row_at(xs,i),27n),child(8n),True{})),
             +pz: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),kind(S.row_at(xs,i),27n),child(9n),True{})),
             +ta: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),kind(S.row_at(xs,i),19n),operand(7n),False{})),
             +tb: V.Yes(along(n,xs,ts,ys,i,S.row_at(xs,i),kind(S.row_at(xs,i),19n),operand(8n),False{})),
             ia: reach(chk,m,n,f,xs,ts,ys,d),ib: reach(chk,m,n,f,xs,ts,ys,d),ic: reach(chk,m,n,f,xs,ts,ys,d),id: reach(chk,m,n,f,xs,ts,ys,d),
             ie: reach(chk,m,n,f,xs,ts,ys,d),ig: reach(chk,m,n,f,xs,ts,ys,d),ih: reach(chk,m,n,f,xs,ts,ys,d)) -> Row(chk,m,n,f,xs,ts,ys,d,i):
  +p : S.Policy = S.Exact{}
  +r = record(xs,ts,ys)
  +h = S.row_at(xs,i)
  +v : S.Value = S.Good{S.Row{h}}
  +l = L.link(h,11n)
  +o = F.on_types(chk)
  +w = L.trial(o,m,p,r,S.word(i),S.word(d))
  +lit = L.literal(n,xs,ys,i)
  +a = T.number(n,xs,ts,ys,L.link(h,7n))
  +b = T.number(n,xs,ts,ys,L.link(h,8n))
  +q = T.number(n,xs,ts,ys,L.link(h,9n))
  +e = T.number(n,xs,ts,ys,L.link(h,5n))
  +c = T.number(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,l),2n)),8n))
  +x = T.trial(chk,m,f,p,r,S.word(L.link(h,7n)),S.word(d))
  +y = T.trial(chk,m,f,p,r,S.word(L.link(h,8n)),S.word(d))
  +z = T.trial(chk,m,f,p,r,S.word(L.link(h,9n)),S.word(d))
  +u = T.trial(chk,m,f,p,r,S.word(L.link(h,5n)),S.word(d))
  +other = T.rest(p,r,v,T.asks(chk,p,r,v),T.Of{u,y,z,x,x,y,w})
  +own = F.asked(o,p,r,S.word(L.link(h,10n)))
  +name = T.named(p,r,L.row(r,11n,S.word(l)),value(chk,m,f,xs,ts,ys,d,l),other)
  +want = S.bit(T.answer(xs,ts,ys,h,a,b,q,e,c,lit))
  +rest = T.other(xs,ts,h,a,b,q,e,lit)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
    {T.part(chk,m,f,p,r,S.word(i),S.word(d),S.within(_,v)) == want : S.Value}
  FR.numbers(kind(h,13n),kind(h,12n),
    S.choose(both(both(S.bit(kind(h,17n)),S.bit(Cmp.is_ge(Z.compare32(S.cell(h,11n),0n)))),F.float(p,own)),name,other),
    Bool.pick(Bool,Bool.and(Bool.and(Bool.and(kind(h,17n),Bool.not(L.negative(l))),Sc.floating(T.typed(ts,h))),F.variable(xs,S.row_at(ys,l))),c,rest),
    named(n,kind(h,17n),xs,ts,ys,h,own,value(chk,m,f,xs,ts,ys,d,l),c,other,rest,
      on => own_type(o,n,xs,ts,ys,i,h,left_first(kind(h,17n),kind(h,19n),on),pt),
      on => V.taken(True{},n,routes(),r,L.names(),True{},S.Found{i,h},kind(h,17n),on,pn),
      on => low => in => sel => initial(chk,m,n,f,xs,ts,ys,d,l,on,in,sel,ih),
      remaining(chk,m,n,f,xs,ts,ys,d,i,h,w,lit,whole,pl,pr,pt,pb,py,pz,ta,tb,ia,ib,ic,id,ie,ig)))

def split(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          +inside: V.Yes(Nat.is_lt(i,S.rows(xs))),
          whole: {L.trial(F.on_types(chk),m,S.Exact{},record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(L.literal(n,xs,ys,i)) : S.Value},
          rows: Rows(n,xs,ts,ys,i,S.row_at(xs,i)),
          ia: reach(chk,m,n,f,xs,ts,ys,d),ib: reach(chk,m,n,f,xs,ts,ys,d),ic: reach(chk,m,n,f,xs,ts,ys,d),id: reach(chk,m,n,f,xs,ts,ys,d),
          ie: reach(chk,m,n,f,xs,ts,ys,d),ig: reach(chk,m,n,f,xs,ts,ys,d),ih: reach(chk,m,n,f,xs,ts,ys,d)) -> Row(chk,m,n,f,xs,ts,ys,d,i):
  match rows:
    case (pl,pr,pn,pt,pb,py,pz,ta,tb):
      selected(chk,m,n,f,xs,ts,ys,d,i,inside,whole,pl,pr,pn,pt,pb,py,pz,ta,tb,ia,ib,ic,id,ie,ig,ih)

def entered(+chk: F.Checks,+m: Nat,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
            +no: {L.negative(i) == False{} : Bool},+sel: Sound(1n+n,xs,ts,ys,i),
            whole: {L.trial(F.on_types(chk),m,S.Exact{},record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(L.literal(n,xs,ys,i)) : S.Value},
            ia: reach(chk,m,n,f,xs,ts,ys,d),ib: reach(chk,m,n,f,xs,ts,ys,d),ic: reach(chk,m,n,f,xs,ts,ys,d),id: reach(chk,m,n,f,xs,ts,ys,d),
            ie: reach(chk,m,n,f,xs,ts,ys,d),ig: reach(chk,m,n,f,xs,ts,ys,d),ih: reach(chk,m,n,f,xs,ts,ys,d)) -> Row(chk,m,n,f,xs,ts,ys,d,i):
  +r = record(xs,ts,ys)
  +h = S.row_at(xs,i)
  +in = Nat.is_lt(i,S.rows(xs))
  +inside = R.beyond(L.negative(i),in,V.arrived(True{},1n+n,routes(),r,L.negative(i),in,i,h,sel),no)
  split(chk,m,n,f,xs,ts,ys,d,i,inside,whole,parts(n,xs,ts,ys,i,h,V.present(True{},1n+n,routes(),r,L.negative(i),in,i,h,no,inside,sel)),
    ia,ib,ic,id,ie,ig,ih)

# No calls are left, and the depth is past the limit.
def beyond_limit(+chk: F.Checks,+m: Nat,+x: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,over: V.Yes(R.past(d)),
                 met: {L.requires(routes(),record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(True{}) : S.Value}) ->
  Answer(chk,m,0n,1n+x,xs,ts,ys,d,i):
  +r = record(xs,ts,ys)
  +v = T.part(chk,m,x,S.Exact{},r,S.word(i),L.next(S.word(d),S.Exact{}),L.row(r,4n,S.word(i)))
  R.guarded(F.on_calls(chk),L.requires(routes(),r,S.word(i),S.word(d)),L.stops(S.Exact{},S.word(i),S.word(d),S.bit(True{}),v),S.bit(False{}),met,
    R.stopped(L.negative(i),R.past(d),v,over))

def again(+chk: F.Checks,+m: Nat,+k: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          met: {L.requires(routes(),record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(True{}) : S.Value},
          +fit: V.Yes(Nat.is_lt(d,65n)),+sel: Sound(1n+k,xs,ts,ys,i),
          +whole: {L.trial(F.on_types(chk),m,S.Exact{},record(xs,ts,ys),S.word(i),S.word(1n+d)) == S.bit(L.literal(k,xs,ys,i)) : S.Value},
          ia: reach(chk,m,k,f,xs,ts,ys,1n+d),ib: reach(chk,m,k,f,xs,ts,ys,1n+d),ic: reach(chk,m,k,f,xs,ts,ys,1n+d),id: reach(chk,m,k,f,xs,ts,ys,1n+d),
          ie: reach(chk,m,k,f,xs,ts,ys,1n+d),ig: reach(chk,m,k,f,xs,ts,ys,1n+d),ih: reach(chk,m,k,f,xs,ts,ys,1n+d)) ->
  Answer(chk,m,1n+k,1n+f,xs,ts,ys,d,i):
  +r = record(xs,ts,ys)
  +h = S.row_at(xs,i)
  +e : Nat = 1n+d
  +over = S.choose(S.bit(L.negative(i)),S.bit(True{}),S.bit(R.past(d)))
  +want = S.bit(T.number(1n+k,xs,ts,ys,i))
  R.guarded(F.on_calls(chk),L.requires(routes(),r,S.word(i),S.word(d)),
    S.choose(over,S.bit(False{}),T.part(chk,m,f,S.Exact{},r,S.word(i),L.next(S.word(d),S.Exact{}),L.row(r,4n,S.word(i)))),want,met,
    %Equal.sym(S.Value,L.next(S.word(d),S.Exact{}),S.word(e),R.deeper(d,fit)) :
      {S.choose(over,S.bit(False{}),T.part(chk,m,f,S.Exact{},r,S.word(i),_,L.row(r,4n,S.word(i)))) == want : S.Value}
    R.gate(L.negative(i),R.past(d),T.part(chk,m,f,S.Exact{},r,S.word(i),S.word(e),L.row(r,4n,S.word(i))),
      T.answer(xs,ts,ys,h,T.number(k,xs,ts,ys,L.link(h,7n)),T.number(k,xs,ts,ys,L.link(h,8n)),T.number(k,xs,ts,ys,L.link(h,9n)),
        T.number(k,xs,ts,ys,L.link(h,5n)),T.number(k,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(h,11n)),2n)),8n)),L.literal(k,xs,ys,i)),
      R.shallower(d,fit),
      no => entered(chk,m,k,f,xs,ts,ys,e,i,no,sel,whole,ia,ib,ic,id,ie,ig,ih)))

def total(+chk: F.Checks,+m: Nat,+size: {66n == m : Nat},n: Nat,+x: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          room: {Nat.add(d,n) == 65n : Nat},+sel: Sound(n,xs,ts,ys,i)) ->
  Answer(chk,m,n,1n+Nat.add(n,x),xs,ts,ys,d,i):
  match n:
    case 0n:
      +room = room
      beyond_limit(chk,m,x,xs,ts,ys,d,i,R.limit(d,room),R.within(routes(),record(xs,ts,ys),xs,{==},0n,d,i,room,sel))
    case 1n+ +k:
      +room = room
      +more = R.longer(d,k,room)
      again(chk,m,k,1n+Nat.add(k,x),xs,ts,ys,d,i,R.within(routes(),record(xs,ts,ys),xs,{==},1n+k,d,i,room,sel),R.shallow(d,k,room),sel,
        whole(F.on_types(chk),m,size,k,xs,ts,ys,1n+d,i,more,sel),
        +j => +in => total(chk,m,size,k,x,xs,ts,ys,1n+d,j,more,in),+j => +in => total(chk,m,size,k,x,xs,ts,ys,1n+d,j,more,in),
        +j => +in => total(chk,m,size,k,x,xs,ts,ys,1n+d,j,more,in),+j => +in => total(chk,m,size,k,x,xs,ts,ys,1n+d,j,more,in),
        +j => +in => total(chk,m,size,k,x,xs,ts,ys,1n+d,j,more,in),+j => +in => total(chk,m,size,k,x,xs,ts,ys,1n+d,j,more,in),
        +j => +in => total(chk,m,size,k,x,xs,ts,ys,1n+d,j,more,in))

# The query starts with calls to spare, whatever the depth.
def within_limit(+chk: F.Checks,+m: Nat,+size: {66n == m : Nat},low: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
                 +f: Nat,left: {65n == f : Nat},+at: {Nat.is_lt(d,65n) == low : Bool},+on: {Cmp.is_ge(Z.compare(d,0n)) == True{} : Bool},
                 +sel: Sound(Nat.sub(65n,d),xs,ts,ys,i)) -> Answer(chk,m,Nat.sub(65n,d),1n+f,xs,ts,ys,d,i):
  match low:
    case True{}:
      +n = Nat.sub(65n,d)
      %R.refilled(d,f,at,left) : Answer(chk,m,n,1n+_,xs,ts,ys,d,i)
      total(chk,m,size,n,d,xs,ts,ys,d,i,R.filled(d,65n,R.later(d,at)),sel)
    case False{}:
      %Equal.sym(Nat,Nat.sub(65n,d),0n,R.spent(d,65n,at)) : Answer(chk,m,_,1n+f,xs,ts,ys,d,i)
      beyond_limit(chk,m,f,xs,ts,ys,d,i,R.exceeded(d,Z.high(63n,d),on,at),R.required(routes(),record(xs,ts,ys),xs,{==},d,i,on,sel))

def anywhere(+chk: F.Checks,+m: Nat,+size: {66n == m : Nat},+low: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
             n: Nat,+left: {66n == n : Nat},+at: {Nat.is_lt(d,65n) == low : Bool},+on: {Cmp.is_ge(Z.compare(d,0n)) == True{} : Bool},
             +sel: Sound(Nat.sub(65n,d),xs,ts,ys,i)) -> Answer(chk,m,Nat.sub(65n,d),n,xs,ts,ys,d,i):
  match n:
    case 0n: Empty.absurd(Answer(chk,m,Nat.sub(65n,d),0n,xs,ts,ys,d,i),R.no_calls(left))
    case 1n+ +f: within_limit(chk,m,size,low,xs,ts,ys,d,i,f,R.fewer(f,left),at,on,sel)
