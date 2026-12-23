import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./LinkedGuard.bend as J
import ./NumericResult.bend as NU
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./FloatTree.bend as F
import ./FloatTreeResult.bend as FR
import ./Visits.bend as V

# Whether a node is the name of a literal parameter.
def parameter(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  +r = S.row_at(xs,i)
  +l = L.link(r,11n)
  Bool.and(Bool.not(L.negative(i)),Bool.and(Bool.and(Nat.is_eq(L.link(r,2n),17n),Bool.not(L.negative(l))),
    Nat.is_ne(B.masked(64n,S.cell(S.row_at(ys,l),5n),256n),0n)))

def integral(+t: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(t,2n)),Cmp.is_le(Z.compare(t,9n)))

def floating(+t: Nat) -> Bool:
  Bool.or(Nat.is_eq(t,10n),Nat.is_eq(t,11n))

# A literal parameter, a node of integer type whose tree holds integer
# literals, or one of floating type whose tree holds numbers.
def scalar(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  +t = NU.result(ts,L.link(S.row_at(xs,i),10n))
  Bool.or(parameter(xs,ys,i),Bool.or(Bool.and(integral(t),L.literal(n,xs,ys,i)),Bool.and(floating(t),F.number(n,xs,ts,ys,i))))

# The same checks over source values.
def tests(+p: S.Policy,+r: S.Value,+i: S.Value,+v: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},p,i,S.word(0n)),S.bit(False{}),
    S.seq(v,L.both(p,L.both(p,L.equals(p,L.child(v,2n),17n),S.binary(S.SignedGe32{},p,S.member(v,11n),S.word(0n))),
      S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,S.apply(~S.column,S.member(r,11n),S.apply(~S.pair,L.child(v,11n),S.word(5n))),S.word(256n)),S.word(0n)))))

def look(+p: S.Policy,+r: S.Value,+i: S.Value,+v: S.Value) -> S.Value:
  S.seq(r,S.seq(i,tests(p,r,i,v)))

def named(+p: S.Policy,+r: S.Value,+i: S.Value) -> S.Value:
  look(p,r,i,L.row(r,4n,i))

# The entry condition of the first test: the node is in range, and so is
# the symbol of a name.
def cell(+r: S.Value,+i: S.Value,field: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,i,S.word(field)))

def held(+p: S.Policy,+r: S.Value,+i: S.Value) -> S.Value:
  L.either(p,S.binary(S.SignedLt{},p,i,S.word(0n)),L.both(p,S.binary(S.Lt{},p,i,S.length(S.member(r,4n))),
    L.either(p,S.invert(L.both(p,L.equals(p,S.widen32(cell(r,i,2n)),17n),S.binary(S.SignedGe32{},p,cell(r,i,11n),S.word(0n)))),
      S.binary(S.Lt{},p,S.widen32(cell(r,i,11n)),S.length(S.member(r,11n))))))

def viewed(+on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value) -> S.Value:
  S.seq(r,S.seq(i,L.guard(on,held(p,r,i),tests(p,r,i,L.row(r,4n,i)))))

def whole(+p: S.Policy,+t: S.Value) -> S.Value:
  S.seq(t,L.both(p,S.binary(S.SignedGe{},p,t,S.word(2n)),S.binary(S.SignedLe{},p,t,S.word(9n))))

def typed(r: S.Value,i: S.Value) -> S.Value:
  S.widen32(S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,i,S.word(10n))))

# What follows the first test, given the type and the two answers.
def decided(+p: S.Policy,+t: S.Value,tree: S.Value,number: S.Value) -> S.Value:
  S.seq(t,L.either(p,L.both(p,whole(p,t),tree),L.both(p,F.float(p,t),number)))

def value(+on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value,tree: S.Value,number: S.Value) -> S.Value:
  S.choose(viewed(on,p,r,i),S.bit(True{}),decided(p,F.asked(on,p,r,typed(r,i)),tree,number))

def decides(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+x: Bool,+y: Bool) ->
  {L.either(S.Exact{},L.both(S.Exact{},S.choose(S.bit(a),S.bit(b),S.bit(False{})),S.bit(x)),
     L.both(S.Exact{},S.choose(S.bit(c),S.bit(True{}),S.bit(d)),S.bit(y))) ==
   S.bit(Bool.or(Bool.and(Bool.and(a,b),x),Bool.and(Bool.or(c,d),y))) : S.Value}:
  match a b c d x:
    case True{} True{} True{} _ True{}: {==}
    case True{} True{} True{} _ False{}: {==}
    case True{} True{} False{} True{} True{}: {==}
    case True{} True{} False{} True{} False{}: {==}
    case True{} True{} False{} False{} True{}: {==}
    case True{} True{} False{} False{} False{}: {==}
    case True{} False{} True{} _ True{}: {==}
    case True{} False{} True{} _ False{}: {==}
    case True{} False{} False{} True{} True{}: {==}
    case True{} False{} False{} True{} False{}: {==}
    case True{} False{} False{} False{} True{}: {==}
    case True{} False{} False{} False{} False{}: {==}
    case False{} _ True{} _ True{}: {==}
    case False{} _ True{} _ False{}: {==}
    case False{} _ False{} True{} True{}: {==}
    case False{} _ False{} True{} False{}: {==}
    case False{} _ False{} False{} True{}: {==}
    case False{} _ False{} False{} False{}: {==}

def begun(+a: Bool,+v: S.Value,+b: Bool,ok: {v == S.bit(b) : S.Value}) ->
  {S.choose(S.bit(a),S.bit(True{}),v) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: ok

def decision(+t: Nat,+x: Bool,+y: Bool) ->
  {decided(S.Exact{},S.word(t),S.bit(x),S.bit(y)) == S.bit(Bool.or(Bool.and(integral(t),x),Bool.and(floating(t),y))) : S.Value}:
  decides(Cmp.is_ge(Z.compare(t,2n)),Cmp.is_le(Z.compare(t,9n)),Nat.is_eq(t,10n),Nat.is_eq(t,11n),x,y)

# A record with a table of types follows the same integer literals.
def Held(steps: List<&2,S.Step>,+r: S.Value,+q: S.Value) -> Type:
  match steps:
    case Nil{}: Unit
    case S.Step{f,_,_} <> more: {S.member(r,f) == S.member(q,f) : S.Value} & Held(more,r,q)
    case S.Need{f,_,_} <> more: {S.member(r,f) == S.member(q,f) : S.Value} & Held(more,r,q)

def travels(steps: List<&2,S.Step>,+r: S.Value,+q: S.Value,+ret: Bool,at: S.Place,held: Held(steps,r,q)) ->
  {S.travel(steps,r,ret,at) == S.travel(steps,q,ret,at) : S.Place}:
  match steps at:
    case Nil{} S.Ended{}: {==}
    case Nil{} S.Missing{}: {==}
    case Nil{} S.Found{_,_}: {==}
    case S.Step{_,_,_} <> _ S.Ended{}: {==}
    case S.Step{_,_,_} <> _ S.Missing{}: {==}
    case S.Step{+f,+c,+w} <> +more S.Found{+i,+row}:
      (eq,rest) = held
      +l = S.link(w,S.cell(row,c))
      %eq : {S.travel(more,r,ret,S.enter(S.member(r,f),l)) == S.travel(more,q,ret,S.enter(_,l)) : S.Place}
      travels(more,r,q,ret,S.enter(S.member(r,f),l),rest)
    case S.Need{_,_,_} <> _ S.Ended{}: {==}
    case S.Need{_,_,_} <> _ S.Missing{}: {==}
    case S.Need{+f,+c,+w} <> +more S.Found{+i,+row}:
      (eq,rest) = held
      +l = S.link(w,S.cell(row,c))
      %eq : {S.travel(more,r,ret,S.needed(S.enter(S.member(r,f),l))) == S.travel(more,q,ret,S.needed(S.enter(_,l))) : S.Place}
      travels(more,r,q,ret,S.needed(S.enter(S.member(r,f),l)),rest)

def departs(gate: Bool,+steps: List<&2,S.Step>,+r: S.Value,+q: S.Value,+at: S.Place,held: Held(steps,r,q)) ->
  {S.depart(gate,steps,r,True{},at) == S.depart(gate,steps,q,True{},at) : S.Place}:
  match gate:
    case True{}: travels(steps,r,q,True{},at,held)
    case False{}: {==}

def join(+a: Bool,+b: Bool,x: V.Yes(a),y: V.Yes(b)) -> V.Yes(Bool.and(a,b)):
  %Equal.sym(Bool,a,True{},x) : V.Yes(Bool.and(_,b))
  y

def Fewer(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  @+at: S.Place -> @ok: V.Sound(True{},n,FR.routes(),FR.record(xs,ts,ys),at) -> V.Sound(True{},n,LR.routes(),LR.record(xs,ys),at)

def shift(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+gate: Bool,+steps: List<&2,S.Step>,+at: S.Place,
          held: Held(steps,FR.record(xs,ts,ys),LR.record(xs,ys)),ih: Fewer(n,xs,ts,ys),
          ok: V.Sound(True{},n,FR.routes(),FR.record(xs,ts,ys),S.depart(gate,steps,FR.record(xs,ts,ys),True{},at))) ->
  V.Sound(True{},n,LR.routes(),LR.record(xs,ys),S.depart(gate,steps,LR.record(xs,ys),True{},at)):
  +r = FR.record(xs,ts,ys)
  %departs(gate,steps,r,LR.record(xs,ys),at,held) : V.Sound(True{},n,LR.routes(),LR.record(xs,ys),_)
  ih(S.depart(gate,steps,r,True{},at),ok)

def fewer_at(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
             parts: V.Yes(FR.left_of(k,xs,ts,ys,i,h)) & V.Yes(FR.right_of(k,xs,ts,ys,i,h)) & V.Yes(FR.name_of(k,xs,ts,ys,i,h)) & V.Yes(FR.type_of(k,xs,ts,ys,i,h)),
             ia: Fewer(k,xs,ts,ys),ib: Fewer(k,xs,ts,ys),ic: Fewer(k,xs,ts,ys)) ->
  V.Sound(True{},1n+k,LR.routes(),LR.record(xs,ys),S.Found{i,h}):
  (a,b,c,_) = parts
  +q = LR.record(xs,ys)
  +kind = L.link(h,2n)
  +here : S.Place = S.Found{i,h}
  +g : Bool = Bool.or(Nat.is_eq(kind,18n),Nat.is_eq(kind,19n))
  join(LR.left_of(k,xs,ys,i,h),Bool.and(LR.right_of(k,xs,ys,i,h),Bool.and(LR.name_of(k,xs,ys,i,h),True{})),
    shift(k,xs,ts,ys,g,[S.Step{4n,7n,True{}}],here,({==},Unit{}),ia,a),
    join(LR.right_of(k,xs,ys,i,h),Bool.and(LR.name_of(k,xs,ys,i,h),True{}),
      shift(k,xs,ts,ys,Nat.is_eq(kind,19n),[S.Step{4n,8n,True{}}],here,({==},Unit{}),ib,b),
      join(LR.name_of(k,xs,ys,i,h),True{},
        shift(k,xs,ts,ys,Nat.is_eq(kind,17n),LR.names(),here,({==},({==},({==},Unit{}))),ic,c),{==})))

def fewer(n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: S.Place,
          +ok: V.Sound(True{},n,FR.routes(),FR.record(xs,ts,ys),at)) -> V.Sound(True{},n,LR.routes(),LR.record(xs,ys),at):
  match n at:
    case 0n S.Ended{}: {==}
    case 1n+_ S.Ended{}: {==}
    case 0n S.Missing{}: ok
    case 1n+_ S.Missing{}: ok
    case 0n S.Found{_,_}: {==}
    case 1n+ +k S.Found{+i,+h}:
      fewer_at(k,xs,ts,ys,i,h,FR.parts(k,xs,ts,ys,i,h,ok),+at => ok => fewer(k,xs,ts,ys,at,ok),
        +at => ok => fewer(k,xs,ts,ys,at,ok),+at => ok => fewer(k,xs,ts,ys,at,ok))

# The integer rules visit the same rows of either record.
def Alike(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  @+at: S.Place -> {S.walked(True{},n,LR.routes(),LR.routes(),FR.record(xs,ts,ys),at) == S.walked(True{},n,LR.routes(),LR.routes(),LR.record(xs,ys),at) : Bool}

def visits(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+gate: Bool,+steps: List<&2,S.Step>,+at: S.Place) -> Bool:
  S.walked(True{},n,LR.routes(),LR.routes(),FR.record(xs,ts,ys),S.depart(gate,steps,FR.record(xs,ts,ys),True{},at))

def seen(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+gate: Bool,+steps: List<&2,S.Step>,+at: S.Place) -> Bool:
  S.walked(True{},n,LR.routes(),LR.routes(),LR.record(xs,ys),S.depart(gate,steps,LR.record(xs,ys),True{},at))

def route(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+gate: Bool,+steps: List<&2,S.Step>,+at: S.Place,
          held: Held(steps,FR.record(xs,ts,ys),LR.record(xs,ys)),ih: Alike(n,xs,ts,ys)) ->
  {visits(n,xs,ts,ys,gate,steps,at) == seen(n,xs,ys,gate,steps,at) : Bool}:
  +r = FR.record(xs,ts,ys)
  %departs(gate,steps,r,LR.record(xs,ys),at,held) :
    {visits(n,xs,ts,ys,gate,steps,at) == S.walked(True{},n,LR.routes(),LR.routes(),LR.record(xs,ys),_) : Bool}
  ih(S.depart(gate,steps,r,True{},at))

def alike_at(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,ia: Alike(k,xs,ts,ys),ib: Alike(k,xs,ts,ys),ic: Alike(k,xs,ts,ys)) ->
  {S.walked(True{},1n+k,LR.routes(),LR.routes(),FR.record(xs,ts,ys),S.Found{i,h}) ==
   S.walked(True{},1n+k,LR.routes(),LR.routes(),LR.record(xs,ys),S.Found{i,h}) : Bool}:
  +kind = L.link(h,2n)
  +here : S.Place = S.Found{i,h}
  +g : Bool = Bool.or(Nat.is_eq(kind,18n),Nat.is_eq(kind,19n))
  +e : Bool = Nat.is_eq(kind,19n)
  +f : Bool = Nat.is_eq(kind,17n)
  +a : List<&2,S.Step> = [S.Step{4n,7n,True{}}]
  +b : List<&2,S.Step> = [S.Step{4n,8n,True{}}]
  +c = LR.names()
  +whole = S.walked(True{},1n+k,LR.routes(),LR.routes(),FR.record(xs,ts,ys),here)
  %route(k,xs,ts,ys,g,a,here,({==},Unit{}),ia) :
    {whole == Bool.and(_,Bool.and(seen(k,xs,ys,e,b,here),Bool.and(seen(k,xs,ys,f,c,here),True{}))) : Bool}
  %route(k,xs,ts,ys,e,b,here,({==},Unit{}),ib) :
    {whole == Bool.and(visits(k,xs,ts,ys,g,a,here),Bool.and(_,Bool.and(seen(k,xs,ys,f,c,here),True{}))) : Bool}
  %route(k,xs,ts,ys,f,c,here,({==},({==},({==},Unit{}))),ic) :
    {whole == Bool.and(visits(k,xs,ts,ys,g,a,here),Bool.and(visits(k,xs,ts,ys,e,b,here),Bool.and(_,True{}))) : Bool}
  {==}

def alike(n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: S.Place) ->
  {S.walked(True{},n,LR.routes(),LR.routes(),FR.record(xs,ts,ys),at) == S.walked(True{},n,LR.routes(),LR.routes(),LR.record(xs,ys),at) : Bool}:
  match n at:
    case 0n S.Ended{}: {==}
    case 1n+_ S.Ended{}: {==}
    case 0n S.Missing{}: {==}
    case 1n+_ S.Missing{}: {==}
    case 0n S.Found{_,_}: {==}
    case 1n+ +k S.Found{+i,+h}:
      alike_at(k,xs,ts,ys,i,h,+at => alike(k,xs,ts,ys,at),+at => alike(k,xs,ts,ys,at),+at => alike(k,xs,ts,ys,at))

def reached_at(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: Nat) ->
  {S.reaches(FR.record(xs,ts,ys),4n,LR.routes(),64n,S.word(i),S.word(a)) == S.reaches(LR.record(xs,ys),4n,LR.routes(),64n,S.word(i),S.word(a)) : S.Value}:
  +at = S.enter(S.table(xs),i)
  %alike(Nat.sub(65n,a),xs,ts,ys,at) :
    {S.bit(S.walked(True{},Nat.sub(65n,a),LR.routes(),LR.routes(),FR.record(xs,ts,ys),at)) == S.bit(_) : S.Value}
  {==}

def reached(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,d: S.Value) ->
  {S.reaches(FR.record(xs,ts,ys),4n,LR.routes(),64n,S.word(i),d) == S.reaches(LR.record(xs,ys),4n,LR.routes(),64n,S.word(i),d) : S.Value}:
  match d:
    case S.Fault{}: {==}
    case S.Good{S.Bit{_}}: {==}
    case S.Good{S.Word{+a}}: reached_at(xs,ts,ys,i,a)
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.Row{_}}: {==}
    case S.Good{S.PendingRow{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}

def reaches(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: S.Value,+d: S.Value) ->
  {S.reaches(FR.record(xs,ts,ys),4n,LR.routes(),64n,i,d) == S.reaches(LR.record(xs,ys),4n,LR.routes(),64n,i,d) : S.Value}:
  match i:
    case S.Fault{}: {==}
    case S.Good{S.Bit{_}}: {==}
    case S.Good{S.Word{+a}}: reached(xs,ts,ys,a,d)
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.Row{_}}: {==}
    case S.Good{S.PendingRow{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}

def allowed(on: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: S.Value,+d: S.Value,+v: S.Value) ->
  {L.guard(on,L.requires(LR.routes(),FR.record(xs,ts,ys),i,d),v) == L.guard(on,L.requires(LR.routes(),LR.record(xs,ys),i,d),v) : S.Value}:
  match on:
    case False{}: {==}
    case True{}:
      +q = LR.record(xs,ys)
      %reaches(xs,ts,ys,i,d) : {L.guard(True{},L.requires(LR.routes(),FR.record(xs,ts,ys),i,d),v) ==
        S.choose(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},d,S.word(0n)),_),v,S.Fault{}) : S.Value}
      {==}

def same(n: Nat,+on: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: S.Value,+d: S.Value) ->
  {L.trial(on,n,p,FR.record(xs,ts,ys),i,d) == L.trial(on,n,p,LR.record(xs,ys),i,d) : S.Value}:
  match n:
    case 0n:
      +r = FR.record(xs,ts,ys)
      %allowed(on,xs,ts,ys,i,d,S.Fault{}) : {L.trial(on,0n,p,r,i,d) == S.seq(r,S.seq(i,S.seq(d,_))) : S.Value}
      {==}
    case 1n+ +k:
      +r = FR.record(xs,ts,ys)
      +q = LR.record(xs,ys)
      +e = L.next(d,p)
      +v = L.row(q,4n,i)
      +s = L.row(q,11n,L.child(v,11n))
      +x = L.child(v,7n)
      +y = L.child(v,8n)
      +z = S.widen32(L.column(q,s,8n))
      %same(k,on,p,xs,ts,ys,x,e) : {L.trial(on,1n+k,p,r,i,d) == L.turned(on,p,q,i,d,_,L.trial(on,k,p,q,y,e),L.trial(on,k,p,q,z,e)) : S.Value}
      %same(k,on,p,xs,ts,ys,y,e) : {L.trial(on,1n+k,p,r,i,d) == L.turned(on,p,q,i,d,L.trial(on,k,p,r,x,e),_,L.trial(on,k,p,q,z,e)) : S.Value}
      %same(k,on,p,xs,ts,ys,z,e) : {L.trial(on,1n+k,p,r,i,d) == L.turned(on,p,q,i,d,L.trial(on,k,p,r,x,e),L.trial(on,k,p,r,y,e),_) : S.Value}
      %allowed(on,xs,ts,ys,i,d,L.stops(p,i,d,v,L.kinds(p,v,s,L.column(r,s,7n),L.trial(on,k,p,r,x,e),L.trial(on,k,p,r,y,e),L.trial(on,k,p,r,z,e)))) :
        {L.trial(on,1n+k,p,r,i,d) == S.seq(q,S.seq(i,S.seq(d,_))) : S.Value}
      {==}

def marked(+neg: Bool,+k: Bool,+low: Bool,+on: Bool,+x: Nat,
           ok: @no: {neg == False{} : Bool} -> @yes: V.Yes(k) -> @up: {low == False{} : Bool} -> V.Yes(on)) ->
  {S.choose(S.bit(neg),S.bit(False{}),L.both(S.Exact{},L.both(S.Exact{},S.bit(k),S.bit(Bool.not(low))),
     S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(on,S.word(x)),S.word(256n)),S.word(0n)))) ==
   S.bit(Bool.and(Bool.not(neg),Bool.and(Bool.and(k,Bool.not(low)),Nat.is_ne(B.masked(64n,x,256n),0n)))) : S.Value}:
  match neg k low:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}:
      %Equal.sym(Bool,on,True{},ok({==},{==},{==})) :
        {S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(_,S.word(x)),S.word(256n)),S.word(0n)) ==
         S.bit(Nat.is_ne(B.masked(64n,x,256n),0n)) : S.Value}
      {==}

def name_part(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
              parts: V.Yes(LR.left_of(n,xs,ys,i,h)) & V.Yes(LR.right_of(n,xs,ys,i,h)) & V.Yes(LR.name_of(n,xs,ys,i,h))) -> V.Yes(LR.name_of(n,xs,ys,i,h)):
  (_,_,c) = parts
  c

def owned(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+in: V.Yes(Nat.is_lt(i,S.rows(xs))),
          +sel: FR.Sound(1n+n,xs,ts,ys,i),+no: {L.negative(i) == False{} : Bool},+yes: V.Yes(Nat.is_eq(L.link(S.row_at(xs,i),2n),17n)),
          +up: {L.negative(L.link(S.row_at(xs,i),11n)) == False{} : Bool}) -> V.Yes(Nat.is_lt(L.link(S.row_at(xs,i),11n),S.rows(ys))):
  +r = LR.record(xs,ys)
  +h = S.row_at(xs,i)
  +l = L.link(h,11n)
  +ok = V.present(True{},1n+n,LR.routes(),r,L.negative(i),Nat.is_lt(i,S.rows(xs)),i,h,no,in,fewer(1n+n,xs,ts,ys,S.enter(S.table(xs),i),sel))
  LR.beyond(L.negative(l),Nat.is_lt(l,S.rows(ys)),LR.owner(n,LR.routes(),r,ys,h,
    V.taken(True{},n,LR.routes(),r,LR.names(),True{},S.Found{i,h},Nat.is_eq(L.link(h,2n),17n),yes,name_part(n,xs,ys,i,h,LR.parts(n,xs,ys,i,h,ok)))),up)

def asked(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+in: V.Yes(Nat.is_lt(i,S.rows(xs))),
          +sel: FR.Sound(1n+n,xs,ts,ys,i)) ->
  {named(S.Exact{},FR.record(xs,ts,ys),S.word(i)) == S.bit(parameter(xs,ys,i)) : S.Value}:
  +r = FR.record(xs,ts,ys)
  +h = S.row_at(xs,i)
  +l = L.link(h,11n)
  +x = S.cell(h,11n)
  +want = S.bit(parameter(xs,ys,i))
  +more = S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(Nat.is_lt(l,S.rows(ys)),S.word(S.cell(S.row_at(ys,l),5n))),S.word(256n)),S.word(0n))
  +kind = S.bit(Nat.is_eq(L.link(h,2n),17n))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},in) : {look(S.Exact{},r,S.word(i),S.within(_,S.Good{S.Row{h}})) == want : S.Value}
  %Equal.sym(Cmp,Z.compare32(x,0n),Z.compare(l,0n),J.zero(x)) :
    {S.choose(S.bit(L.negative(i)),S.bit(False{}),L.both(S.Exact{},L.both(S.Exact{},kind,S.bit(Cmp.is_ge(_))),more)) == want : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(l,0n)),Bool.not(L.negative(l)),LR.upward(Z.compare(l,0n))) :
    {S.choose(S.bit(L.negative(i)),S.bit(False{}),L.both(S.Exact{},L.both(S.Exact{},kind,S.bit(_)),more)) == want : S.Value}
  marked(L.negative(i),Nat.is_eq(L.link(h,2n),17n),L.negative(l),Nat.is_lt(l,S.rows(ys)),S.cell(S.row_at(ys,l),5n),
    no => yes => up => owned(n,xs,ts,ys,i,in,sel,no,yes,up))

def holds(+neg: Bool,+k: Bool,+low: Bool,+on: Bool,
          ok: @no: {neg == False{} : Bool} -> @yes: V.Yes(k) -> @up: {low == False{} : Bool} -> V.Yes(on)) ->
  {L.either(S.Exact{},S.bit(neg),L.either(S.Exact{},S.invert(L.both(S.Exact{},S.bit(k),S.bit(Bool.not(low)))),S.bit(on))) == S.bit(True{}) : S.Value}:
  match neg k low:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}:
      %Equal.sym(Bool,on,True{},ok({==},{==},{==})) : {S.bit(_) == S.bit(True{}) : S.Value}
      {==}

def holding(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+in: V.Yes(Nat.is_lt(i,S.rows(xs))),
            +sel: FR.Sound(1n+n,xs,ts,ys,i)) -> {held(S.Exact{},FR.record(xs,ts,ys),S.word(i)) == S.bit(True{}) : S.Value}:
  +h = S.row_at(xs,i)
  +l = L.link(h,11n)
  +x = S.cell(h,11n)
  +e : S.Policy = S.Exact{}
  +kind = S.bit(Nat.is_eq(L.link(h,2n),17n))
  +far = S.bit(Nat.is_lt(l,S.rows(ys)))
  +neg = S.bit(L.negative(i))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},in) :
    {L.either(e,neg,L.both(e,S.bit(_),L.either(e,S.invert(L.both(e,L.equals(e,S.widen32(S.within(_,S.word(S.cell(h,2n)))),17n),
        S.binary(S.SignedGe32{},e,S.within(_,S.word(x)),S.word(0n)))),
        S.binary(S.Lt{},e,S.widen32(S.within(_,S.word(x))),S.word(S.rows(ys)))))) == S.bit(True{}) : S.Value}
  %Equal.sym(Cmp,Z.compare32(x,0n),Z.compare(l,0n),J.zero(x)) :
    {L.either(e,neg,L.either(e,S.invert(L.both(e,kind,S.bit(Cmp.is_ge(_)))),far)) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(l,0n)),Bool.not(L.negative(l)),LR.upward(Z.compare(l,0n))) :
    {L.either(e,neg,L.either(e,S.invert(L.both(e,kind,S.bit(_))),far)) == S.bit(True{}) : S.Value}
  holds(L.negative(i),Nat.is_eq(L.link(h,2n),17n),L.negative(l),Nat.is_lt(l,S.rows(ys)),
    no => yes => up => owned(n,xs,ts,ys,i,in,sel,no,yes,up))

# The answer of the whole function, given the answers of the two trees.
def answered(+on: Bool,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+in: V.Yes(Nat.is_lt(i,S.rows(xs))),
             +sel: FR.Sound(1n+n,xs,ts,ys,i),+x: S.Value,+y: S.Value,+a: Bool,+b: Bool,
             +kind: {S.choose(S.bit(Cmp.is_le(Z.compare(L.link(S.row_at(xs,i),10n),11n))),S.bit(True{}),S.bit(Nat.is_lt(L.link(S.row_at(xs,i),10n),S.rows(ts)))) ==
                    S.bit(True{}) : S.Value},
             left: {x == S.bit(a) : S.Value},right: {y == S.bit(b) : S.Value}) ->
  {value(on,S.Exact{},FR.record(xs,ts,ys),S.word(i),x,y) ==
   S.bit(Bool.or(parameter(xs,ys,i),Bool.or(Bool.and(integral(NU.result(ts,L.link(S.row_at(xs,i),10n))),a),
     Bool.and(floating(NU.result(ts,L.link(S.row_at(xs,i),10n))),b)))) : S.Value}:
  +p : S.Policy = S.Exact{}
  +r = FR.record(xs,ts,ys)
  +id = L.link(S.row_at(xs,i),10n)
  +t = NU.result(ts,id)
  +flag = parameter(xs,ys,i)
  +rest = Bool.or(Bool.and(integral(t),a),Bool.and(floating(t),b))
  +want = S.bit(Bool.or(flag,rest))
  %Equal.sym(S.Value,viewed(on,p,r,S.word(i)),S.bit(flag),
    LR.guarded(on,held(p,r,S.word(i)),tests(p,r,S.word(i),L.row(r,4n,S.word(i))),S.bit(flag),holding(n,xs,ts,ys,i,in,sel),asked(n,xs,ts,ys,i,in,sel))) :
    {S.choose(_,S.bit(True{}),decided(p,F.asked(on,p,r,typed(r,S.word(i))),x,y)) == want : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},in) :
    {S.choose(S.bit(flag),S.bit(True{}),decided(p,F.asked(on,p,r,S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,i),10n))))),x,y)) == want : S.Value}
  %Equal.sym(S.Value,F.asked(on,p,r,S.word(id)),S.word(t),
    LR.guarded(on,F.known(p,r,S.word(id)),F.tests(p,S.word(id),L.row(r,5n,S.word(id)),F.search(p,r,S.word(id))),S.word(t),kind,NU.total(ts,id,kind))) :
    {S.choose(S.bit(flag),S.bit(True{}),decided(p,_,x,y)) == want : S.Value}
  %Equal.sym(S.Value,x,S.bit(a),left) : {S.choose(S.bit(flag),S.bit(True{}),decided(p,S.word(t),_,y)) == want : S.Value}
  %Equal.sym(S.Value,y,S.bit(b),right) : {S.choose(S.bit(flag),S.bit(True{}),decided(p,S.word(t),S.bit(a),_)) == want : S.Value}
  begun(flag,decided(p,S.word(t),S.bit(a),S.bit(b)),rest,decision(t,a,b))
