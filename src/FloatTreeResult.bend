import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./LinkedGuard.bend as J
import ./NumericResult.bend as NU
import ./LiteralTree.bend as L
import ./LiteralResult.bend as R
import ./FloatTree.bend as T
import ./Visits.bend as V

def record(xs: List<&2,List<&2,Nat>>,ts: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ts),S.put(11n,S.table(ys),S.blank())))

def routes() -> List<&2,S.Route>:
  T.routes()

def binary() -> List<&2,S.Route>:
  T.binary()

def naming() -> List<&2,S.Route>:
  T.naming()

def typing() -> List<&2,S.Route>:
  T.typing()

def Sound(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Data:
  V.Sound(True{},n,routes(),record(xs,ts,ys),S.enter(S.table(xs),i))

# A negative type id is below the built-in types.
def built_in(sign: Bool,+id: Nat,neg: V.Yes(Cmp.is_lt(Z.order(sign,False{},id,0n)))) -> V.Yes(Cmp.is_le(Z.order(sign,False{},id,11n))):
  match sign id:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+_: Empty.absurd(V.Yes(Cmp.is_le(Z.order(False{},False{},id,11n))),V.never(neg))

def allowed(+low: Bool,+neg: Bool,+inside: Bool,ok: V.Yes(Bool.or(neg,inside)),below: @on: V.Yes(neg) -> V.Yes(low)) ->
  {S.choose(S.bit(low),S.bit(True{}),S.bit(inside)) == S.bit(True{}) : S.Value}:
  match low neg inside:
    case True{} _ _: {==}
    case False{} _ True{}: {==}
    case False{} True{} False{}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},V.never(below({==})))
    case False{} False{} False{}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},V.never(ok))

def numeric(+on: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
            ok: V.Yes(S.optional_link(id,S.rows(ts)))) ->
  {T.asked(on,S.Exact{},record(xs,ts,ys),S.word(id)) == S.word(NU.result(ts,id)) : S.Value}:
  +r = record(xs,ts,ys)
  +fits : {T.known(S.Exact{},r,S.word(id)) == S.bit(True{}) : S.Value} =
    allowed(Cmp.is_le(Z.compare(id,11n)),L.negative(id),Nat.is_lt(id,S.rows(ts)),ok,on => built_in(Z.high(63n,id),id,on))
  R.guarded(on,T.known(S.Exact{},r,S.word(id)),T.numeric(S.Exact{},r,S.word(id)),S.word(NU.result(ts,id)),fits,NU.total(ts,id,fits))

def both(x: S.Value,y: S.Value) -> S.Value:
  L.both(S.Exact{},x,y)

# The remaining tests, given the answers of the operands they need.
def operated(+a: Bool,+b: Bool,+c: Bool,+x: S.Value,+y: S.Value,+u: Bool,+v: Bool,
             left: @on: V.Yes(Bool.or(a,c)) -> {x == S.bit(u) : S.Value},right: @on: V.Yes(c) -> {y == S.bit(v) : S.Value}) ->
  {S.choose(both(S.bit(a),S.bit(b)),x,S.choose(S.bit(c),both(x,y),S.bit(False{}))) ==
   S.bit(Bool.pick(Bool,Bool.and(a,b),u,Bool.pick(Bool,c,Bool.and(u,v),False{}))) : S.Value}:
  match a b c:
    case True{} True{} _: left({==})
    case True{} False{} True{}: R.joined(x,y,u,v,left({==}),right({==}))
    case True{} False{} False{}: {==}
    case False{} _ True{}: R.joined(x,y,u,v,left({==}),right({==}))
    case False{} _ False{}: {==}

def either(+a: Bool,+b: Bool) -> {S.choose(S.bit(a),S.bit(True{}),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

# The tests on a declaration that exists.
def declared(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+value: S.Value,+v: Bool,+other: S.Value,+o: Bool,
             ok: {value == S.bit(v) : S.Value},rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(both(both(S.bit(a),S.bit(b)),S.bit(c)),S.choose(S.bit(d),S.bit(True{}),S.bit(e))),value,other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(Bool.and(a,b),c),Bool.or(d,e)),v,o)) : S.Value}:
  match a b c d e:
    case True{} True{} True{} True{} _: ok
    case True{} True{} True{} False{} True{}: ok
    case True{} True{} True{} False{} False{}: rest
    case True{} True{} False{} _ _: rest
    case True{} False{} _ _ _: rest
    case False{} _ _ _ _: rest

def reading(+in: Bool,+a: Bool,+u: Nat,+w: Nat,+d: Bool,+e: Bool,+value: S.Value,+v: Bool,+other: S.Value,+o: Bool,on: V.Yes(in),
            ok: {value == S.bit(v) : S.Value},rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(both(both(S.bit(a),L.equals(S.Exact{},S.widen32(S.within(in,S.word(u))),10n)),
     S.binary(S.SignedLt32{},S.Exact{},S.within(in,S.word(w)),S.word(0n))),S.choose(S.bit(d),S.bit(True{}),S.bit(e))),value,other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(Bool.and(a,Nat.is_eq(S.link(True{},u),10n)),L.negative(S.link(True{},w))),Bool.or(d,e)),v,o)) : S.Value}:
  +want = S.bit(Bool.pick(Bool,Bool.and(Bool.and(Bool.and(a,Nat.is_eq(S.link(True{},u),10n)),L.negative(S.link(True{},w))),Bool.or(d,e)),v,o))
  %Equal.sym(Bool,in,True{},on) :
    {S.choose(both(both(both(S.bit(a),L.equals(S.Exact{},S.widen32(S.within(_,S.word(u))),10n)),
       S.binary(S.SignedLt32{},S.Exact{},S.within(_,S.word(w)),S.word(0n))),S.choose(S.bit(d),S.bit(True{}),S.bit(e))),value,other) == want : S.Value}
  %Equal.sym(Cmp,Z.compare32(w,0n),Z.compare(S.link(True{},w),0n),J.zero(w)) :
    {S.choose(both(both(both(S.bit(a),S.bit(Nat.is_eq(S.link(True{},u),10n))),S.bit(Cmp.is_lt(_))),S.choose(S.bit(d),S.bit(True{}),S.bit(e))),value,other) == want : S.Value}
  declared(a,Nat.is_eq(S.link(True{},u),10n),L.negative(S.link(True{},w)),d,e,value,v,other,o,ok,rest)

def tested(+neg: Bool,+in: Bool,+a: Bool,+u: Nat,+w: Nat,+d: Bool,+e: Bool,+value: S.Value,+v: Bool,+other: S.Value,+o: Bool,
           inside: @no: {neg == False{} : Bool} -> V.Yes(in),ok: @no: {neg == False{} : Bool} -> @on: V.Yes(in) -> {value == S.bit(v) : S.Value},rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(both(both(both(S.bit(Bool.not(neg)),S.bit(a)),L.equals(S.Exact{},S.widen32(S.within(in,S.word(u))),10n)),
     S.binary(S.SignedLt32{},S.Exact{},S.within(in,S.word(w)),S.word(0n))),S.choose(S.bit(d),S.bit(True{}),S.bit(e))),value,other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(Bool.and(Bool.and(Bool.not(neg),a),Nat.is_eq(S.link(True{},u),10n)),L.negative(S.link(True{},w))),Bool.or(d,e)),v,o)) : S.Value}:
  match neg:
    case True{}: rest
    case False{}:
      +on = inside({==})
      reading(in,a,u,w,d,e,value,v,other,o,on,ok({==},on),rest)

# A name whose symbol is in range.
def symbol(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+l: Nat,+id: Nat,+value: S.Value,+c: Bool,
           +other: S.Value,+o: Bool,+on: V.Yes(Nat.is_lt(l,S.rows(ys))),decl: V.Yes(S.optional_link(S.cell(S.row_at(ys,l),2n),S.rows(xs))),
           ok: R.Good(xs,S.cell(S.row_at(ys,l),2n),value,c),rest: {other == S.bit(o) : S.Value}) ->
  {T.named(S.Exact{},record(xs,ts,ys),L.row(record(xs,ts,ys),11n,S.word(l)),S.word(NU.result(ts,id)),value,other) ==
   S.bit(Bool.pick(Bool,Bool.and(T.variable(xs,S.row_at(ys,l)),
     Bool.or(Nat.is_ne(B.masked(64n,S.cell(S.row_at(ys,l),5n),2n),0n),T.floating(ts,id))),c,o)) : S.Value}:
  +r = record(xs,ts,ys)
  +s = S.row_at(ys,l)
  +j = S.cell(s,2n)
  +f = S.cell(s,5n)
  +k = NU.result(ts,id)
  +neg = L.negative(j)
  +in = Nat.is_lt(j,S.rows(xs))
  +row = S.row_at(xs,j)
  +u = S.cell(row,2n)
  +w = S.cell(row,7n)
  +a = Nat.is_eq(B.masked(64n,f,8n),0n)
  +g = Nat.is_ne(B.masked(64n,f,2n),0n)
  +want = S.bit(Bool.pick(Bool,Bool.and(T.variable(xs,s),Bool.or(g,T.floating(ts,id))),c,o))
  %Equal.sym(Bool,Nat.is_lt(l,S.rows(ys)),True{},on) :
    {T.named(S.Exact{},r,S.within(_,S.Good{S.Row{s}}),S.word(k),value,other) == want : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(j,0n)),Bool.not(neg),R.upward(Z.compare(j,0n))) :
    {S.choose(both(both(both(both(S.bit(_),S.bit(a)),L.equals(S.Exact{},S.widen32(S.within(in,S.word(u))),10n)),
       S.binary(S.SignedLt32{},S.Exact{},S.within(in,S.word(w)),S.word(0n))),
       S.choose(S.bit(g),S.bit(True{}),S.choose(S.bit(Nat.is_eq(k,10n)),S.bit(True{}),S.bit(Nat.is_eq(k,11n))))),value,other) == want : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(Nat.is_eq(k,10n)),S.bit(True{}),S.bit(Nat.is_eq(k,11n))),S.bit(T.floating(ts,id)),either(Nat.is_eq(k,10n),Nat.is_eq(k,11n))) :
    {S.choose(both(both(both(both(S.bit(Bool.not(neg)),S.bit(a)),L.equals(S.Exact{},S.widen32(S.within(in,S.word(u))),10n)),
       S.binary(S.SignedLt32{},S.Exact{},S.within(in,S.word(w)),S.word(0n))),S.choose(S.bit(g),S.bit(True{}),_)),value,other) == want : S.Value}
  tested(neg,in,a,u,w,g,T.floating(ts,id),value,c,other,o,
    no => R.beyond(neg,in,decl,no),ok,rest)

def chosen(+k: Bool,+neg: Bool,+body: S.Value,+c: Bool,+v: Bool,+other: S.Value,+o: Bool,
           ok: @on: V.Yes(k) -> @no: {neg == False{} : Bool} -> {body == S.bit(Bool.pick(Bool,c,v,o)) : S.Value},rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(S.bit(k),S.bit(Bool.not(neg))),body,other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(k,Bool.not(neg)),c),v,o)) : S.Value}:
  match k neg:
    case True{} False{}: ok({==},{==})
    case True{} True{}: rest
    case False{} _: rest

# A name whose symbol exists, given the answer for its declaration.
def following(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,+id: Nat,
              +value: S.Value,+c: Bool,+other: S.Value,+o: Bool,+no: {L.negative(L.link(h,11n)) == False{} : Bool},
              +path: R.Path(n,routes(),record(xs,ts,ys),ys,h),ok: @on: V.Yes(Nat.is_lt(L.link(h,11n),S.rows(ys))) -> @low: {L.negative(S.cell(S.row_at(ys,L.link(h,11n)),2n)) == False{} : Bool} ->
                @in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,L.link(h,11n)),2n),S.rows(xs))) -> @sel: Sound(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(h,11n)),2n)),8n)) -> {value == S.bit(c) : S.Value},
              rest: {other == S.bit(o) : S.Value}) ->
  {T.named(S.Exact{},record(xs,ts,ys),L.row(record(xs,ts,ys),11n,S.word(L.link(h,11n))),S.word(NU.result(ts,id)),value,other) ==
   S.bit(Bool.pick(Bool,Bool.and(T.variable(xs,S.row_at(ys,L.link(h,11n))),
     Bool.or(Nat.is_ne(B.masked(64n,S.cell(S.row_at(ys,L.link(h,11n)),5n),2n),0n),T.floating(ts,id))),c,o)) : S.Value}:
  +l = L.link(h,11n)
  +r = record(xs,ts,ys)
  +on = R.beyond(L.negative(l),Nat.is_lt(l,S.rows(ys)),R.owner(n,routes(),r,ys,h,path),no)
  symbol(xs,ts,ys,l,id,value,c,other,o,on,R.declared(n,routes(),r,xs,ys,h,{==},no,on,path),
    +low => +in => ok(on,low,in,R.valued(n,routes(),r,xs,ys,h,{==},no,on,low,in,path)),rest)

def named(+n: Nat,+k: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,+id: Nat,+t: S.Value,
          +value: S.Value,+c: Bool,+other: S.Value,+o: Bool,typed: @on: V.Yes(k) -> {t == S.word(NU.result(ts,id)) : S.Value},
          path: @on: V.Yes(k) -> R.Path(n,routes(),record(xs,ts,ys),ys,h),ok: @on: V.Yes(Nat.is_lt(L.link(h,11n),S.rows(ys))) -> @low: {L.negative(S.cell(S.row_at(ys,L.link(h,11n)),2n)) == False{} : Bool} ->
            @in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,L.link(h,11n)),2n),S.rows(xs))) -> @sel: Sound(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(h,11n)),2n)),8n)) -> {value == S.bit(c) : S.Value},
          +rest: {other == S.bit(o) : S.Value}) ->
  {S.choose(both(S.bit(k),S.bit(Cmp.is_ge(Z.compare32(S.cell(h,11n),0n)))),
     T.named(S.Exact{},record(xs,ts,ys),L.row(record(xs,ts,ys),11n,S.word(L.link(h,11n))),t,value,other),other) ==
   S.bit(Bool.pick(Bool,Bool.and(Bool.and(k,Bool.not(L.negative(L.link(h,11n)))),
     Bool.and(T.variable(xs,S.row_at(ys,L.link(h,11n))),
       Bool.or(Nat.is_ne(B.masked(64n,S.cell(S.row_at(ys,L.link(h,11n)),5n),2n),0n),T.floating(ts,id)))),c,o)) : S.Value}:
  +x = S.cell(h,11n)
  +l = L.link(h,11n)
  +neg = L.negative(l)
  +s = S.row_at(ys,l)
  +r = record(xs,ts,ys)
  +v = L.row(r,11n,S.word(l))
  +body = T.named(S.Exact{},r,v,t,value,other)
  +fits = Bool.and(T.variable(xs,s),Bool.or(Nat.is_ne(B.masked(64n,S.cell(s,5n),2n),0n),T.floating(ts,id)))
  +want = S.bit(Bool.pick(Bool,Bool.and(Bool.and(k,Bool.not(neg)),fits),c,o))
  %Equal.sym(Cmp,Z.compare32(x,0n),Z.compare(l,0n),J.zero(x)) :
    {S.choose(both(S.bit(k),S.bit(Cmp.is_ge(_))),body,other) == want : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(l,0n)),Bool.not(neg),R.upward(Z.compare(l,0n))) :
    {S.choose(both(S.bit(k),S.bit(_)),body,other) == want : S.Value}
  chosen(k,neg,body,fits,c,other,o,+on => no =>
    %Equal.sym(S.Value,t,S.word(NU.result(ts,id)),typed(on)) :
      {T.named(S.Exact{},r,v,_,value,other) == S.bit(Bool.pick(Bool,fits,c,o)) : S.Value}
    following(n,xs,ts,ys,h,id,value,c,other,o,no,path(on),ok,rest),rest)

def numbers(+a: Bool,+b: Bool,+x: S.Value,+c: Bool,ok: {x == S.bit(c) : S.Value}) ->
  {S.choose(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(True{}),x) == S.bit(Bool.pick(Bool,Bool.or(a,b),True{},c)) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: ok

# The answer at one row, given the answer at every row it can reach.
def Answer(+chk: T.Checks,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat) -> Type:
  {T.trial(chk,f,S.Exact{},record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(T.number(n,xs,ts,ys,i)) : S.Value}

def reach(+chk: T.Checks,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat) -> Type:
  @+j: Nat -> @sel: Sound(n,xs,ts,ys,j) -> Answer(chk,n,f,xs,ts,ys,d,j)

# The value of a declaration that the symbol's row selects.
def value(+chk: T.Checks,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+l: Nat) -> S.Value:
  +r = record(xs,ts,ys)
  T.trial(chk,f,S.Exact{},r,S.widen32(L.column(r,L.row(r,11n,S.word(l)),8n)),S.word(d))

def initial(+chk: T.Checks,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+l: Nat,
            +on: V.Yes(Nat.is_lt(l,S.rows(ys))),
            +in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,l),2n),S.rows(xs))),
            sel: Sound(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,l),2n)),8n)),ih: reach(chk,n,f,xs,ts,ys,d)) ->
  {value(chk,f,xs,ts,ys,d,l) == S.bit(T.number(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,l),2n)),8n))) : S.Value}:
  +r = record(xs,ts,ys)
  +s = S.row_at(ys,l)
  +j = S.cell(s,2n)
  +w = S.cell(S.row_at(xs,j),8n)
  +want = S.bit(T.number(n,xs,ts,ys,L.link(S.row_at(xs,j),8n)))
  %Equal.sym(Bool,Nat.is_lt(l,S.rows(ys)),True{},on) :
    {T.trial(chk,f,S.Exact{},r,S.widen32(L.column(r,S.within(_,S.Good{S.Row{s}}),8n)),S.word(d)) == want : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},in) :
    {T.trial(chk,f,S.Exact{},r,S.widen32(S.within(_,S.word(w))),S.word(d)) == want : S.Value}
  ih(S.link(True{},w),sel)

# What the row says about its operands, its path as a name and its type.
def left_of(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Bool:
  S.walked(True{},n,routes(),routes(),record(xs,ts,ys),S.depart(Bool.or(Nat.is_eq(L.link(h,2n),18n),Nat.is_eq(L.link(h,2n),19n)),
    [S.Step{4n,7n,True{}}],record(xs,ts,ys),True{},S.Found{i,h}))

def right_of(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Bool:
  S.walked(True{},n,routes(),routes(),record(xs,ts,ys),S.depart(Nat.is_eq(L.link(h,2n),19n),
    [S.Step{4n,8n,True{}}],record(xs,ts,ys),True{},S.Found{i,h}))

def name_of(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Bool:
  S.walked(True{},n,routes(),routes(),record(xs,ts,ys),S.depart(Nat.is_eq(L.link(h,2n),17n),
    R.names(),record(xs,ts,ys),True{},S.Found{i,h}))

def type_of(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Bool:
  S.walked(True{},n,routes(),routes(),record(xs,ts,ys),S.depart(Nat.is_eq(L.link(h,2n),17n),
    [S.Step{5n,10n,True{}}],record(xs,ts,ys),False{},S.Found{i,h}))

def parts(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
          +ok: V.Sound(True{},1n+n,routes(),record(xs,ts,ys),S.Found{i,h})) ->
  V.Yes(left_of(n,xs,ts,ys,i,h)) & V.Yes(right_of(n,xs,ts,ys,i,h)) & V.Yes(name_of(n,xs,ts,ys,i,h)) & V.Yes(type_of(n,xs,ts,ys,i,h)):
  +r = record(xs,ts,ys)
  +a = left_of(n,xs,ts,ys,i,h)
  +b = right_of(n,xs,ts,ys,i,h)
  +c = name_of(n,xs,ts,ys,i,h)
  +d = type_of(n,xs,ts,ys,i,h)
  +two = S.walked(True{},1n+n,binary(),routes(),r,S.Found{i,h})
  +three = S.walked(True{},1n+n,naming(),routes(),r,S.Found{i,h})
  +four = S.walked(True{},1n+n,typing(),routes(),r,S.Found{i,h})
  +later = V.second(a,two,ok)
  +last = V.second(b,three,later)
  (V.first(a,two,ok),(V.first(b,three,later),(V.first(c,four,last),
    V.first(d,S.walked(True{},1n+n,Nil{},routes(),r,S.Found{i,h}),V.second(c,four,last)))))

# The type of a name exists or is built in.
def typed(+chk: T.Checks,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
          on: V.Yes(Nat.is_eq(L.link(h,2n),17n)),ok: V.Yes(type_of(n,xs,ts,ys,i,h))) ->
  {T.asked(T.on_types(chk),S.Exact{},record(xs,ts,ys),S.word(L.link(h,10n))) == S.word(NU.result(ts,L.link(h,10n))) : S.Value}:
  +r = record(xs,ts,ys)
  +id = L.link(h,10n)
  numeric(T.on_types(chk),xs,ts,ys,id,V.linked(True{},n,routes(),r,Nil{},False{},L.negative(id),Nat.is_lt(id,S.rows(ts)),id,S.row_at(ts,id),
    V.taken(True{},n,routes(),r,[S.Step{5n,10n,True{}}],False{},S.Found{i,h},Nat.is_eq(L.link(h,2n),17n),on,ok)))

# A row that is in range, given the answers at its links.
def selected(+chk: T.Checks,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
             +inside: V.Yes(Nat.is_lt(i,S.rows(xs))),
             +pl: V.Yes(left_of(n,xs,ts,ys,i,S.row_at(xs,i))),+pr: V.Yes(right_of(n,xs,ts,ys,i,S.row_at(xs,i))),
             +pn: V.Yes(name_of(n,xs,ts,ys,i,S.row_at(xs,i))),+pt: V.Yes(type_of(n,xs,ts,ys,i,S.row_at(xs,i))),
             left: reach(chk,n,f,xs,ts,ys,d),right: reach(chk,n,f,xs,ts,ys,d),ih: reach(chk,n,f,xs,ts,ys,d)) ->
  {T.part(chk,f,S.Exact{},record(xs,ts,ys),S.word(d),L.row(record(xs,ts,ys),4n,S.word(i))) ==
   S.bit(T.answer(xs,ts,ys,S.row_at(xs,i),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),7n)),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),8n)),
     T.number(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(S.row_at(xs,i),11n)),2n)),8n)))) : S.Value}:
  +p : S.Policy = S.Exact{}
  +r = record(xs,ts,ys)
  +h = S.row_at(xs,i)
  +v : S.Value = S.Good{S.Row{h}}
  +x = S.cell(h,11n)
  +l = L.link(h,11n)
  +id = L.link(h,10n)
  +j = S.cell(S.row_at(ys,l),2n)
  +kind = L.link(h,2n)
  +a = T.number(n,xs,ts,ys,L.link(h,7n))
  +b = T.number(n,xs,ts,ys,L.link(h,8n))
  +c = T.number(n,xs,ts,ys,L.link(S.row_at(xs,j),8n))
  +z = value(chk,f,xs,ts,ys,d,l)
  +want = S.bit(T.answer(xs,ts,ys,h,a,b,c))
  +o = T.operation(h,a,b)
  +u = T.trial(chk,f,p,r,S.word(L.link(h,7n)),S.word(d))
  +w = T.trial(chk,f,p,r,S.word(L.link(h,8n)),S.word(d))
  +other = T.operands(p,v,u,w)
  +s = L.row(r,11n,S.word(l))
  +t = T.asked(T.on_types(chk),p,r,S.word(id))
  +k17 = Nat.is_eq(kind,17n)
  +k18 = Nat.is_eq(kind,18n)
  +k19 = Nat.is_eq(kind,19n)
  +settled : {other == S.bit(o) : S.Value} = operated(k18,Nat.is_eq(S.cell(h,0n),22n),k19,u,w,a,b,
    on => left(L.link(h,7n),R.operand(n,routes(),r,xs,i,h,7n,{==},Bool.or(k18,k19),on,pl)),
    on => right(L.link(h,8n),R.operand(n,routes(),r,xs,i,h,8n,{==},k19,on,pr)))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
    {T.part(chk,f,p,r,S.word(d),S.within(_,v)) == want : S.Value}
  numbers(Nat.is_eq(kind,13n),Nat.is_eq(kind,12n),
    S.choose(both(S.bit(k17),S.bit(Cmp.is_ge(Z.compare32(x,0n)))),T.named(S.Exact{},r,s,t,z,other),other),
    Bool.pick(Bool,Bool.and(Bool.and(k17,Bool.not(L.negative(l))),T.constant(xs,ts,h,S.row_at(ys,l))),c,o),
    named(n,k17,xs,ts,ys,h,id,t,z,c,other,o,on => typed(chk,n,xs,ts,ys,i,h,on,pt),
      on => V.taken(True{},n,routes(),r,R.names(),True{},S.Found{i,h},k17,on,pn),
      on => low => in => sel => initial(chk,n,f,xs,ts,ys,d,l,on,in,sel,ih),settled))

def split(+chk: T.Checks,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          +inside: V.Yes(Nat.is_lt(i,S.rows(xs))),
          paths: V.Yes(left_of(n,xs,ts,ys,i,S.row_at(xs,i))) & V.Yes(right_of(n,xs,ts,ys,i,S.row_at(xs,i))) & V.Yes(name_of(n,xs,ts,ys,i,S.row_at(xs,i))) & V.Yes(type_of(n,xs,ts,ys,i,S.row_at(xs,i))),
          left: reach(chk,n,f,xs,ts,ys,d),right: reach(chk,n,f,xs,ts,ys,d),ih: reach(chk,n,f,xs,ts,ys,d)) ->
  {T.part(chk,f,S.Exact{},record(xs,ts,ys),S.word(d),L.row(record(xs,ts,ys),4n,S.word(i))) ==
   S.bit(T.answer(xs,ts,ys,S.row_at(xs,i),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),7n)),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),8n)),
     T.number(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(S.row_at(xs,i),11n)),2n)),8n)))) : S.Value}:
  match paths:
    case (pl,pr,pn,pt): selected(chk,n,f,xs,ts,ys,d,i,inside,pl,pr,pn,pt,left,right,ih)

def entered(+chk: T.Checks,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
            +no: {L.negative(i) == False{} : Bool},+sel: Sound(1n+n,xs,ts,ys,i),
            left: reach(chk,n,f,xs,ts,ys,d),right: reach(chk,n,f,xs,ts,ys,d),ih: reach(chk,n,f,xs,ts,ys,d)) ->
  {T.part(chk,f,S.Exact{},record(xs,ts,ys),S.word(d),L.row(record(xs,ts,ys),4n,S.word(i))) ==
   S.bit(T.answer(xs,ts,ys,S.row_at(xs,i),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),7n)),T.number(n,xs,ts,ys,L.link(S.row_at(xs,i),8n)),
     T.number(n,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(S.row_at(xs,i),11n)),2n)),8n)))) : S.Value}:
  +r = record(xs,ts,ys)
  +h = S.row_at(xs,i)
  +in = Nat.is_lt(i,S.rows(xs))
  +inside = R.beyond(L.negative(i),in,V.arrived(True{},1n+n,routes(),r,L.negative(i),in,i,h,sel),no)
  split(chk,n,f,xs,ts,ys,d,i,inside,parts(n,xs,ts,ys,i,h,V.present(True{},1n+n,routes(),r,L.negative(i),in,i,h,no,inside,sel)),left,right,ih)

# No calls are left, and the depth is past the limit.
def beyond_limit(+chk: T.Checks,+x: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,over: V.Yes(R.past(d)),
                 met: {L.requires(routes(),record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(True{}) : S.Value}) ->
  Answer(chk,0n,1n+x,xs,ts,ys,d,i):
  +r = record(xs,ts,ys)
  +v = T.part(chk,x,S.Exact{},r,L.next(S.word(d),S.Exact{}),L.row(r,4n,S.word(i)))
  R.guarded(T.on_calls(chk),L.requires(routes(),r,S.word(i),S.word(d)),L.stops(S.Exact{},S.word(i),S.word(d),S.bit(True{}),v),S.bit(False{}),met,
    R.stopped(L.negative(i),R.past(d),v,over))

def again(+chk: T.Checks,+k: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          met: {L.requires(routes(),record(xs,ts,ys),S.word(i),S.word(d)) == S.bit(True{}) : S.Value},
          +fit: V.Yes(Nat.is_lt(d,65n)),+sel: Sound(1n+k,xs,ts,ys,i),
          left: reach(chk,k,f,xs,ts,ys,1n+d),right: reach(chk,k,f,xs,ts,ys,1n+d),ih: reach(chk,k,f,xs,ts,ys,1n+d)) ->
  Answer(chk,1n+k,1n+f,xs,ts,ys,d,i):
  +r = record(xs,ts,ys)
  +h = S.row_at(xs,i)
  +e : Nat = 1n+d
  +over = S.choose(S.bit(L.negative(i)),S.bit(True{}),S.bit(R.past(d)))
  +want = S.bit(T.number(1n+k,xs,ts,ys,i))
  R.guarded(T.on_calls(chk),L.requires(routes(),r,S.word(i),S.word(d)),
    S.choose(over,S.bit(False{}),T.part(chk,f,S.Exact{},r,L.next(S.word(d),S.Exact{}),L.row(r,4n,S.word(i)))),want,met,
    %Equal.sym(S.Value,L.next(S.word(d),S.Exact{}),S.word(e),R.deeper(d,fit)) :
      {S.choose(over,S.bit(False{}),T.part(chk,f,S.Exact{},r,_,L.row(r,4n,S.word(i)))) == want : S.Value}
    R.gate(L.negative(i),R.past(d),T.part(chk,f,S.Exact{},r,S.word(e),L.row(r,4n,S.word(i))),
      T.answer(xs,ts,ys,h,T.number(k,xs,ts,ys,L.link(h,7n)),T.number(k,xs,ts,ys,L.link(h,8n)),
        T.number(k,xs,ts,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(h,11n)),2n)),8n))),
      R.shallower(d,fit),
      no => entered(chk,k,f,xs,ts,ys,e,i,no,sel,left,right,ih)))

def total(+chk: T.Checks,n: Nat,+x: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          room: {Nat.add(d,n) == 65n : Nat},+sel: Sound(n,xs,ts,ys,i)) ->
  Answer(chk,n,1n+Nat.add(n,x),xs,ts,ys,d,i):
  match n:
    case 0n:
      +room = room
      beyond_limit(chk,x,xs,ts,ys,d,i,R.limit(d,room),R.within(routes(),record(xs,ts,ys),xs,{==},0n,d,i,room,sel))
    case 1n+ +k:
      +room = room
      +more = R.longer(d,k,room)
      again(chk,k,1n+Nat.add(k,x),xs,ts,ys,d,i,R.within(routes(),record(xs,ts,ys),xs,{==},1n+k,d,i,room,sel),R.shallow(d,k,room),sel,
        +j => +in => total(chk,k,x,xs,ts,ys,1n+d,j,more,in),+j => +in => total(chk,k,x,xs,ts,ys,1n+d,j,more,in),
        +j => +in => total(chk,k,x,xs,ts,ys,1n+d,j,more,in))

# The query starts with calls to spare, whatever the depth.
def within_limit(+chk: T.Checks,low: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
                 +f: Nat,size: {65n == f : Nat},+at: {Nat.is_lt(d,65n) == low : Bool},+on: {Cmp.is_ge(Z.compare(d,0n)) == True{} : Bool},
                 +sel: Sound(Nat.sub(65n,d),xs,ts,ys,i)) -> Answer(chk,Nat.sub(65n,d),1n+f,xs,ts,ys,d,i):
  match low:
    case True{}:
      +n = Nat.sub(65n,d)
      %R.refilled(d,f,at,size) : Answer(chk,n,1n+_,xs,ts,ys,d,i)
      total(chk,n,d,xs,ts,ys,d,i,R.filled(d,65n,R.later(d,at)),sel)
    case False{}:
      %Equal.sym(Nat,Nat.sub(65n,d),0n,R.spent(d,65n,at)) : Answer(chk,_,1n+f,xs,ts,ys,d,i)
      beyond_limit(chk,f,xs,ts,ys,d,i,R.exceeded(d,Z.high(63n,d),on,at),R.required(routes(),record(xs,ts,ys),xs,{==},d,i,on,sel))

def anywhere(+chk: T.Checks,+low: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
             n: Nat,+size: {66n == n : Nat},+at: {Nat.is_lt(d,65n) == low : Bool},+on: {Cmp.is_ge(Z.compare(d,0n)) == True{} : Bool},
             +sel: Sound(Nat.sub(65n,d),xs,ts,ys,i)) -> Answer(chk,Nat.sub(65n,d),n,xs,ts,ys,d,i):
  match n:
    case 0n: Empty.absurd(Answer(chk,Nat.sub(65n,d),0n,xs,ts,ys,d,i),R.no_calls(size))
    case 1n+ +f: within_limit(chk,low,xs,ts,ys,d,i,f,R.fewer(f,size),at,on,sel)
