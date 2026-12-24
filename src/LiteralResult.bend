import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./RowBound.bend as H
import ./RowRange.bend as D
import ./SignedOrder.bend as O
import ./ProbeStep.bend as U
import ./Threshold.bend as Th
import ./Residue.bend as Rs
import ./LinkedGuard.bend as J
import ./LiteralTree.bend as T
import ./Visits.bend as V

def record(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(11n,S.table(ys),S.blank()))

def routes() -> List<&2,S.Route>:
  T.routes()

def binary() -> List<&2,S.Route>:
  T.binary()

def naming() -> List<&2,S.Route>:
  T.naming()

def names() -> List<&2,S.Step>:
  T.names()

def declaration() -> List<&2,S.Step>:
  T.declaration()

def Sound(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Data:
  V.Sound(True{},n,routes(),record(xs,ys),S.enter(S.table(xs),i))

def lifted(+a: Bool,+b: Bool,ok: V.Yes(b)) -> V.Yes(Bool.or(a,b)):
  match a:
    case True{}: {==}
    case False{}: ok

def beyond(+neg: Bool,+inside: Bool,ok: V.Yes(Bool.or(neg,inside)),no: {neg == False{} : Bool}) -> V.Yes(inside):
  match neg:
    case True{}: Empty.absurd(V.Yes(inside),V.never(Equal.sym(Bool,True{},False{},no)))
    case False{}: ok

def upward(+c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def join(x: S.Value,y: S.Value) -> S.Value:
  T.both(S.Exact{},x,y)

# Choose the first kind of node that matches. The query reads an operand
# only where its operator needs it.
def rungs(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+x: S.Value,+y: S.Value,+last: S.Value) -> S.Value:
  S.choose(S.bit(a),S.bit(True{}),
    S.choose(S.choose(S.bit(b),S.choose(S.bit(c),S.bit(True{}),S.bit(d)),S.bit(False{})),x,
    S.choose(S.bit(e),join(x,y),last)))

def rung(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+x: Bool,+y: Bool,+z: Bool) -> Bool:
  Bool.pick(Bool,a,True{},Bool.pick(Bool,Bool.and(b,Bool.or(c,d)),x,Bool.pick(Bool,e,Bool.and(x,y),z)))

def joined(+x: S.Value,+y: S.Value,+u: Bool,+v: Bool,left: {x == S.bit(u) : S.Value},right: {y == S.bit(v) : S.Value}) ->
  {join(x,y) == S.bit(Bool.and(u,v)) : S.Value}:
  match u:
    case True{}:
      %Equal.sym(S.Value,x,S.bit(True{}),left) : {join(_,y) == S.bit(v) : S.Value}
      %Equal.sym(S.Value,y,S.bit(v),right) : {join(S.bit(True{}),_) == S.bit(v) : S.Value}
      {==}
    case False{}:
      %Equal.sym(S.Value,x,S.bit(False{}),left) : {join(_,y) == S.bit(False{}) : S.Value}
      %Equal.sym(S.Value,y,S.bit(v),right) : {join(S.bit(False{}),_) == S.bit(False{}) : S.Value}
      {==}

def ladder(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+x: S.Value,+y: S.Value,+u: Bool,+v: Bool,+z: Bool,+last: S.Value,
           left: @on: V.Yes(Bool.or(b,e)) -> {x == S.bit(u) : S.Value},right: @on: V.Yes(e) -> {y == S.bit(v) : S.Value},
           ok: {last == S.bit(z) : S.Value}) ->
  {rungs(a,b,c,d,e,x,y,last) == S.bit(rung(a,b,c,d,e,u,v,z)) : S.Value}:
  match a b c d e:
    case True{} _ _ _ _: {==}
    case False{} True{} True{} _ _: left({==})
    case False{} True{} False{} True{} _: left({==})
    case False{} True{} False{} False{} True{}: joined(x,y,u,v,left({==}),right({==}))
    case False{} True{} False{} False{} False{}: ok
    case False{} False{} _ _ True{}: joined(x,y,u,v,left({==}),right({==}))
    case False{} False{} _ _ False{}: ok

# The declaration behind a name, given the answer for its value.
def Good(+xs: List<&2,List<&2,Nat>>,+j: Nat,+value: S.Value,+c: Bool) -> Type:
  @no: {T.negative(j) == False{} : Bool} -> @in: V.Yes(Nat.is_lt(j,S.rows(xs))) -> {value == S.bit(c) : S.Value}

def written(+q: Bool,+value: S.Value,+c: Bool,ok: {value == S.bit(c) : S.Value}) ->
  {S.choose(S.bit(q),value,S.bit(False{})) == S.bit(Bool.and(q,c)) : S.Value}:
  match q:
    case True{}: ok
    case False{}: {==}

def untyped(+xs: List<&2,List<&2,Nat>>,+j: Nat,+inside: Bool,+value: S.Value,+c: Bool,
            on: V.Yes(inside),ok: {value == S.bit(c) : S.Value}) ->
  {S.choose(S.binary(S.SignedLt32{},S.Exact{},S.within(inside,S.word(S.cell(S.row_at(xs,j),7n))),S.word(0n)),value,S.bit(False{})) ==
   S.bit(Bool.and(T.negative(T.link(S.row_at(xs,j),7n)),c)) : S.Value}:
  +x = S.cell(S.row_at(xs,j),7n)
  %Equal.sym(Bool,inside,True{},on) :
    {S.choose(S.binary(S.SignedLt32{},S.Exact{},S.within(_,S.word(x)),S.word(0n)),value,S.bit(False{})) ==
     S.bit(Bool.and(T.negative(T.link(S.row_at(xs,j),7n)),c)) : S.Value}
  %Equal.sym(Cmp,Z.compare32(x,0n),Z.compare(B.extend(31n,32n,x),0n),J.zero(x)) :
    {S.choose(S.bit(Cmp.is_lt(_)),value,S.bit(False{})) ==
     S.bit(Bool.and(T.negative(T.link(S.row_at(xs,j),7n)),c)) : S.Value}
  written(T.negative(T.link(S.row_at(xs,j),7n)),value,c,ok)

def tested(+a: Bool,+b: Bool,+neg: Bool,+low: S.Value,+q: Bool,+c: Bool,+value: S.Value,
           ok: @no: {neg == False{} : Bool} -> {S.choose(low,value,S.bit(False{})) == S.bit(Bool.and(q,c)) : S.Value}) ->
  {S.choose(join(join(join(S.bit(a),S.bit(b)),S.bit(Bool.not(neg))),low),
     value,S.bit(False{})) == S.bit(Bool.and(Bool.and(Bool.and(Bool.and(a,b),Bool.not(neg)),q),c)) : S.Value}:
  match a b neg:
    case True{} True{} False{}: ok({==})
    case True{} True{} True{}: {==}
    case True{} False{} _: {==}
    case False{} _ _: {==}

# The last rung reads a symbol, its declaration and the value's answer.
def bound(r: S.Value,+v: S.Value,value: S.Value) -> S.Value:
  S.seq(v,S.choose(T.constant(S.Exact{},v,T.column(r,v,7n)),value,S.bit(False{})))

def found(+xs: List<&2,List<&2,Nat>>,+j: Nat,+value: S.Value,+c: Bool,no: {T.negative(j) == False{} : Bool},+in: V.Yes(Nat.is_lt(j,S.rows(xs))),ok: Good(xs,j,value,c)) ->
  {S.choose(S.binary(S.SignedLt32{},S.Exact{},S.within(Nat.is_lt(j,S.rows(xs)),S.word(S.cell(S.row_at(xs,j),7n))),S.word(0n)),value,S.bit(False{})) ==
   S.bit(Bool.and(T.negative(T.link(S.row_at(xs,j),7n)),c)) : S.Value}:
  untyped(xs,j,Nat.is_lt(j,S.rows(xs)),value,c,in,ok(no,in))

def symbol(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+l: Nat,+value: S.Value,+c: Bool,
           +on: V.Yes(Nat.is_lt(l,S.rows(ys))),decl: V.Yes(S.optional_link(S.cell(S.row_at(ys,l),2n),S.rows(xs))),
           ok: Good(xs,S.cell(S.row_at(ys,l),2n),value,c)) ->
  {bound(record(xs,ys),T.row(record(xs,ys),11n,S.word(l)),value) == S.bit(Bool.and(T.fixed(xs,S.row_at(ys,l)),c)) : S.Value}:
  +s = S.row_at(ys,l)
  +j = S.cell(s,2n)
  +f = S.cell(s,5n)
  +neg = T.negative(j)
  +inside = Nat.is_lt(j,S.rows(xs))
  low = S.binary(S.SignedLt32{},S.Exact{},S.within(inside,S.word(S.cell(S.row_at(xs,j),7n))),S.word(0n))
  %Equal.sym(Bool,Nat.is_lt(l,S.rows(ys)),True{},on) :
    {bound(record(xs,ys),S.within(_,S.Good{S.Row{s}}),value) == S.bit(Bool.and(T.fixed(xs,s),c)) : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(j,0n)),Bool.not(neg),upward(Z.compare(j,0n))) :
    {S.choose(join(join(join(S.bit(Nat.is_ne(B.masked(64n,f,2n),0n)),S.bit(Nat.is_eq(B.masked(64n,f,8n),0n))),S.bit(_)),low),value,S.bit(False{})) == S.bit(Bool.and(T.fixed(xs,s),c)) : S.Value}
  tested(Nat.is_ne(B.masked(64n,f,2n),0n),Nat.is_eq(B.masked(64n,f,8n),0n),neg,low,T.negative(T.link(S.row_at(xs,j),7n)),c,value,
    +no => found(xs,j,value,c,no,beyond(neg,inside,decl,no),ok))

def chosen(+k: Bool,+neg: Bool,+body: S.Value,+c: Bool,ok: @on: V.Yes(k) -> @no: {neg == False{} : Bool} -> {body == S.bit(c) : S.Value}) ->
  {S.choose(S.choose(S.bit(k),S.bit(Bool.not(neg)),S.bit(False{})),body,S.bit(False{})) ==
   S.bit(Bool.pick(Bool,Bool.and(k,Bool.not(neg)),c,False{})) : S.Value}:
  match k neg:
    case True{} False{}: ok({==},{==})
    case True{} True{}: {==}
    case False{} _: {==}

# The facts about a name's path, from the symbol to the declaration, for
# any routes and any record with these two tables.
def Path(+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>) -> Data:
  V.Sound(True{},n,es,r,S.travel(declaration(),r,True{},S.enter(S.table(ys),T.link(h,11n))))

def Nodes(+r: S.Value,+xs: List<&2,List<&2,Nat>>) -> Data:
  {S.member(r,4n) == S.table(xs) : S.Value}

def owner(+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,ok: Path(n,es,r,ys,h)) ->
  V.Yes(S.optional_link(T.link(h,11n),S.rows(ys))):
  +l = T.link(h,11n)
  V.linked(True{},n,es,r,declaration(),True{},T.negative(l),Nat.is_lt(l,S.rows(ys)),l,S.row_at(ys,l),ok)

def owned(+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,nodes: Nodes(r,xs),
          no: {T.negative(T.link(h,11n)) == False{} : Bool},on: V.Yes(Nat.is_lt(T.link(h,11n),S.rows(ys))),ok: Path(n,es,r,ys,h)) ->
  V.Sound(True{},n,es,r,S.travel([S.Step{4n,8n,True{}}],r,True{},S.enter(S.table(xs),S.cell(S.row_at(ys,T.link(h,11n)),2n)))):
  +l = T.link(h,11n)
  %nodes : V.Sound(True{},n,es,r,S.travel([S.Step{4n,8n,True{}}],r,True{},S.enter(_,S.cell(S.row_at(ys,l),2n))))
  V.onward(True{},n,es,r,declaration(),True{},T.negative(l),Nat.is_lt(l,S.rows(ys)),l,S.row_at(ys,l),no,on,ok)

def declared(+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,nodes: Nodes(r,xs),
             no: {T.negative(T.link(h,11n)) == False{} : Bool},on: V.Yes(Nat.is_lt(T.link(h,11n),S.rows(ys))),ok: Path(n,es,r,ys,h)) ->
  V.Yes(S.optional_link(S.cell(S.row_at(ys,T.link(h,11n)),2n),S.rows(xs))):
  +j = S.cell(S.row_at(ys,T.link(h,11n)),2n)
  V.linked(True{},n,es,r,[S.Step{4n,8n,True{}}],True{},T.negative(j),Nat.is_lt(j,S.rows(xs)),j,S.row_at(xs,j),owned(n,es,r,xs,ys,h,nodes,no,on,ok))

def valued(+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,+nodes: Nodes(r,xs),
           no: {T.negative(T.link(h,11n)) == False{} : Bool},on: V.Yes(Nat.is_lt(T.link(h,11n),S.rows(ys))),
           low: {T.negative(S.cell(S.row_at(ys,T.link(h,11n)),2n)) == False{} : Bool},in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,T.link(h,11n)),2n),S.rows(xs))),
           ok: Path(n,es,r,ys,h)) ->
  V.Sound(True{},n,es,r,S.enter(S.table(xs),T.link(S.row_at(xs,S.cell(S.row_at(ys,T.link(h,11n)),2n)),8n))):
  +j = S.cell(S.row_at(ys,T.link(h,11n)),2n)
  %nodes : V.Sound(True{},n,es,r,S.enter(_,T.link(S.row_at(xs,j),8n)))
  V.back(True{},n,es,r,S.enter(S.member(r,4n),T.link(S.row_at(xs,j),8n)),
    V.onward(True{},n,es,r,[S.Step{4n,8n,True{}}],True{},T.negative(j),Nat.is_lt(j,S.rows(xs)),j,S.row_at(xs,j),low,in,owned(n,es,r,xs,ys,h,nodes,no,on,ok)))

# A name whose symbol exists, given the answer for its declaration.
def following(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,+value: S.Value,+c: Bool,
              +no: {T.negative(T.link(h,11n)) == False{} : Bool},+path: Path(n,routes(),record(xs,ys),ys,h),
              ok: @on: V.Yes(Nat.is_lt(T.link(h,11n),S.rows(ys))) -> @low: {T.negative(S.cell(S.row_at(ys,T.link(h,11n)),2n)) == False{} : Bool} ->
                @in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,T.link(h,11n)),2n),S.rows(xs))) ->
                @sel: Sound(n,xs,ys,T.link(S.row_at(xs,S.cell(S.row_at(ys,T.link(h,11n)),2n)),8n)) -> {value == S.bit(c) : S.Value}) ->
  {bound(record(xs,ys),T.row(record(xs,ys),11n,S.word(T.link(h,11n))),value) ==
   S.bit(Bool.and(T.fixed(xs,S.row_at(ys,T.link(h,11n))),c)) : S.Value}:
  +l = T.link(h,11n)
  +on = beyond(T.negative(l),Nat.is_lt(l,S.rows(ys)),owner(n,routes(),record(xs,ys),ys,h,path),no)
  symbol(xs,ys,l,value,c,on,declared(n,routes(),record(xs,ys),xs,ys,h,{==},no,on,path),
    +low => +in => ok(on,low,in,valued(n,routes(),record(xs,ys),xs,ys,h,{==},no,on,low,in,path)))

def named(+n: Nat,+k: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+h: List<&2,Nat>,+value: S.Value,+c: Bool,
          path: @on: V.Yes(k) -> Path(n,routes(),record(xs,ys),ys,h),
          ok: @on: V.Yes(Nat.is_lt(T.link(h,11n),S.rows(ys))) -> @low: {T.negative(S.cell(S.row_at(ys,T.link(h,11n)),2n)) == False{} : Bool} ->
            @in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,T.link(h,11n)),2n),S.rows(xs))) ->
            @sel: Sound(n,xs,ys,T.link(S.row_at(xs,S.cell(S.row_at(ys,T.link(h,11n)),2n)),8n)) -> {value == S.bit(c) : S.Value}) ->
  {S.choose(S.choose(S.bit(k),S.bit(Cmp.is_ge(Z.compare32(S.cell(h,11n),0n))),S.bit(False{})),
     bound(record(xs,ys),T.row(record(xs,ys),11n,S.word(T.link(h,11n))),value),S.bit(False{})) ==
   S.bit(Bool.pick(Bool,Bool.and(k,Bool.not(T.negative(T.link(h,11n)))),
     Bool.and(T.fixed(xs,S.row_at(ys,T.link(h,11n))),c),False{})) : S.Value}:
  +x = S.cell(h,11n)
  +l = T.link(h,11n)
  +neg = T.negative(l)
  +v = T.row(record(xs,ys),11n,S.word(l))
  +body = bound(record(xs,ys),v,value)
  +want = Bool.and(T.fixed(xs,S.row_at(ys,l)),c)
  %Equal.sym(Cmp,Z.compare32(x,0n),Z.compare(l,0n),J.zero(x)) :
    {S.choose(S.choose(S.bit(k),S.bit(Cmp.is_ge(_)),S.bit(False{})),body,S.bit(False{})) ==
     S.bit(Bool.pick(Bool,Bool.and(k,Bool.not(neg)),want,False{})) : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(l,0n)),Bool.not(neg),upward(Z.compare(l,0n))) :
    {S.choose(S.choose(S.bit(k),S.bit(_),S.bit(False{})),body,S.bit(False{})) ==
     S.bit(Bool.pick(Bool,Bool.and(k,Bool.not(neg)),want,False{})) : S.Value}
  chosen(k,neg,body,want,on => no => following(n,xs,ys,h,value,c,no,path(on),ok))

def lower(+d: Nat,+k: Nat,room: {Nat.add(d,1n+k) == 65n : Nat}) -> Z.Below(d,65n):
  %room : Z.Below(d,_)
  %Equal.sym(Nat,Nat.add(d,1n+k),1n+Nat.add(d,k),A.right_succ(d,k)) : Z.Below(d,_)
  A.room(d,1n+d,k,Rs.self(d))

# A path of d calls leaves n of the 65 rows a path may visit.
def shallow(+d: Nat,+k: Nat,room: {Nat.add(d,1n+k) == 65n : Nat}) -> V.Yes(Nat.is_lt(d,65n)):
  Rs.smaller(d,65n,lower(d,k,room))

def past(+d: Nat) -> Bool:
  Cmp.is_gt(Z.compare(d,64n))

def deeper(+d: Nat,fit: V.Yes(Nat.is_lt(d,65n))) -> {T.next(S.word(d),S.Exact{}) == S.word(1n+d) : S.Value}:
  U.plus_one(63n,d,Th.grow(1n+d,66n,Z.weight(63n),H.less(d,65n,fit),Unit{}))

def gate(+neg: Bool,+over: Bool,+body: S.Value,+c: Bool,off: {over == False{} : Bool},
         ok: @no: {neg == False{} : Bool} -> {body == S.bit(c) : S.Value}) ->
  {S.choose(S.choose(S.bit(neg),S.bit(True{}),S.bit(over)),S.bit(False{}),body) == S.bit(Bool.pick(Bool,neg,False{},c)) : S.Value}:
  match neg over:
    case True{} _: {==}
    case False{} False{}: ok({==})
    case False{} True{}: Empty.absurd({S.bit(False{}) == S.bit(c) : S.Value},V.never(Equal.sym(Bool,True{},False{},off)))

def stopped(+neg: Bool,+over: Bool,+body: S.Value,on: V.Yes(over)) ->
  {S.choose(S.choose(S.bit(neg),S.bit(True{}),S.bit(over)),S.bit(False{}),body) == S.bit(False{}) : S.Value}:
  match neg over:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: Empty.absurd({body == S.bit(False{}) : S.Value},V.never(on))

def none(d: Nat,fit: Z.Below(d,0n)) -> Empty:
  match d:
    case 0n: fit
    case 1n+_: fit

def under(d: Nat,b: Nat,fit: Z.Below(d,1n+b)) -> {Cmp.is_gt(Nat.cmp(d,b)) == False{} : Bool}:
  match d b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ +d 0n: Empty.absurd({True{} == False{} : Bool},none(d,fit))
    case 1n+ +d 1n+ +b: under(d,b,fit)

def shallower(+d: Nat,+fit: V.Yes(Nat.is_lt(d,65n))) -> {past(d) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,d),False{},D.clear(63n,d,Th.grow(d,65n,Z.weight(63n),H.less(d,65n,fit),Unit{}))) :
    {Cmp.is_gt(Z.order(_,False{},d,64n)) == False{} : Bool}
  under(d,64n,H.less(d,65n,fit))

# A path of d calls that may still visit n rows meets the entry condition.
def left_over(d: Nat,+n: Nat) -> {Nat.sub(Nat.add(d,n),d) == n : Nat}:
  match d:
    case 0n:
      match n:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+ +d: left_over(d,n)

def above_zero(d: Nat) -> {Cmp.is_ge(Nat.cmp(d,0n)) == True{} : Bool}:
  match d:
    case 0n: {==}
    case 1n+_: {==}

def positive(+d: Nat,+n: Nat,+room: {Nat.add(d,n) == 65n : Nat}) -> {Cmp.is_ge(Z.compare(d,0n)) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,d),False{},D.clear(63n,d,Th.grow(d,66n,Z.weight(63n),%room : Z.Below(d,1n+_) A.room(d,1n+d,n,Rs.self(d)),Unit{}))) :
    {Cmp.is_ge(Z.order(_,False{},d,0n)) == True{} : Bool}
  above_zero(d)

def required(+es: List<&2,S.Route>,+r: S.Value,+xs: List<&2,List<&2,Nat>>,nodes: Nodes(r,xs),+d: Nat,+i: Nat,
             on: {Cmp.is_ge(Z.compare(d,0n)) == True{} : Bool},sel: V.Sound(True{},Nat.sub(65n,d),es,r,S.enter(S.table(xs),i))) ->
  {T.requires(es,r,S.word(i),S.word(d)) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,S.member(r,4n),S.table(xs),nodes) :
    {S.choose(S.bit(Cmp.is_ge(Z.compare(d,0n))),S.bit(S.walked(True{},Nat.sub(65n,d),es,es,r,S.enter(_,i))),S.bit(False{})) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(d,0n)),True{},on) :
    {S.choose(S.bit(_),S.bit(S.walked(True{},Nat.sub(65n,d),es,es,r,S.enter(S.table(xs),i))),S.bit(False{})) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,S.walked(True{},Nat.sub(65n,d),es,es,r,S.enter(S.table(xs),i)),True{},sel) : {S.bit(_) == S.bit(True{}) : S.Value}
  {==}

def within(+es: List<&2,S.Route>,+r: S.Value,+xs: List<&2,List<&2,Nat>>,nodes: Nodes(r,xs),+n: Nat,+d: Nat,+i: Nat,
           +room: {Nat.add(d,n) == 65n : Nat},+sel: V.Sound(True{},n,es,r,S.enter(S.table(xs),i))) ->
  {T.requires(es,r,S.word(i),S.word(d)) == S.bit(True{}) : S.Value}:
  required(es,r,xs,nodes,d,i,positive(d,n,room),
    %room : V.Sound(True{},Nat.sub(_,d),es,r,S.enter(S.table(xs),i))
    %Equal.sym(Nat,Nat.sub(Nat.add(d,n),d),n,left_over(d,n)) : V.Sound(True{},_,es,r,S.enter(S.table(xs),i))
    sel)

def guarded(+chk: Bool,+condition: S.Value,+v: S.Value,+want: S.Value,
            met: {condition == S.bit(True{}) : S.Value},ok: {v == want : S.Value}) -> {T.guard(chk,condition,v) == want : S.Value}:
  match chk:
    case False{}: ok
    case True{}:
      %Equal.sym(S.Value,condition,S.bit(True{}),met) : {S.choose(_,v,S.Fault{}) == want : S.Value}
      ok

# The answer at one row, given the answer at every row it can reach.
def Answer(+chk: Bool,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat) -> Type:
  {T.trial(chk,f,S.Exact{},record(xs,ys),S.word(i),S.word(d)) == S.bit(T.literal(n,xs,ys,i)) : S.Value}

def reach(+chk: Bool,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat) -> Type:
  @+j: Nat -> @sel: Sound(n,xs,ys,j) -> Answer(chk,n,f,xs,ys,d,j)

# The value of a declaration that the symbol's row selects.
def value(+chk: Bool,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+l: Nat) -> S.Value:
  +r = record(xs,ys)
  T.trial(chk,f,S.Exact{},r,S.widen32(T.column(r,T.row(r,11n,S.word(l)),8n)),S.word(d))

def initial(+chk: Bool,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+l: Nat,
            +on: V.Yes(Nat.is_lt(l,S.rows(ys))),
            +in: V.Yes(Nat.is_lt(S.cell(S.row_at(ys,l),2n),S.rows(xs))),
            sel: Sound(n,xs,ys,T.link(S.row_at(xs,S.cell(S.row_at(ys,l),2n)),8n)),ih: reach(chk,n,f,xs,ys,d)) ->
  {value(chk,f,xs,ys,d,l) == S.bit(T.literal(n,xs,ys,T.link(S.row_at(xs,S.cell(S.row_at(ys,l),2n)),8n))) : S.Value}:
  +r = record(xs,ys)
  +s = S.row_at(ys,l)
  +j = S.cell(s,2n)
  +w = S.cell(S.row_at(xs,j),8n)
  +want = S.bit(T.literal(n,xs,ys,T.link(S.row_at(xs,j),8n)))
  %Equal.sym(Bool,Nat.is_lt(l,S.rows(ys)),True{},on) :
    {T.trial(chk,f,S.Exact{},r,S.widen32(T.column(r,S.within(_,S.Good{S.Row{s}}),8n)),S.word(d)) == want : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},in) :
    {T.trial(chk,f,S.Exact{},r,S.widen32(S.within(_,S.word(w))),S.word(d)) == want : S.Value}
  ih(S.link(True{},w),sel)

# The two operands of a row and its path as a name.
def here(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Data:
  V.Sound(True{},1n+n,routes(),record(xs,ys),S.Found{i,h})

def operand(+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+xs: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+c: Nat,+nodes: Nodes(r,xs),
            +gate: Bool,on: V.Yes(gate),ok: V.Sound(True{},n,es,r,S.depart(gate,[S.Step{4n,c,True{}}],r,True{},S.Found{i,h}))) ->
  V.Sound(True{},n,es,r,S.enter(S.table(xs),T.link(h,c))):
  %nodes : V.Sound(True{},n,es,r,S.enter(_,T.link(h,c)))
  V.back(True{},n,es,r,S.enter(S.member(r,4n),T.link(h,c)),V.taken(True{},n,es,r,[S.Step{4n,c,True{}}],True{},S.Found{i,h},gate,on,ok))

# What the row says about its operands and its path as a name.
def left_of(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Bool:
  S.walked(True{},n,routes(),routes(),record(xs,ys),S.depart(Bool.or(Nat.is_eq(T.link(h,2n),18n),Nat.is_eq(T.link(h,2n),19n)),
    [S.Step{4n,7n,True{}}],record(xs,ys),True{},S.Found{i,h}))

def right_of(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Bool:
  S.walked(True{},n,routes(),routes(),record(xs,ys),S.depart(Nat.is_eq(T.link(h,2n),19n),[S.Step{4n,8n,True{}}],record(xs,ys),True{},S.Found{i,h}))

def name_of(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>) -> Bool:
  S.walked(True{},n,routes(),routes(),record(xs,ys),S.depart(Nat.is_eq(T.link(h,2n),17n),names(),record(xs,ys),True{},S.Found{i,h}))

def parts(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+ok: here(n,xs,ys,i,h)) ->
  V.Yes(left_of(n,xs,ys,i,h)) & V.Yes(right_of(n,xs,ys,i,h)) & V.Yes(name_of(n,xs,ys,i,h)):
  +r = record(xs,ys)
  +a = left_of(n,xs,ys,i,h)
  +b = right_of(n,xs,ys,i,h)
  +c = name_of(n,xs,ys,i,h)
  +more = S.walked(True{},1n+n,binary(),routes(),r,S.Found{i,h})
  +last = S.walked(True{},1n+n,naming(),routes(),r,S.Found{i,h})
  +later = V.second(a,more,ok)
  (V.first(a,more,ok),(V.first(b,last,later),V.first(c,S.walked(True{},1n+n,Nil{},routes(),r,S.Found{i,h}),V.second(b,last,later))))

# A row that is in range, given the answers at its links.
def selected(+chk: Bool,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
             +inside: V.Yes(Nat.is_lt(i,S.rows(xs))),
             +pl: V.Yes(left_of(n,xs,ys,i,S.row_at(xs,i))),+pr: V.Yes(right_of(n,xs,ys,i,S.row_at(xs,i))),+pn: V.Yes(name_of(n,xs,ys,i,S.row_at(xs,i))),
             left: reach(chk,n,f,xs,ys,d),right: reach(chk,n,f,xs,ys,d),ih: reach(chk,n,f,xs,ys,d)) ->
  {T.part(chk,f,S.Exact{},record(xs,ys),S.word(d),T.row(record(xs,ys),4n,S.word(i))) ==
   S.bit(T.answer(xs,ys,S.row_at(xs,i),T.literal(n,xs,ys,T.link(S.row_at(xs,i),7n)),T.literal(n,xs,ys,T.link(S.row_at(xs,i),8n)),
     T.literal(n,xs,ys,T.link(S.row_at(xs,S.cell(S.row_at(ys,T.link(S.row_at(xs,i),11n)),2n)),8n)))) : S.Value}:
  +r = record(xs,ys)
  +h = S.row_at(xs,i)
  +l = T.link(h,11n)
  +s = S.row_at(ys,l)
  +j = S.cell(s,2n)
  +kind = T.link(h,2n)
  +op = S.cell(h,0n)
  +a = T.literal(n,xs,ys,T.link(h,7n))
  +b = T.literal(n,xs,ys,T.link(h,8n))
  +c = T.literal(n,xs,ys,T.link(S.row_at(xs,j),8n))
  +v = value(chk,f,xs,ys,d,l)
  +want = S.bit(T.answer(xs,ys,h,a,b,c))
  +last = S.choose(S.choose(S.bit(Nat.is_eq(kind,17n)),S.bit(Cmp.is_ge(Z.compare32(S.cell(h,11n),0n))),S.bit(False{})),
    bound(r,T.row(r,11n,S.word(l)),v),S.bit(False{}))
  +k12 = Nat.is_eq(kind,12n)
  +k18 = Nat.is_eq(kind,18n)
  +k19 = Nat.is_eq(kind,19n)
  +o22 = Nat.is_eq(op,22n)
  +o48 = Nat.is_eq(op,48n)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
    {T.part(chk,f,S.Exact{},r,S.word(d),S.within(_,S.Good{S.Row{h}})) == want : S.Value}
  ladder(k12,k18,o22,o48,k19,T.trial(chk,f,S.Exact{},r,S.word(T.link(h,7n)),S.word(d)),T.trial(chk,f,S.Exact{},r,S.word(T.link(h,8n)),S.word(d)),a,b,
    Bool.pick(Bool,Bool.and(Nat.is_eq(kind,17n),Bool.not(T.negative(l))),Bool.and(T.fixed(xs,s),c),False{}),last,
    on => left(T.link(h,7n),operand(n,routes(),r,xs,i,h,7n,{==},Bool.or(k18,k19),on,pl)),on => right(T.link(h,8n),operand(n,routes(),r,xs,i,h,8n,{==},k19,on,pr)),
    named(n,Nat.is_eq(kind,17n),xs,ys,h,v,c,
      on => V.taken(True{},n,routes(),r,names(),True{},S.Found{i,h},Nat.is_eq(kind,17n),on,pn),
      on => low => in => sel => initial(chk,n,f,xs,ys,d,l,on,in,sel,ih)))

def split(+chk: Bool,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          +inside: V.Yes(Nat.is_lt(i,S.rows(xs))),
          paths: V.Yes(left_of(n,xs,ys,i,S.row_at(xs,i))) & V.Yes(right_of(n,xs,ys,i,S.row_at(xs,i))) & V.Yes(name_of(n,xs,ys,i,S.row_at(xs,i))),
          left: reach(chk,n,f,xs,ys,d),right: reach(chk,n,f,xs,ys,d),ih: reach(chk,n,f,xs,ys,d)) ->
  {T.part(chk,f,S.Exact{},record(xs,ys),S.word(d),T.row(record(xs,ys),4n,S.word(i))) ==
   S.bit(T.answer(xs,ys,S.row_at(xs,i),T.literal(n,xs,ys,T.link(S.row_at(xs,i),7n)),T.literal(n,xs,ys,T.link(S.row_at(xs,i),8n)),
     T.literal(n,xs,ys,T.link(S.row_at(xs,S.cell(S.row_at(ys,T.link(S.row_at(xs,i),11n)),2n)),8n)))) : S.Value}:
  match paths:
    case (pl,pr,pn): selected(chk,n,f,xs,ys,d,i,inside,pl,pr,pn,left,right,ih)

def entered(+chk: Bool,+n: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
            +no: {T.negative(i) == False{} : Bool},+sel: Sound(1n+n,xs,ys,i),
            left: reach(chk,n,f,xs,ys,d),right: reach(chk,n,f,xs,ys,d),ih: reach(chk,n,f,xs,ys,d)) ->
  {T.part(chk,f,S.Exact{},record(xs,ys),S.word(d),T.row(record(xs,ys),4n,S.word(i))) ==
   S.bit(T.answer(xs,ys,S.row_at(xs,i),T.literal(n,xs,ys,T.link(S.row_at(xs,i),7n)),T.literal(n,xs,ys,T.link(S.row_at(xs,i),8n)),
     T.literal(n,xs,ys,T.link(S.row_at(xs,S.cell(S.row_at(ys,T.link(S.row_at(xs,i),11n)),2n)),8n)))) : S.Value}:
  +r = record(xs,ys)
  +h = S.row_at(xs,i)
  +in = Nat.is_lt(i,S.rows(xs))
  +inside = beyond(T.negative(i),in,V.arrived(True{},1n+n,routes(),r,T.negative(i),in,i,h,sel),no)
  split(chk,n,f,xs,ys,d,i,inside,parts(n,xs,ys,i,h,V.present(True{},1n+n,routes(),r,T.negative(i),in,i,h,no,inside,sel)),left,right,ih)

def limit(+d: Nat,room: {Nat.add(d,0n) == 65n : Nat}) -> V.Yes(past(d)):
  %Equal.sym(Nat,d,65n,%A.right_zero(d) : {_ == 65n : Nat} room) : V.Yes(past(_))
  %Equal.sym(Bool,Z.high(63n,65n),False{},D.clear(63n,65n,Unit{})) : V.Yes(Cmp.is_gt(Z.order(_,False{},65n,64n)))
  {==}

def longer(+d: Nat,+k: Nat,room: {Nat.add(d,1n+k) == 65n : Nat}) -> {Nat.add(1n+d,k) == 65n : Nat}:
  %A.right_succ(d,k) : {_ == 65n : Nat}
  room

def beyond_limit(+chk: Bool,+x: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,over: V.Yes(past(d)),
                 met: {T.requires(routes(),record(xs,ys),S.word(i),S.word(d)) == S.bit(True{}) : S.Value}) ->
  Answer(chk,0n,1n+x,xs,ys,d,i):
  +r = record(xs,ys)
  +v = T.part(chk,x,S.Exact{},r,T.next(S.word(d),S.Exact{}),T.row(r,4n,S.word(i)))
  guarded(chk,T.requires(routes(),r,S.word(i),S.word(d)),T.stops(S.Exact{},S.word(i),S.word(d),S.bit(True{}),v),S.bit(False{}),met,
    stopped(T.negative(i),past(d),v,over))

def last(+chk: Bool,+x: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
         +room: {Nat.add(d,0n) == 65n : Nat},+sel: Sound(0n,xs,ys,i)) -> Answer(chk,0n,1n+x,xs,ys,d,i):
  beyond_limit(chk,x,xs,ys,d,i,limit(d,room),within(routes(),record(xs,ys),xs,{==},0n,d,i,room,sel))

def again(+chk: Bool,+k: Nat,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          met: {T.requires(routes(),record(xs,ys),S.word(i),S.word(d)) == S.bit(True{}) : S.Value},
          +fit: V.Yes(Nat.is_lt(d,65n)),+sel: Sound(1n+k,xs,ys,i),
          left: reach(chk,k,f,xs,ys,1n+d),right: reach(chk,k,f,xs,ys,1n+d),ih: reach(chk,k,f,xs,ys,1n+d)) ->
  Answer(chk,1n+k,1n+f,xs,ys,d,i):
  +r = record(xs,ys)
  +h = S.row_at(xs,i)
  +e : Nat = 1n+d
  +over = S.choose(S.bit(T.negative(i)),S.bit(True{}),S.bit(past(d)))
  +want = S.bit(T.literal(1n+k,xs,ys,i))
  guarded(chk,T.requires(routes(),r,S.word(i),S.word(d)),
    S.choose(over,S.bit(False{}),T.part(chk,f,S.Exact{},r,T.next(S.word(d),S.Exact{}),T.row(r,4n,S.word(i)))),want,met,
    %Equal.sym(S.Value,T.next(S.word(d),S.Exact{}),S.word(e),deeper(d,fit)) :
      {S.choose(over,S.bit(False{}),T.part(chk,f,S.Exact{},r,_,T.row(r,4n,S.word(i)))) == want : S.Value}
    gate(T.negative(i),past(d),T.part(chk,f,S.Exact{},r,S.word(e),T.row(r,4n,S.word(i))),
      T.answer(xs,ys,h,T.literal(k,xs,ys,T.link(h,7n)),T.literal(k,xs,ys,T.link(h,8n)),
        T.literal(k,xs,ys,T.link(S.row_at(xs,S.cell(S.row_at(ys,T.link(h,11n)),2n)),8n))),
      shallower(d,fit),
      no => entered(chk,k,f,xs,ys,e,i,no,sel,left,right,ih)))

def total(+chk: Bool,n: Nat,+x: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,
          room: {Nat.add(d,n) == 65n : Nat},+sel: Sound(n,xs,ys,i)) ->
  Answer(chk,n,1n+Nat.add(n,x),xs,ys,d,i):
  match n:
    case 0n: last(chk,x,xs,ys,d,i,room,sel)
    case 1n+ +k:
      +room = room
      +more = longer(d,k,room)
      again(chk,k,1n+Nat.add(k,x),xs,ys,d,i,within(routes(),record(xs,ys),xs,{==},1n+k,d,i,room,sel),shallow(d,k,room),sel,
        +j => +in => total(chk,k,x,xs,ys,1n+d,j,more,in),+j => +in => total(chk,k,x,xs,ys,1n+d,j,more,in),
        +j => +in => total(chk,k,x,xs,ys,1n+d,j,more,in))

# The query starts with calls to spare, whatever the depth.
def filled(d: Nat,b: Nat,fit: V.Yes(Nat.is_lt(d,1n+b))) -> {Nat.add(d,Nat.sub(b,d)) == b : Nat}:
  match d b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ +d 0n: Empty.absurd({Nat.add(1n+d,Nat.sub(0n,1n+d)) == 0n : Nat},none(d,H.less(d,0n,fit)))
    case 1n+ +d 1n+ +b:
      %filled(d,b,fit) : {1n+Nat.add(d,Nat.sub(b,d)) == 1n+_ : Nat}
      {==}

def spent(d: Nat,b: Nat,no: {Nat.is_lt(d,b) == False{} : Bool}) -> {Nat.sub(b,d) == 0n : Nat}:
  match d b:
    case 0n 0n: {==}
    case 1n+_ 0n: {==}
    case 0n 1n+ +b: Empty.absurd({1n+b == 0n : Nat},V.never(Equal.sym(Bool,True{},False{},no)))
    case 1n+ +d 1n+ +b: spent(d,b,no)

def above(d: Nat,b: Nat,no: {Nat.is_lt(d,1n+b) == False{} : Bool}) -> {Cmp.is_gt(Nat.cmp(d,b)) == True{} : Bool}:
  match d b:
    case 0n +b: Empty.absurd({Cmp.is_gt(Nat.cmp(0n,b)) == True{} : Bool},V.never(Equal.sym(Bool,True{},False{},no)))
    case 1n+_ 0n: {==}
    case 1n+ +d 1n+ +b: above(d,b,no)

def exceeded(+d: Nat,sign: Bool,on: {Cmp.is_ge(Z.order(sign,False{},d,0n)) == True{} : Bool},
             no: {Nat.is_lt(d,65n) == False{} : Bool}) -> V.Yes(Cmp.is_gt(Z.order(sign,False{},d,64n))):
  match sign:
    case True{}: on
    case False{}: above(d,64n,no)

def later(+d: Nat,at: V.Yes(Nat.is_lt(d,65n))) -> V.Yes(Nat.is_lt(d,66n)):
  Rs.smaller(d,66n,Th.grow(d,65n,66n,H.less(d,65n,at),Unit{}))

# A query at any depth gets the same number of calls. The number stays a
# variable, because a proof that compares constants would unroll it.
def refilled(+d: Nat,+f: Nat,at: V.Yes(Nat.is_lt(d,65n)),size: {65n == f : Nat}) -> {Nat.add(Nat.sub(65n,d),d) == f : Nat}:
  Equal.trans(Nat,Nat.add(Nat.sub(65n,d),d),Nat.add(d,Nat.sub(65n,d)),f,A.swap(Nat.sub(65n,d),d),
    Equal.trans(Nat,Nat.add(d,Nat.sub(65n,d)),65n,f,filled(d,65n,later(d,at)),size))

def before(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: k

def fewer(+f: Nat,size: {66n == 1n+f : Nat}) -> {65n == f : Nat}:
  %size : {65n == before(_) : Nat}
  {==}

def Called(n: Nat) -> Type:
  match n:
    case 0n: Empty
    case 1n+_: Unit

def no_calls(size: {66n == 0n : Nat}) -> Empty:
  %size : Called(_)
  Unit{}

def within_limit(+chk: Bool,low: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,+f: Nat,size: {65n == f : Nat},
                 +at: {Nat.is_lt(d,65n) == low : Bool},+on: {Cmp.is_ge(Z.compare(d,0n)) == True{} : Bool},
                 +sel: Sound(Nat.sub(65n,d),xs,ys,i)) -> Answer(chk,Nat.sub(65n,d),1n+f,xs,ys,d,i):
  match low:
    case True{}:
      +n = Nat.sub(65n,d)
      %refilled(d,f,at,size) : Answer(chk,n,1n+_,xs,ys,d,i)
      total(chk,n,d,xs,ys,d,i,filled(d,65n,later(d,at)),sel)
    case False{}:
      %Equal.sym(Nat,Nat.sub(65n,d),0n,spent(d,65n,at)) : Answer(chk,_,1n+f,xs,ys,d,i)
      beyond_limit(chk,f,xs,ys,d,i,exceeded(d,Z.high(63n,d),on,at),required(routes(),record(xs,ys),xs,{==},d,i,on,sel))

def anywhere(+chk: Bool,+low: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,+i: Nat,n: Nat,+size: {66n == n : Nat},
             +at: {Nat.is_lt(d,65n) == low : Bool},+on: {Cmp.is_ge(Z.compare(d,0n)) == True{} : Bool},
             +sel: Sound(Nat.sub(65n,d),xs,ys,i)) -> Answer(chk,Nat.sub(65n,d),n,xs,ys,d,i):
  match n:
    case 0n: Empty.absurd(Answer(chk,Nat.sub(65n,d),0n,xs,ys,d,i),no_calls(size))
    case 1n+ +f: within_limit(chk,low,xs,ys,d,i,f,fewer(f,size),at,on,sel)

# The number of calls of a query, in the source and in the Wasm.
def waited(x: Nat,+n: Nat) -> {n == S.after_known(x,n) : Nat}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def counted(+i: Nat) -> {66n == S.allowed(64n,S.word(i)) : Nat}:
  waited(i,66n)
