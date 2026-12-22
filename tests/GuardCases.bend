import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Complement.bend as P
import ./Goose.bend as G
import ./GuardRule.bend as R
import ./ImageRule.bend as I
import ./SizeClass.bend as D
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z

def accepted(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,b: Bool) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,0n),S.Exact{}) == S.bit(b) : S.Value}

# The relative reference points back to root type zero. Its length
# width is positive, its pool is negative and bit one is clear.
def ref(sentinel: Nat) -> List<&2,Nat>:
  [7n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n,0n,sentinel]

def types(t: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  [[8n,0n,0n,0n],[5n,6n,0n,0n,0n,0n,0n,0n,0n,1n],t]

# The root declares two fields. The last is a variable byte array.
# The first can be a scalar, a self-reference or padding with a bad type.
def root() -> List<&2,Nat>:
  [0n,0n,0n,0n,1n]

def fields(flags: Nat,child: Nat,last: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,flags,0n,0n,0n,0n,2n,0n,0n,0n,child],
   [0n,0n,0n,0n,0n,0n,last,0n,0n,0n,1n]]

def absent() -> accepted([],types([3n]),False{}):
  {==}

def cycle() -> accepted(root() <> fields(0n,2n,1n),types([3n]),False{}):
  {==}

def shape() -> S.Layout:
  S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n}

def arrays() -> S.Arrays:
  S.Elements{0n,5n,9n,1n,2n,2n,1n}

def layout(+t: List<&2,Nat>,s: S.Schedule,xs: List<&2,List<&2,Nat>>,v: S.Value) -> Bool:
  S.layout(s,shape(),xs,types(t),v)

def image(+t: List<&2,Nat>,s: S.Schedule,xs: List<&2,List<&2,Nat>>,v: S.Value) -> Bool:
  S.image(s,shape(),arrays(),xs,types(t),v)

def active(flags: Nat) -> Bool:
  Nat.is_eq(B.single(19n,flags),0n)

def live(i: Nat) -> Bool:
  Cmp.is_ge(Z.compare(i,0n))

def finish(+xs: List<&2,List<&2,Nat>>,+i: Nat,child: @+v: S.Value -> Bool,rest: @+v: S.Value -> Bool,
           stop: {live(i) == False{} : Bool}) ->
  {S.layout_links(shape(),xs,i,child,rest) == True{} : Bool}:
  +row = S.row_at(xs,i)
  +sub = Bool.pick(Bool,active(S.cell(row,1n)),child(S.word(S.link(True{},S.cell(row,10n)))),True{})
  +tail = rest(S.word(S.link(True{},S.cell(row,6n))))
  %Equal.sym(Bool,live(i),False{},stop) :
    {Bool.pick(Bool,_,Bool.and(Nat.is_lt(i,S.rows(xs)),Bool.and(sub,tail)),True{}) == True{} : Bool}
  {==}

def first(+flags: Nat,+sub: Bool,+tail: Bool,
          valid: {Bool.pick(Bool,active(flags),sub,True{}) == True{} : Bool},
          stop: {tail == True{} : Bool}) ->
  {Bool.and(Bool.pick(Bool,active(flags),sub,True{}),tail) == True{} : Bool}:
  %Equal.sym(Bool,Bool.pick(Bool,active(flags),sub,True{}),True{},valid) :
    {Bool.and(_,tail) == True{} : Bool}
  stop

def allowed(+t: List<&2,Nat>,+row: List<&2,Nat>,+rest: List<&2,List<&2,Nat>>,
            a: {layout(t,S.schedule(4n,2n+S.rows(rest)),row <> rest,S.word(0n)) == True{} : Bool},
            b: {image(t,S.schedule(4n,3n+S.rows(rest)),row <> rest,S.word(0n)) == True{} : Bool}) ->
  accepted(row <> rest,types(t),True{}):
  +xs : List<&2,List<&2,Nat>> = row <> rest
  +out = image(t,S.schedule(4n,3n+S.rows(rest)),xs,S.word(0n))
  %Equal.sym(Bool,layout(t,S.schedule(4n,2n+S.rows(rest)),xs,S.word(0n)),True{},a) :
    {S.choose(S.bit(_),S.bit(out),S.bit(False{})) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,out,True{},b) : {S.bit(_) == S.bit(True{}) : S.Value}
  {==}

def layout_chain(+t: List<&2,Nat>,+flags: Nat,+child: Nat,+last: Nat,
                 stop: {live(S.link(True{},last)) == False{} : Bool},
                 valid: {Bool.pick(Bool,active(flags),layout(t,S.schedule(3n,4n),root() <> fields(flags,child,last),S.word(S.link(True{},child))),True{}) == True{} : Bool}) ->
  {layout(t,S.schedule(4n,2n+S.rows(fields(flags,child,last))),root() <> fields(flags,child,last),S.word(0n)) == True{} : Bool}:
  +xs : List<&2,List<&2,Nat>> = root() <> fields(flags,child,last)
  +s = S.schedule(3n,4n)
  +i = S.link(True{},last)
  first(flags,layout(t,s,xs,S.word(S.link(True{},child))),layout(t,S.passes(2n,s),xs,S.word(i)),valid,
    finish(xs,i,+v => layout(t,s,xs,v),+v => layout(t,S.passes(1n,s),xs,v),stop))

def image_chain(+t: List<&2,Nat>,+flags: Nat,+child: Nat,+last: Nat,
                stop: {live(S.link(True{},last)) == False{} : Bool},
                valid: {Bool.pick(Bool,active(flags),image(t,S.schedule(3n,5n),root() <> fields(flags,child,last),S.word(S.link(True{},child))),True{}) == True{} : Bool}) ->
  {image(t,S.schedule(4n,3n+S.rows(fields(flags,child,last))),root() <> fields(flags,child,last),S.word(0n)) == True{} : Bool}:
  +xs : List<&2,List<&2,Nat>> = root() <> fields(flags,child,last)
  +s = S.schedule(3n,5n)
  +i = S.link(True{},last)
  first(flags,image(t,s,xs,S.word(S.link(True{},child))),image(t,S.passes(2n,s),xs,S.word(i)),valid,
    finish(xs,i,+v => image(t,s,xs,v),+v => image(t,S.passes(1n,s),xs,v),stop))

def chain(+t: List<&2,Nat>,+flags: Nat,+child: Nat,+last: Nat,
          +stop: {live(S.link(True{},last)) == False{} : Bool},
          left: {Bool.pick(Bool,active(flags),layout(t,S.schedule(3n,4n),root() <> fields(flags,child,last),S.word(S.link(True{},child))),True{}) == True{} : Bool},
          right: {Bool.pick(Bool,active(flags),image(t,S.schedule(3n,5n),root() <> fields(flags,child,last),S.word(S.link(True{},child))),True{}) == True{} : Bool}) ->
  accepted(root() <> fields(flags,child,last),types(t),True{}):
  allowed(t,root(),fields(flags,child,last),layout_chain(t,flags,child,last,stop,left),image_chain(t,flags,child,last,stop,right))

# Use signed -1 as the terminating link. Keep the widths symbolic while
# proving the sign to avoid normalizing a 64-bit unary natural.
def minus_one(+n: Nat,+extra: Nat) ->
  {Z.high(Nat.add(n,extra),B.extend(n,extra,P.word(1n+n,True{},0n))) == True{} : Bool}:
  +x = P.word(1n+n,True{},0n)
  +m = Nat.add(n,extra)
  %Equal.sym(Bool,Z.high(n,x),True{},P.sign(n,True{},0n,Unit{})) :
    {Z.high(m,B.fill(_,1n+n,extra,x)) == True{} : Bool}
  %Equal.sym(Nat,B.fill(True{},1n+n,extra,x),P.word(1n+m,True{},0n),P.widen(1n+n,extra,True{},0n,Unit{})) :
    {Z.high(m,_) == True{} : Bool}
  P.sign(m,True{},0n,Unit{})

def negative(+i: Nat,sign: {Z.high(63n,i) == True{} : Bool}) ->
  {live(i) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,i),True{},sign) : {Cmp.is_ge(Z.order(_,False{},i,0n)) == False{} : Bool}
  {==}

def signed(+k: Nat,+extra: Nat,+x: Nat,
           key: {k == 31n : Nat},wide: {extra == 32n : Nat},
           eq: {x == P.word(1n+k,True{},0n) : Nat}) -> {live(S.link(True{},x)) == False{} : Bool}:
  negative(S.link(True{},x),
    %key : {Z.high(Nat.add(_,32n),B.extend(_,32n,x)) == True{} : Bool}
    %wide : {Z.high(Nat.add(k,_),B.extend(k,_,x)) == True{} : Bool}
    %Equal.sym(Nat,x,P.word(1n+k,True{},0n),eq) : {Z.high(Nat.add(k,extra),B.extend(k,extra,_)) == True{} : Bool}
    minus_one(k,extra))

def unshift(+n: Nat) -> {B.high(n,B.shift(n,1n)) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +x = B.shift(k,1n)
      %Equal.sym(Nat,B.half(Z.twice(x)),x,B.halve(x)) : {B.high(k,_) == 1n : Nat}
      unshift(k)

def padding(+f: Nat,shifted: {B.high(19n,f) == 1n : Nat}) -> {active(f) == False{} : Bool}:
  %Equal.sym(Nat,B.high(19n,f),1n,shifted) :
    {Nat.is_eq(B.place(19n,B.odd(_)),0n) == False{} : Bool}
  {==}

def skipped(+flags: Nat,+child: Bool,pad: {active(flags) == False{} : Bool}) ->
  {Bool.pick(Bool,active(flags),child,True{}) == True{} : Bool}:
  %Equal.sym(Bool,active(flags),False{},pad) : {Bool.pick(Bool,_,child,True{}) == True{} : Bool}
  {==}

def padded(+flags: Nat,+last: Nat,+pad: {active(flags) == False{} : Bool},
           stop: {live(S.link(True{},last)) == False{} : Bool}) ->
  accepted(root() <> fields(flags,9n,last),types([3n]),True{}):
  +xs : List<&2,List<&2,Nat>> = root() <> fields(flags,9n,last)
  chain([3n],flags,9n,last,stop,
    skipped(flags,layout([3n],S.schedule(3n,4n),xs,S.word(S.link(True{},9n))),pad),
    skipped(flags,image([3n],S.schedule(3n,5n),xs,S.word(S.link(True{},9n))),pad))

# Clearing bit 19 on the padded case exposes the bad type index.
def missing(+last: Nat) -> accepted(root() <> fields(0n,9n,last),types([3n]),False{}):
  {==}

def Examples() -> Type:
  &last: Nat -> &flags: Nat -> {last == P.word(32n,True{},0n) : Nat} & {flags == B.shift(19n,1n) : Nat} &
    accepted(root() <> fields(0n,2n,last),types([3n]),True{}) &
    accepted(root() <> fields(flags,9n,last),types([3n]),True{}) &
    accepted(root() <> fields(0n,9n,last),types([3n]),False{})

def cases(+last: Nat,+flags: Nat,end: {last == P.word(32n,True{},0n) : Nat},flag: {flags == B.shift(19n,1n) : Nat},
          +stop: {live(S.link(True{},last)) == False{} : Bool},pad: {active(flags) == False{} : Bool}) -> Examples():
  (last,flags,end,flag,chain([3n],0n,2n,last,stop,{==},{==}),padded(flags,last,pad,stop),missing(last))

def witnesses() -> Examples():
  +x = P.word(32n,True{},0n)
  +f = B.shift(19n,1n)
  cases(x,f,{==},{==},signed(31n,32n,x,{==},{==},{==}),padding(f,unshift(19n)))

# A negative declaration can end the size query, but the guarded
# scan itself must reject that sentinel before indexing a node.
def reject(+b: Bool) ->
  {S.choose(S.bit(b),S.bit(False{}),S.bit(False{})) == S.bit(False{}) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def undeclared(+d: Nat,stop: {live(d) == False{} : Bool}) ->
  accepted([root()],[[8n,0n,0n,d]],False{}):
  +xs : List<&2,List<&2,Nat>> = [root()]
  +ys : List<&2,List<&2,Nat>> = [[8n,0n,0n,d]]
  +a = S.layout(S.schedule(2n,2n),shape(),xs,ys,S.word(0n))
  +b = S.image(S.schedule(2n,3n),shape(),arrays(),xs,ys,S.word(0n))
  %Equal.sym(Bool,live(d),False{},stop) :
    {S.choose(S.bit(a),S.binary(S.And{},S.Exact{},S.choose(S.bit(_),S.bit(Nat.is_lt(d,1n)),S.bit(False{})),S.bit(b)),
              S.bit(False{})) == S.bit(False{}) : S.Value}
  reject(a)

def negative_declaration() -> accepted([root()],[[8n,0n,0n,P.word(64n,True{},0n)]],False{}):
  +d = P.word(64n,True{},0n)
  undeclared(d,negative(d,P.sign(63n,True{},0n,Unit{})))

# Follow the two actual scan transitions. The reference must set self,
# then only the byte array with a negative successor can set text.
def self_ref(+d: Nat,sign: {Z.high(63n,d) == True{} : Bool}) ->
  {R.reference(ref(d),0n) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,d),True{},sign) :
    {Bool.and(Cmp.is_lt(Z.order(_,False{},d,0n)),True{}) == True{} : Bool}
  {==}

def self_step(+t: List<&2,Nat>,hit: {R.reference(t,0n) == True{} : Bool}) ->
  {R.choose(t,0n,2n,False{},False{}) == R.Advance{True{},False{}} : R.Action}:
  +other = Bool.pick(R.Action,R.terminal(t,2n),R.Advance{False{},True{}},
    Bool.pick(R.Action,R.invalid(t),R.Break{},R.Advance{False{},False{}}))
  %Equal.sym(Bool,R.reference(t,0n),True{},hit) :
    {Bool.pick(R.Action,_,R.Advance{True{},False{}},other) == R.Advance{True{},False{}} : R.Action}
  {==}

def terminal_step(+d: Nat,+j: Nat,stop: {live(j) == False{} : Bool}) ->
  {R.choose(S.row_at(types(ref(d)),1n),0n,j,True{},False{}) == R.Advance{True{},True{}} : R.Action}:
  %Z.reverse(Z.compare(j,0n)) :
    {Bool.pick(R.Action,_,R.Advance{True{},True{}},R.Break{}) == R.Advance{True{},True{}} : R.Action}
  %Equal.sym(Bool,live(j),False{},stop) :
    {Bool.pick(R.Action,Bool.not(_),R.Advance{True{},True{}},R.Break{}) == R.Advance{True{},True{}} : R.Action}
  {==}

def done(+d: Nat,+xs: List<&2,List<&2,Nat>>,+j: Nat,stop: {live(j) == False{} : Bool}) ->
  {R.walk(2n,xs,types(ref(d)),0n,j,True{},True{}) == Some{True{}} : Maybe<&2,Bool>}:
  +row = S.row_at(xs,j)
  +next = R.resume(R.visit(types(ref(d)),row,0n,True{},True{}),D.wide(row,6n),
    +k => +a => +b => R.walk(1n,xs,types(ref(d)),0n,k,a,b))
  %Equal.sym(Bool,live(j),False{},stop) :
    {I.pick(_,I.pick(Nat.is_lt(j,S.rows(xs)),next,None{}),Some{True{}}) == Some{True{}} : Maybe<&2,Bool>}
  {==}

def scan(+d: Nat,+last: Nat,sign: {Z.high(63n,d) == True{} : Bool},+stop: {live(S.link(True{},last)) == False{} : Bool}) ->
  {R.scan(root() <> fields(0n,2n,last),types(ref(d)),0n) == Some{True{}} : Maybe<&2,Bool>}:
  +xs : List<&2,List<&2,Nat>> = root() <> fields(0n,2n,last)
  +j = S.link(True{},last)
  +self = R.choose(ref(d),0n,2n,False{},False{})
  +text = R.choose(S.row_at(types(ref(d)),1n),0n,j,True{},False{})
  %Equal.sym(R.Action,self,R.Advance{True{},False{}},self_step(ref(d),self_ref(d,sign))) :
    {R.resume(_,2n,+k => +a => +b => R.walk(3n,xs,types(ref(d)),0n,k,a,b)) == Some{True{}} : Maybe<&2,Bool>}
  %Equal.sym(R.Action,text,R.Advance{True{},True{}},terminal_step(d,j,stop)) :
    {R.resume(_,j,+k => +a => +b => R.walk(2n,xs,types(ref(d)),0n,k,a,b)) == Some{True{}} : Maybe<&2,Bool>}
  done(d,xs,j,stop)

def Positive() -> Type:
  &last: Nat -> &pool: Nat -> {last == P.word(32n,True{},0n) : Nat} & {pool == P.word(64n,True{},0n) : Nat} &
    accepted(root() <> fields(0n,2n,last),types(ref(pool)),True{}) &
    {R.scan(root() <> fields(0n,2n,last),types(ref(pool)),0n) == Some{True{}} : Maybe<&2,Bool>}

def positive(+last: Nat,+d: Nat,end: {last == P.word(32n,True{},0n) : Nat},pool: {d == P.word(64n,True{},0n) : Nat},
             +stop: {live(S.link(True{},last)) == False{} : Bool},sign: {Z.high(63n,d) == True{} : Bool}) -> Positive():
  (last,d,end,pool,chain(ref(d),0n,2n,last,stop,{==},{==}),scan(d,last,sign,stop))

def admitted_self_reference() -> Positive():
  +x = P.word(32n,True{},0n)
  +d = P.word(64n,True{},0n)
  positive(x,d,{==},{==},signed(31n,32n,x,{==},{==},{==}),P.sign(63n,True{},0n,Unit{}))
