import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Complement.bend as P
import ./Goose.bend as G
import ./GuardRule.bend as R
import ./ImageRule.bend as I
import ./ImageTypeRule.bend as X
import ./Requires.bend as Q
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

def admitted(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,b: Bool) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,0n),S.Exact{}) == S.bit(b) : S.Value}

# Key 0 is a growing array. Its own memo says false. Key 1 is the
# record with a cached size class of one. Its two fields are a relative
# link to itself and a terminal variable byte array, at keys 2 and 3.
def ref(pool: Nat) -> List<&2,Nat>:
  [7n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n,0n,pool]

def types(key: Nat,pool: Nat,bits: Nat) -> List<&2,List<&2,Nat>>:
  [S.set_cell([5n,key,0n,0n,0n,0n,0n,0n,0n,3n],25n,16n),
   S.set_cell(S.set_cell([8n,0n,0n,0n],24n,1n),25n,bits),
   ref(pool),[5n,6n,0n,0n,0n,0n,0n,0n,0n,1n]]

def root() -> List<&2,Nat>:
  [0n,0n,0n,0n,1n]

def fields(child: Nat,last: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,0n,0n,0n,0n,2n,0n,0n,0n,child],
   [0n,0n,0n,0n,0n,0n,last,0n,0n,0n,3n]]

# Keep the same invalid declaration and change only the selected key.
def absent() -> admitted([],types(1n,0n,2n),False{}):
  {==}

def unselected() -> admitted([],types(3n,0n,2n),True{}):
  {==}

# A stale hit must not relax the selected declaration check.
def cached_absent() -> admitted([],types(1n,0n,18n),False{}):
  {==}

def bad_child(+last: Nat,+pool: Nat) ->
  admitted(root() <> fields(9n,last),types(1n,pool,2n),False{}):
  {==}

def shape() -> S.Layout:
  S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n}

def arrays() -> S.Arrays:
  S.Elements{0n,5n,9n,1n,2n,2n,1n}

def layout(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,v: S.Value) -> Bool:
  S.layout(s,shape(),xs,ys,v)

def image(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,v: S.Value) -> Bool:
  S.image(s,shape(),arrays(),xs,ys,v)

def live(i: Nat) -> Bool:
  Cmp.is_ge(Z.compare(i,0n))

# Both graph checks terminate when the widened link is negative.
def finish(+xs: List<&2,List<&2,Nat>>,+i: Nat,child: @+v: S.Value -> Bool,rest: @+v: S.Value -> Bool,
           stop: {live(i) == False{} : Bool}) ->
  {S.layout_links(shape(),xs,i,child,rest) == True{} : Bool}:
  +row = S.row_at(xs,i)
  +sub = Bool.pick(Bool,D.active(row),child(S.word(D.wide(row,10n))),True{})
  +tail = rest(S.word(D.wide(row,6n)))
  %Equal.sym(Bool,live(i),False{},stop) :
    {Bool.pick(Bool,_,Bool.and(Nat.is_lt(i,S.rows(xs)),Bool.and(sub,tail)),True{}) == True{} : Bool}
  {==}

def allowed(+row: List<&2,Nat>,+rest: List<&2,List<&2,Nat>>,+d: Nat,+bits: Nat,
            a: {layout(S.schedule(5n,2n+S.rows(rest)),row <> rest,types(1n,d,bits),S.word(1n)) == True{} : Bool},
            b: {image(S.schedule(5n,3n+S.rows(rest)),row <> rest,types(1n,d,bits),S.word(1n)) == True{} : Bool}) ->
  admitted(row <> rest,types(1n,d,bits),True{}):
  +xs : List<&2,List<&2,Nat>> = row <> rest
  +ys = types(1n,d,bits)
  +out = image(S.schedule(5n,3n+S.rows(rest)),xs,ys,S.word(1n))
  %Equal.sym(Bool,layout(S.schedule(5n,2n+S.rows(rest)),xs,ys,S.word(1n)),True{},a) :
    {S.choose(S.bit(_),S.bit(out),S.bit(False{})) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,out,True{},b) : {S.bit(_) == S.bit(True{}) : S.Value}
  {==}

def layout_chain(+d: Nat,+bits: Nat,+last: Nat,stop: {live(S.link(True{},last)) == False{} : Bool}) ->
  {layout(S.schedule(5n,2n+S.rows(fields(2n,last))),root() <> fields(2n,last),types(1n,d,bits),S.word(1n)) == True{} : Bool}:
  +xs : List<&2,List<&2,Nat>> = root() <> fields(2n,last)
  +ys = types(1n,d,bits)
  +s = S.schedule(4n,4n)
  finish(xs,S.link(True{},last),+v => layout(s,xs,ys,v),+v => layout(S.passes(1n,s),xs,ys,v),stop)

def image_chain(+d: Nat,+bits: Nat,+last: Nat,stop: {live(S.link(True{},last)) == False{} : Bool}) ->
  {image(S.schedule(5n,3n+S.rows(fields(2n,last))),root() <> fields(2n,last),types(1n,d,bits),S.word(1n)) == True{} : Bool}:
  +xs : List<&2,List<&2,Nat>> = root() <> fields(2n,last)
  +ys = types(1n,d,bits)
  +s = S.schedule(4n,5n)
  finish(xs,S.link(True{},last),+v => image(s,xs,ys,v),+v => image(S.passes(1n,s),xs,ys,v),stop)

def admitted_chain(+d: Nat,+bits: Nat,+last: Nat,+stop: {live(S.link(True{},last)) == False{} : Bool}) ->
  admitted(root() <> fields(2n,last),types(1n,d,bits),True{}):
  allowed(root(),fields(2n,last),d,bits,layout_chain(d,bits,last,stop),image_chain(d,bits,last,stop))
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

# The active reference points at the selected element key (1), not
# at the growing array (0). Its pool sentinel is a signed i64 -1.
def self_ref(+d: Nat,sign: {Z.high(63n,d) == True{} : Bool}) ->
  {R.reference(ref(d),1n) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,d),True{},sign) :
    {Bool.and(Cmp.is_lt(Z.order(_,False{},d,0n)),True{}) == True{} : Bool}
  {==}

def self_step(+t: List<&2,Nat>,hit: {R.reference(t,1n) == True{} : Bool}) ->
  {R.choose(t,1n,2n,False{},False{}) == R.Advance{True{},False{}} : R.Action}:
  +other = Bool.pick(R.Action,R.terminal(t,2n),R.Advance{False{},True{}},
    Bool.pick(R.Action,R.invalid(t),R.Break{},R.Advance{False{},False{}}))
  %Equal.sym(Bool,R.reference(t,1n),True{},hit) :
    {Bool.pick(R.Action,_,R.Advance{True{},False{}},other) == R.Advance{True{},False{}} : R.Action}
  {==}

def terminal_step(+j: Nat,stop: {live(j) == False{} : Bool}) ->
  {R.choose([5n,6n,0n,0n,0n,0n,0n,0n,0n,1n],1n,j,True{},False{}) == R.Advance{True{},True{}} : R.Action}:
  %Z.reverse(Z.compare(j,0n)) :
    {Bool.pick(R.Action,_,R.Advance{True{},True{}},R.Break{}) == R.Advance{True{},True{}} : R.Action}
  %Equal.sym(Bool,live(j),False{},stop) :
    {Bool.pick(R.Action,Bool.not(_),R.Advance{True{},True{}},R.Break{}) == R.Advance{True{},True{}} : R.Action}
  {==}

def done(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,stop: {live(j) == False{} : Bool}) ->
  {R.walk(2n,xs,ys,1n,j,True{},True{}) == Some{True{}} : Maybe<&2,Bool>}:
  +row = S.row_at(xs,j)
  +next = R.resume(R.visit(ys,row,1n,True{},True{}),D.wide(row,6n),
    +k => +a => +b => R.walk(1n,xs,ys,1n,k,a,b))
  %Equal.sym(Bool,live(j),False{},stop) :
    {I.pick(_,I.pick(Nat.is_lt(j,S.rows(xs)),next,None{}),Some{True{}}) == Some{True{}} : Maybe<&2,Bool>}
  {==}

def scan(+d: Nat,+bits: Nat,+last: Nat,sign: {Z.high(63n,d) == True{} : Bool},
         +stop: {live(S.link(True{},last)) == False{} : Bool}) ->
  {R.scan(root() <> fields(2n,last),types(1n,d,bits),1n) == Some{True{}} : Maybe<&2,Bool>}:
  +xs : List<&2,List<&2,Nat>> = root() <> fields(2n,last)
  +ys = types(1n,d,bits)
  +j = S.link(True{},last)
  +self = R.choose(ref(d),1n,2n,False{},False{})
  +text = R.choose(S.row_at(ys,3n),1n,j,True{},False{})
  %Equal.sym(R.Action,self,R.Advance{True{},False{}},self_step(ref(d),self_ref(d,sign))) :
    {R.resume(_,2n,+k => +a => +b => R.walk(3n,xs,ys,1n,k,a,b)) == Some{True{}} : Maybe<&2,Bool>}
  %Equal.sym(R.Action,text,R.Advance{True{},True{}},terminal_step(j,stop)) :
    {R.resume(_,j,+k => +a => +b => R.walk(2n,xs,ys,1n,k,a,b)) == Some{True{}} : Maybe<&2,Bool>}
  done(xs,ys,j,stop)

# A miss adds the true tag (2 << 4) to key 1 and preserves both its
# size class and the distinct stale tag on the array.
def published(+d: Nat,+xs: List<&2,List<&2,Nat>>,
              ok: {R.scan(xs,types(1n,d,2n),1n) == Some{True{}} : Maybe<&2,Bool>}) ->
  {U.run(S.Exact{},xs,types(1n,d,2n),0n) == X.Flagged{True{},types(1n,d,34n)} : X.Reply}:
  +ys = types(1n,d,2n)
  %Equal.sym(Maybe<&2,Bool>,R.scan(xs,ys,1n),Some{True{}},ok) :
    {R.write(ys,1n,_) == X.Flagged{True{},types(1n,d,34n)} : X.Reply}
  {==}

# A stale false hit at key 1 overrides a true scan and writes nothing.
def stale(+d: Nat,+xs: List<&2,List<&2,Nat>>) ->
  {U.run(S.Exact{},xs,types(1n,d,18n),0n) == X.Flagged{False{},types(1n,d,18n)} : X.Reply}:
  {==}

# Substituting the caller key in the callee would return false and
# leave the original table untouched on the positive witness.
def caller_key(+d: Nat,+xs: List<&2,List<&2,Nat>>) ->
  {R.run(S.Exact{},xs,types(1n,d,2n),0n) == X.Flagged{False{},types(1n,d,2n)} : X.Reply}:
  {==}

# Changing the array's element redirects the write to key 3.
def other(+d: Nat,+xs: List<&2,List<&2,Nat>>) ->
  {U.run(S.Exact{},xs,types(3n,d,2n),0n) == X.Flagged{False{},R.changed(types(3n,d,2n),3n,False{})} : X.Reply}:
  {==}

def Cases() -> Type:
  &last: Nat -> &pool: Nat -> {last == P.word(32n,True{},0n) : Nat} & {pool == P.word(64n,True{},0n) : Nat} &
    admitted(root() <> fields(2n,last),types(1n,pool,2n),True{}) &
    {R.scan(root() <> fields(2n,last),types(1n,pool,2n),1n) == Some{True{}} : Maybe<&2,Bool>} &
    {U.run(S.Exact{},root() <> fields(2n,last),types(1n,pool,2n),0n) == X.Flagged{True{},types(1n,pool,34n)} : X.Reply} &
    admitted(root() <> fields(2n,last),types(1n,pool,18n),True{}) &
    {R.scan(root() <> fields(2n,last),types(1n,pool,18n),1n) == Some{True{}} : Maybe<&2,Bool>} &
    {U.run(S.Exact{},root() <> fields(2n,last),types(1n,pool,18n),0n) == X.Flagged{False{},types(1n,pool,18n)} : X.Reply} &
    admitted(root() <> fields(9n,last),types(1n,pool,2n),False{})

def cases(+last: Nat,+d: Nat,end: {last == P.word(32n,True{},0n) : Nat},pool: {d == P.word(64n,True{},0n) : Nat},
          +stop: {live(S.link(True{},last)) == False{} : Bool},+sign: {Z.high(63n,d) == True{} : Bool}) -> Cases():
  +xs : List<&2,List<&2,Nat>> = root() <> fields(2n,last)
  +ok = scan(d,2n,last,sign,stop)
  (last,d,end,pool,admitted_chain(d,2n,last,stop),ok,published(d,xs,ok),
   admitted_chain(d,18n,last,stop),scan(d,18n,last,sign,stop),stale(d,xs),bad_child(last,d))

def witnesses() -> Cases():
  +x = P.word(32n,True{},0n)
  +d = P.word(64n,True{},0n)
  cases(x,d,{==},{==},signed(31n,32n,x,{==},{==},{==}),P.sign(63n,True{},0n,Unit{}))
