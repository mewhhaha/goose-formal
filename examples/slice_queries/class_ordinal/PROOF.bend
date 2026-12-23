import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Bits.bend as B
import ./RowBound.bend as H
import ./Residue.bend as R
import ./RowRange.bend as D
import ./Positive.bend as N
import ./Threshold.bend as T

# The factor stays open where the class count is known, so that their
# product is never computed.
def groups(p: S.Policy, k: Nat, base: S.Value) -> S.Value:
  S.binary(S.SignedMul{False{}},p,S.word(k),base)

def plus(p: S.Policy, a: S.Value, b: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},p,a,b)

# One trip of the search. Source, model and machine all have this form.
def turn(live: Bool, inside: Bool, same: Bool, hit: S.Value, rest: S.Value) -> S.Value:
  S.choose(S.bit(live),S.choose(S.within(inside,S.bit(same)),hit,rest),S.boundary(True{},0n))

def search(n: Nat, +k: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +root: Nat, +base: S.Value, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+q:
      turn(Cmp.is_lt(Z.compare(i,S.rows(xs))),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),root),plus(p,groups(p,k,base),S.word(i)),
        S.seq(plus(p,S.word(i),S.word(1n)),search(q,k,p,xs,root,base,S.sum(64n,i,1n))))

# The same search over open values, before the slice and the cursor are
# known to be a table and a number.
def trace(n: Nat, +k: Nat, +p: S.Policy, +t: S.Value, +root: S.Value, +base: S.Value, +v: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+q:
      +next = plus(p,v,S.word(1n))
      S.choose(S.binary(S.SignedLt{},S.Exact{},v,S.length(t)),
        S.choose(S.binary(S.Eq{},S.Exact{},S.apply(~S.column,t,S.apply(~S.pair,v,S.word(0n))),root),plus(p,groups(p,k,base),v),
          S.seq(next,trace(q,k,p,t,root,base,next))),S.boundary(True{},0n))

def round(+k: Nat, +p: S.Policy, +t: S.Value, +root: S.Value, +base: S.Value, +v: S.Value, tail: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},v,S.length(t)),
    S.choose(S.binary(S.Eq{},S.Exact{},S.apply(~S.column,t,S.apply(~S.pair,v,S.word(0n))),root),plus(p,groups(p,k,base),v),
      S.seq(plus(p,v,S.word(1n)),tail)),S.boundary(True{},0n))

def model(n: Nat, +a: S.Value, +b: S.Value, +root: S.Value, +t: S.Value, +c: S.Value, +base: S.Value, +v: S.Value) ->
  {Model.scan(n,a,b,root,t,c,base,v) == trace(n,3n,S.Exact{},t,root,base,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +q:
      %model(q,a,b,root,t,c,base,plus(S.Exact{},v,S.word(1n))) :
        {Model.scan(1n+q,a,b,root,t,c,base,v) == round(3n,S.Exact{},t,root,base,v,_) : S.Value}
      {==}

def opened(+live: Bool, +inside: Bool, +ok: Bool, +same: Nat, +root: Nat, +j: Nat, +hit: S.Value, next: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(live),S.choose(S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(same)),S.word(root)),
     hit,S.bind(S.checked(ok,j),+v => next(v))),S.boundary(True{},0n)) ==
   turn(live,inside,Nat.is_eq(same,root),hit,S.seq(S.checked(ok,j),next(S.word(j)))) : S.Value}:
  match inside ok:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def advanced(p: S.Policy, +i: Nat) -> Bool:
  match p:
    case S.Exact{}: S.safe(S.Plus{},63n,i,1n)
    case S.Modulo{m}: True{}

def counted(p: S.Policy, +i: Nat) ->
  {S.checked(advanced(p,i),S.sum(64n,i,1n)) == plus(p,S.word(i),S.word(1n)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def numbers(n: Nat, +k: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +root: Nat, +base: S.Value, +i: Nat) ->
  {trace(n,k,p,S.table(xs),S.word(root),base,S.word(i)) == search(n,k,p,xs,root,base,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +q:
      +j = S.sum(64n,i,1n)
      +live = Cmp.is_lt(Z.compare(i,S.rows(xs)))
      +inside = Nat.is_lt(i,S.rows(xs))
      +x = S.cell(S.row_at(xs,i),0n)
      +hit = plus(p,groups(p,k,base),S.word(i))
      %numbers(q,k,p,xs,root,base,j) :
        {trace(1n+q,k,p,S.table(xs),S.word(root),base,S.word(i)) ==
         turn(live,inside,Nat.is_eq(x,root),hit,S.seq(plus(p,S.word(i),S.word(1n)),_)) : S.Value}
      %counted(p,i) :
        {S.choose(S.bit(live),S.choose(S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(x)),S.word(root)),hit,
           S.bind(_,+v => trace(q,k,p,S.table(xs),S.word(root),base,v))),S.boundary(True{},0n)) ==
         turn(live,inside,Nat.is_eq(x,root),hit,S.seq(_,trace(q,k,p,S.table(xs),S.word(root),base,S.word(j)))) : S.Value}
      opened(live,inside,advanced(p,i),x,root,j,hit,+v => trace(q,k,p,S.table(xs),S.word(root),base,v))

# The checked terms run the same trace at any policy. A trip binds its
# cursor on top of the earlier ones.
def loop(e: G.Expr, n: Nat) -> G.Expr:
  match e:
    case G.Block{b}: loop(b,n)
    case G.Let{s,v,b}: loop(b,n)
    case G.If{c,y,b}: loop(b,n)
    case G.Span{+a,+s,stop,found,finish}:
      G.walk(n,s,G.Binary{S.SignedLt{},G.Name{s},G.Length{G.Name{a}}},stop,found,
        G.Compute{S.Plus{},False{},G.Name{s},G.Integer{1n}},finish)
    case _: G.Abort{}

def step(+q: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(C.tree(),1n+q),G.Bind{6n,v,env},p) ==
   round(3n,p,G.lookup(env,3n),G.lookup(env,2n),G.lookup(env,5n),v,
     G.execute(loop(C.tree(),q),G.Bind{6n,plus(p,v,S.word(1n)),G.Bind{6n,v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(C.tree(),n),G.Bind{6n,v,env},p) ==
   trace(n,3n,p,G.lookup(env,3n),G.lookup(env,2n),G.lookup(env,5n),v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +q:
      %translate(q,G.Bind{6n,v,env},plus(p,v,S.word(1n)),p) :
        {G.execute(loop(C.tree(),1n+q),G.Bind{6n,v,env},p) ==
         round(3n,p,G.lookup(env,3n),G.lookup(env,2n),G.lookup(env,5n),v,_) : S.Value}
      step(q,env,v,p)

# The whole body for one frame. Both fields are read before the test.
def member(+k: Nat, +p: S.Policy, +root: S.Value, +first: S.Value, base: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},root,first),
    S.binary(S.SignedLt{},S.Exact{},root,plus(p,first,groups(p,k,base))))

def entry(+k: Nat, +z: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +root: Nat, +first: S.Value, +base: S.Value) -> S.Value:
  S.seq(first,S.seq(base,S.choose(member(k,p,S.word(root),first,base),S.calculate(S.Minus{},False{},p,S.word(root),first),
    search(1n+S.rows(xs),k,p,xs,root,base,z))))

def cell(+frames: List<&2,List<&2,Nat>>, +frame: Nat, +column: Nat) -> S.Value:
  +i = S.bits64(frame)
  S.within(Nat.is_lt(i,S.rows(frames)),S.word(S.cell(S.row_at(frames,i),column)))

def body(+k: Nat, p: S.Policy, +root: Nat, +first: S.Value, +base: S.Value, rest: S.Value) -> S.Value:
  +p = p
  S.seq(first,S.seq(base,S.choose(member(k,p,S.word(root),first,base),S.calculate(S.Minus{},False{},p,S.word(root),first),rest)))

def outer(+frames: List<&2,List<&2,Nat>>, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(frames,frame,root,xs),p) ==
   body(3n,p,S.bits64(root),cell(frames,frame,39n),cell(frames,frame,41n),
     G.execute(loop(C.tree(),1n+S.rows(xs)),G.Bind{6n,S.word(0n),G.Bind{5n,cell(frames,frame,41n),G.Bind{4n,cell(frames,frame,39n),
       C.inputs(frames,frame,root,xs)}}},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+frames: List<&2,List<&2,Nat>>, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(frames,frame,root,xs),p) ==
   entry(3n,0n,p,xs,S.bits64(root),cell(frames,frame,39n),cell(frames,frame,41n)) : S.Value}:
  +r = S.bits64(root)
  +first = cell(frames,frame,39n)
  +base = cell(frames,frame,41n)
  +n : Nat = 1n+S.rows(xs)
  +env : G.Env = G.Bind{5n,base,G.Bind{4n,first,C.inputs(frames,frame,root,xs)}}
  %numbers(n,3n,p,xs,r,base,0n) :
    {G.eval(C.tree(),C.inputs(frames,frame,root,xs),p) == body(3n,p,r,first,base,_) : S.Value}
  %translate(n,env,S.word(0n),p) :
    {G.eval(C.tree(),C.inputs(frames,frame,root,xs),p) == body(3n,p,r,first,base,_) : S.Value}
  outer(frames,frame,root,xs,p)

def modeled(+frames: List<&2,List<&2,Nat>>, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>) ->
  {Model.run(frames,frame,root,xs) ==
   entry(3n,0n,S.Exact{},xs,S.bits64(root),cell(frames,frame,39n),cell(frames,frame,41n)) : S.Value}:
  +r = S.bits64(root)
  +first = cell(frames,frame,39n)
  +base = cell(frames,frame,41n)
  +n : Nat = 1n+S.rows(xs)
  %numbers(n,3n,S.Exact{},xs,r,base,0n) : {Model.run(frames,frame,root,xs) == body(3n,S.Exact{},r,first,base,_) : S.Value}
  %model(n,S.put(9n,S.table(frames),S.blank()),S.word64(frame),S.word(r),S.table(xs),first,base,S.word(0n)) :
    {Model.run(frames,frame,root,xs) == body(3n,S.Exact{},r,first,base,_) : S.Value}
  {==}

def translation(+frames: List<&2,List<&2,Nat>>, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>) ->
  {Model.run(frames,frame,root,xs) == G.eval(C.tree(),C.inputs(frames,frame,root,xs),S.Exact{}) : S.Value}:
  +found = entry(3n,0n,S.Exact{},xs,S.bits64(root),cell(frames,frame,39n),cell(frames,frame,41n))
  Equal.trans(S.Value,Model.run(frames,frame,root,xs),found,G.eval(C.tree(),C.inputs(frames,frame,root,xs),S.Exact{}),
    modeled(frames,frame,root,xs),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(frames,frame,root,xs),S.Exact{}),found,source(frames,frame,root,xs,S.Exact{})))

# The rows from position i on.
def drop(i: Nat, xs: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match i xs:
    case 0n _: xs
    case 1n+j Nil{}: Nil{}
    case 1n+j row <> rest: drop(j,rest)

def present(i: Nat, xs: List<&2,List<&2,Nat>>, +root: Nat, +at: Nat, inside: Z.Below(i,S.rows(xs))) ->
  {L.position(drop(i,xs),root,at) ==
   Bool.pick(Maybe<&2,Nat>,Nat.is_eq(S.cell(S.row_at(xs,i),0n),root),Some{at},L.position(drop(1n+i,xs),root,1n+at)) : Maybe<&2,Nat>}:
  match i xs:
    case 0n Nil{}: match inside:
    case 0n row <> rest: {==}
    case 1n+j Nil{}: match inside:
    case 1n+j row <> rest: present(j,rest,root,at,inside)

def absent(i: Nat, xs: List<&2,List<&2,Nat>>, +root: Nat, +at: Nat, past: Z.Below(S.rows(xs),1n+i)) ->
  {L.position(drop(i,xs),root,at) == None{} : Maybe<&2,Nat>}:
  match i xs:
    case 0n Nil{}: {==}
    case 0n row <> rest:
      Empty.absurd({L.position(row <> rest,root,at) == None{} : Maybe<&2,Nat>},B.impossible(S.rows(rest),past))
    case 1n+j Nil{}: {==}
    case 1n+j row <> rest: absent(j,rest,root,at,past)

def over(x: Nat, n: Nat, outside: {Nat.is_lt(x,n) == False{} : Bool}) -> Z.Below(n,1n+x):
  match x n:
    case _ 0n: Unit{}
    case 0n 1n+j: Empty.absurd(Z.Below(1n+j,1n),%outside : A.Truth(_) Unit{})
    case 1n+i 1n+j: over(i,j,outside)

def spent(n: Nat, i: Nat, below: Z.Below(n,i), within: Z.Below(i,1n+n)) -> Empty:
  match n i:
    case _ 0n: below
    case 0n 1n+j: B.impossible(j,within)
    case 1n+m 1n+j: spent(m,j,below,within)

def taken(same: Bool, +t: Nat, +i: Nat, +tail: Maybe<&2,Nat>) ->
  {turn(True{},True{},same,S.word(Nat.add(t,i)),S.Good{L.later(t,tail)}) ==
   S.Good{L.later(t,Bool.pick(Maybe<&2,Nat>,same,Some{i},tail))} : S.Value}:
  match same:
    case True{}: {==}
    case False{}: {==}

# Below the length, the signed test and the bounds check agree.
def live(+i: Nat, +size: Nat, +inside: Bool, +test: {Nat.is_lt(i,size) == inside : Bool},
         a: Z.Below(i,Z.weight(63n)), b: Z.Below(size,Z.weight(63n))) -> {Cmp.is_lt(Z.compare(i,size)) == inside : Bool}:
  %Equal.sym(Cmp,Z.compare(i,size),Nat.cmp(i,size),D.same(True{},i,size,a,b)) : {Cmp.is_lt(_) == inside : Bool}
  test

# The sum in the answer and the next cursor both fit, since the end of
# the list does.
def hit(+t: Nat, +k: Nat, +base: Nat, +i: Nat, sum: {groups(S.Exact{},k,S.word(base)) == S.word(t) : S.Value},
        fits: {Nat.is_lt(Nat.add(t,i),Z.weight(63n)) == True{} : Bool} & {Nat.is_lt(Nat.add(t,i),Z.weight(63n)) == True{} : Bool}) ->
  {plus(S.Exact{},groups(S.Exact{},k,S.word(base)),S.word(i)) == S.word(Nat.add(t,i)) : S.Value}:
  (a,b) = fits
  %Equal.sym(S.Value,groups(S.Exact{},k,S.word(base)),S.word(t),sum) :
    {plus(S.Exact{},_,S.word(i)) == S.word(Nat.add(t,i)) : S.Value}
  N.exact(63n,t,i,(H.less(Nat.add(t,i),Z.weight(63n),a),H.less(Nat.add(t,i),Z.weight(63n),b)))

def visit(+t: Nat, +k: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +root: Nat, +base: Nat, +i: Nat,
          +inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, +sum: {groups(S.Exact{},k,S.word(base)) == S.word(t) : S.Value},
          +fits: {Nat.is_lt(Nat.add(t,S.rows(xs)),Z.weight(63n)) == True{} : Bool}, +small: {Nat.is_lt(S.rows(xs),Z.weight(63n)) == True{} : Bool},
          ih: {search(n,k,S.Exact{},xs,root,S.word(base),1n+i) == S.Good{L.later(t,L.position(drop(1n+i,xs),root,1n+i))} : S.Value}) ->
  {search(1n+n,k,S.Exact{},xs,root,S.word(base),i) == S.Good{L.later(t,L.position(drop(i,xs),root,i))} : S.Value}:
  +size = S.rows(xs)
  +same = Nat.is_eq(S.cell(S.row_at(xs,i),0n),root)
  +tail = L.position(drop(1n+i,xs),root,1n+i)
  +here = L.position(drop(i,xs),root,i)
  +rest = search(n,k,S.Exact{},xs,root,S.word(base),1n+i)
  +later = search(n,k,S.Exact{},xs,root,S.word(base),S.sum(64n,i,1n))
  +inc = plus(S.Exact{},S.word(i),S.word(1n))
  +sum_here = plus(S.Exact{},groups(S.Exact{},k,S.word(base)),S.word(i))
  +next = H.room(Z.weight(63n),i,size,inside,H.less(size,Z.weight(63n),small))
  +total = R.smaller(Nat.add(t,i),Z.weight(63n),N.factor(t,i,size,Z.weight(63n),A.weaken(i,size,H.less(i,size,inside)),H.less(Nat.add(t,size),Z.weight(63n),fits)))
  %Equal.sym(Maybe<&2,Nat>,here,Bool.pick(Maybe<&2,Nat>,same,Some{i},tail),present(i,xs,root,i,H.less(i,size,inside))) :
    {search(1n+n,k,S.Exact{},xs,root,S.word(base),i) == S.Good{L.later(t,_)} : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,size)),True{},live(i,size,True{},inside,
      T.grow(i,size,Z.weight(63n),H.less(i,size,inside),A.weaken(size,Z.weight(63n),H.less(size,Z.weight(63n),small))),H.less(size,Z.weight(63n),small))) :
    {turn(_,Nat.is_lt(i,size),same,sum_here,S.seq(inc,later)) == S.Good{L.later(t,Bool.pick(Maybe<&2,Nat>,same,Some{i},tail))} : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,size),True{},inside) :
    {turn(True{},_,same,sum_here,S.seq(inc,later)) == S.Good{L.later(t,Bool.pick(Maybe<&2,Nat>,same,Some{i},tail))} : S.Value}
  %Equal.sym(S.Value,sum_here,S.word(Nat.add(t,i)),hit(t,k,base,i,sum,(total,total))) :
    {turn(True{},True{},same,_,S.seq(inc,later)) == S.Good{L.later(t,Bool.pick(Maybe<&2,Nat>,same,Some{i},tail))} : S.Value}
  %Equal.sym(S.Value,inc,S.word(1n+i),H.one(i,next)) :
    {turn(True{},True{},same,S.word(Nat.add(t,i)),S.seq(_,later)) == S.Good{L.later(t,Bool.pick(Maybe<&2,Nat>,same,Some{i},tail))} : S.Value}
  %Equal.sym(Nat,D.next(i),1n+i,D.incremented(i,H.less(1n+i,Z.weight(63n),next))) :
    {turn(True{},True{},same,S.word(Nat.add(t,i)),search(n,k,S.Exact{},xs,root,S.word(base),_)) ==
     S.Good{L.later(t,Bool.pick(Maybe<&2,Nat>,same,Some{i},tail))} : S.Value}
  %Equal.sym(S.Value,rest,S.Good{L.later(t,tail)},ih) :
    {turn(True{},True{},same,S.word(Nat.add(t,i)),_) == S.Good{L.later(t,Bool.pick(Maybe<&2,Nat>,same,Some{i},tail))} : S.Value}
  taken(same,t,i,tail)

def under(+w: Nat, +i: Nat, +size: Nat, within: {Nat.is_lt(i,1n+size) == True{} : Bool},
          small: Z.Below(size,w)) -> Z.Below(i,w):
  T.grow(i,1n+size,w,H.less(i,1n+size,within),small)

def ended(+t: Nat, +k: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +root: Nat, +base: Nat, +i: Nat,
          +outside: {Nat.is_lt(i,S.rows(xs)) == False{} : Bool}, +within: {Nat.is_lt(i,1n+S.rows(xs)) == True{} : Bool},
          +small: {Nat.is_lt(S.rows(xs),Z.weight(63n)) == True{} : Bool}) ->
  {search(1n+n,k,S.Exact{},xs,root,S.word(base),i) == S.Good{L.later(t,L.position(drop(i,xs),root,i))} : S.Value}:
  +size = S.rows(xs)
  +same = Nat.is_eq(S.cell(S.row_at(xs,i),0n),root)
  %Equal.sym(Maybe<&2,Nat>,L.position(drop(i,xs),root,i),None{},absent(i,xs,root,i,over(i,size,outside))) :
    {search(1n+n,k,S.Exact{},xs,root,S.word(base),i) == S.Good{L.later(t,_)} : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,size)),False{},live(i,size,False{},outside,
      under(Z.weight(63n),i,size,within,H.less(size,Z.weight(63n),small)),H.less(size,Z.weight(63n),small))) :
    {turn(_,Nat.is_lt(i,size),same,plus(S.Exact{},groups(S.Exact{},k,S.word(base)),S.word(i)),
       S.seq(plus(S.Exact{},S.word(i),S.word(1n)),search(n,k,S.Exact{},xs,root,S.word(base),S.sum(64n,i,1n)))) == S.boundary(True{},0n) : S.Value}
  {==}

def scanned(n: Nat, +t: Nat, +k: Nat, +xs: List<&2,List<&2,Nat>>, +root: Nat, +base: Nat, +i: Nat, inside: Bool,
            +test: {Nat.is_lt(i,S.rows(xs)) == inside : Bool}, +sum: {groups(S.Exact{},k,S.word(base)) == S.word(t) : S.Value},
            +fits: {Nat.is_lt(Nat.add(t,S.rows(xs)),Z.weight(63n)) == True{} : Bool}, +small: {Nat.is_lt(S.rows(xs),Z.weight(63n)) == True{} : Bool},
            +within: {Nat.is_lt(i,1n+S.rows(xs)) == True{} : Bool}, room: Z.Below(S.rows(xs),Nat.add(n,i))) ->
  {search(n,k,S.Exact{},xs,root,S.word(base),i) == S.Good{L.later(t,L.position(drop(i,xs),root,i))} : S.Value}:
  match n inside:
    case 0n _:
      Empty.absurd({S.Fault{} == S.Good{L.later(t,L.position(drop(i,xs),root,i))} : S.Value},
        spent(S.rows(xs),i,room,H.less(i,1n+S.rows(xs),within)))
    case 1n+ +q True{}:
      visit(t,k,q,xs,root,base,i,test,sum,fits,small,
        scanned(q,t,k,xs,root,base,1n+i,Nat.is_lt(1n+i,S.rows(xs)),{==},sum,fits,small,test,
          %Equal.sym(Nat,Nat.add(q,1n+i),1n+Nat.add(q,i),A.right_succ(q,i)) : Z.Below(S.rows(xs),_) room))
    case 1n+ +q False{}:
      ended(t,k,q,xs,root,base,i,test,within,small)

# The entry condition, for a frame that exists, in terms of five tests.
def tests(fit: Bool, sum: Bool, own: Bool, gap: Bool, room: Bool) -> Bool:
  Bool.and(fit,Bool.and(sum,Bool.and(Bool.pick(Bool,own,gap,True{}),room)))

def owned(+t: Nat, +root: Nat, +first: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(root,first)),Cmp.is_lt(Z.compare(root,S.sum(64n,first,t))))

def demand(+k: Nat, +first: S.Value, +base: S.Value, +root: Nat, +size: Nat, +live: Bool) -> S.Value:
  +g = groups(S.Exact{},k,base)
  S.binary(S.And{},S.Exact{},S.bit(live),S.binary(S.And{},S.Exact{},S.binary(S.SignedMul{True{}},S.Exact{},S.word(k),base),
    S.binary(S.And{},S.Exact{},S.calculate(S.Plus{},True{},S.Exact{},first,g),
      S.binary(S.And{},S.Exact{},S.choose(member(k,S.Exact{},S.word(root),first,base),S.calculate(S.Minus{},True{},S.Exact{},S.word(root),first),S.bit(True{})),
        S.binary(S.Le{},S.Exact{},S.apply(~S.endpoint,g,S.word(size)),S.boundary(False{},63n))))))

def demanded(+frames: List<&2,List<&2,Nat>>, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>) ->
  {G.eval(Requires.entry(),C.inputs(frames,frame,root,xs),S.Exact{}) ==
   demand(3n,cell(frames,frame,39n),cell(frames,frame,41n),S.bits64(root),S.rows(xs),Nat.is_lt(S.bits64(frame),S.rows(frames))) : S.Value}:
  {==}

# The same condition once the product t is known not to overflow.
def rest(+t: Nat, +sum: Bool, +first: Nat, +root: Nat, +size: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(sum),S.binary(S.And{},S.Exact{},
    S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(Z.compare(root,first))),
      S.binary(S.SignedLt{},S.Exact{},S.word(root),S.checked(sum,S.sum(64n,first,t)))),S.bit(S.safe(S.Minus{},63n,root,first)),S.bit(True{})),
    S.bit(Bool.not(Z.high(63n,Nat.add(t,size))))))

def product(+fit: Bool, +t: Nat, +first: Nat, +root: Nat, +size: Nat) -> S.Value:
  +g = S.checked(fit,t)
  S.binary(S.And{},S.Exact{},S.bit(fit),S.binary(S.And{},S.Exact{},S.calculate(S.Plus{},True{},S.Exact{},S.word(first),g),
    S.binary(S.And{},S.Exact{},S.choose(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(root),S.word(first)),
        S.binary(S.SignedLt{},S.Exact{},S.word(root),plus(S.Exact{},S.word(first),g))),
      S.calculate(S.Minus{},True{},S.Exact{},S.word(root),S.word(first)),S.bit(True{})),
      S.binary(S.Le{},S.Exact{},S.apply(~S.endpoint,g,S.word(size)),S.boundary(False{},63n)))))

def split(fit: Bool, +t: Nat, +first: Nat, +root: Nat, +size: Nat) ->
  {product(fit,t,first,root,size) == S.binary(S.And{},S.Exact{},S.bit(fit),rest(t,S.safe(S.Plus{},63n,first,t),first,root,size)) : S.Value}:
  match fit:
    case False{}: {==}
    case True{}: {==}

def chosen(low: Bool, high: Bool, gap: Bool, room: Bool) ->
  {S.binary(S.And{},S.Exact{},S.choose(S.binary(S.And{},S.Exact{},S.bit(low),S.bit(high)),S.bit(gap),S.bit(True{})),S.bit(room)) ==
   S.bit(Bool.and(Bool.pick(Bool,Bool.and(low,high),gap,True{}),room)) : S.Value}:
  match low high gap room:
    case False{} _ _ True{}: {==}
    case False{} _ _ False{}: {==}
    case True{} False{} _ True{}: {==}
    case True{} False{} _ False{}: {==}
    case True{} True{} True{} True{}: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} False{} _: {==}

def joined(sum: Bool, +t: Nat, +first: Nat, +root: Nat, +size: Nat) ->
  {rest(t,sum,first,root,size) ==
   S.bit(Bool.and(sum,Bool.and(Bool.pick(Bool,owned(t,root,first),S.safe(S.Minus{},63n,root,first),True{}),Bool.not(Z.high(63n,Nat.add(t,size)))))) : S.Value}:
  match sum:
    case False{}: {==}
    case True{}: chosen(Cmp.is_ge(Z.compare(root,first)),Cmp.is_lt(Z.compare(root,S.sum(64n,first,t))),S.safe(S.Minus{},63n,root,first),Bool.not(Z.high(63n,Nat.add(t,size))))

def tested(+k: Nat, +first: Nat, +base: Nat, +root: Nat, +size: Nat) ->
  {demand(k,S.word(first),S.word(base),root,size,True{}) == product(S.product_fits(k,base),S.multiply(64n,k,base),first,root,size) : S.Value}:
  {==}

def left(a: Bool, b: Bool, both: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},%both : A.Truth(Bool.not(_)) Unit{})

def right(a: Bool, +b: Bool, both: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: both
    case False{}: Empty.absurd({b == True{} : Bool},%both : A.Truth(Bool.not(_)) Unit{})

def truth(b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},%Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : N.Assert(_) Unit{})

def whole(n: Nat) -> Z.Below(n,Nat.add(1n+n,0n)):
  match n:
    case 0n: Unit{}
    case 1n+m: whole(m)

# The answer once the class count is known to fit and the sum of the
# frame's own classes is known not to overflow.
def choice(low: Bool, high: Bool, gap: Bool, room: Bool, +d: Nat, +found: S.Atom, +scan: S.Value,
           ok: {Bool.and(Bool.pick(Bool,Bool.and(low,high),gap,True{}),room) == True{} : Bool},
           same: {scan == S.Good{found} : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(low),S.bit(high)),S.checked(gap,d),scan) ==
   S.Good{Bool.pick(S.Atom,Bool.and(low,high),S.Word{d},found)} : S.Value}:
  match low high gap:
    case False{} _ _: same
    case True{} False{} _: same
    case True{} True{} True{}: {==}
    case True{} True{} False{}: Empty.absurd({S.Fault{} == S.Good{S.Word{d}} : S.Value},%ok : A.Truth(Bool.not(_)) Unit{})

def between(+fit: Bool, +t: Nat, +first: Nat, +root: Nat, +scan: S.Value) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(root),S.word(first)),
      S.binary(S.SignedLt{},S.Exact{},S.word(root),plus(S.Exact{},S.word(first),S.checked(fit,t)))),
    S.calculate(S.Minus{},False{},S.Exact{},S.word(root),S.word(first)),scan)

def decided(+fit: Bool, +t: Nat, +first: Nat, +root: Nat, +size: Nat, +scan: S.Value, +found: S.Atom,
            +one: {fit == True{} : Bool}, +two: {S.safe(S.Plus{},63n,first,t) == True{} : Bool},
            +last: {Bool.and(Bool.pick(Bool,owned(t,root,first),S.safe(S.Minus{},63n,root,first),True{}),Bool.not(Z.high(63n,Nat.add(t,size)))) == True{} : Bool},
            same: {scan == S.Good{found} : S.Value}) ->
  {between(fit,t,first,root,scan) == S.Good{Bool.pick(S.Atom,owned(t,root,first),S.Word{S.difference(64n,root,first)},found)} : S.Value}:
  +d = S.difference(64n,root,first)
  +gap = S.safe(S.Minus{},63n,root,first)
  +low = Cmp.is_ge(Z.compare(root,first))
  +answer : S.Value = S.Good{Bool.pick(S.Atom,owned(t,root,first),S.Word{d},found)}
  %Equal.sym(Bool,fit,True{},one) : {between(_,t,first,root,scan) == answer : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,first,t),True{},two) :
    {S.choose(S.binary(S.And{},S.Exact{},S.bit(low),S.binary(S.SignedLt{},S.Exact{},S.word(root),S.checked(_,S.sum(64n,first,t)))),S.checked(gap,d),scan) == answer : S.Value}
  choice(low,Cmp.is_lt(Z.compare(root,S.sum(64n,first,t))),gap,Bool.not(Z.high(63n,Nat.add(t,size))),d,found,scan,last,same)

def folded(a: Bool, b: Bool) -> {S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

# Everything the entry condition says, for an open number of groups.
def accepted(+k: Nat, +first: Nat, +base: Nat, +root: Nat, +size: Nat,
             ok: {demand(k,S.word(first),S.word(base),root,size,True{}) == S.bit(True{}) : S.Value}) ->
  {tests(S.product_fits(k,base),S.safe(S.Plus{},63n,first,S.multiply(64n,k,base)),owned(S.multiply(64n,k,base),root,first),
     S.safe(S.Minus{},63n,root,first),Bool.not(Z.high(63n,Nat.add(S.multiply(64n,k,base),size)))) == True{} : Bool}:
  +t = S.multiply(64n,k,base)
  +fit = S.product_fits(k,base)
  +sum = S.safe(S.Plus{},63n,first,t)
  truth(tests(fit,sum,owned(t,root,first),S.safe(S.Minus{},63n,root,first),Bool.not(Z.high(63n,Nat.add(t,size)))),
    %folded(fit,Bool.and(sum,Bool.and(Bool.pick(Bool,owned(t,root,first),S.safe(S.Minus{},63n,root,first),True{}),Bool.not(Z.high(63n,Nat.add(t,size)))))) :
      {_ == S.bit(True{}) : S.Value}
    %joined(sum,t,first,root,size) : {S.binary(S.And{},S.Exact{},S.bit(fit),_) == S.bit(True{}) : S.Value}
    %split(fit,t,first,root,size) : {_ == S.bit(True{}) : S.Value}
    %tested(k,first,base,root,size) : {_ == S.bit(True{}) : S.Value}
    ok)

def times(+k: Nat, +base: Nat, fit: {S.product_fits(k,base) == True{} : Bool}) ->
  {groups(S.Exact{},k,S.word(base)) == S.word(S.multiply(64n,k,base)) : S.Value}:
  %Equal.sym(Bool,S.product_fits(k,base),True{},fit) : {S.checked(_,S.multiply(64n,k,base)) == S.word(S.multiply(64n,k,base)) : S.Value}
  {==}

def answered(+k: Nat, +xs: List<&2,List<&2,Nat>>, +root: Nat, +first: Nat, +base: Nat,
             +ok: {tests(S.product_fits(k,base),S.safe(S.Plus{},63n,first,S.multiply(64n,k,base)),owned(S.multiply(64n,k,base),root,first),
                S.safe(S.Minus{},63n,root,first),Bool.not(Z.high(63n,Nat.add(S.multiply(64n,k,base),S.rows(xs))))) == True{} : Bool}) ->
  {entry(k,0n,S.Exact{},xs,root,S.word(first),S.word(base)) ==
   S.Good{Bool.pick(S.Atom,owned(S.multiply(64n,k,base),root,first),S.Word{S.difference(64n,root,first)},L.later(S.multiply(64n,k,base),L.position(xs,root,0n)))} : S.Value}:
  +t = S.multiply(64n,k,base)
  +size = S.rows(xs)
  +fit = S.product_fits(k,base)
  +sum = S.safe(S.Plus{},63n,first,t)
  +own = owned(t,root,first)
  +gap = S.safe(S.Minus{},63n,root,first)
  +room = Bool.not(Z.high(63n,Nat.add(t,size)))
  +tail = Bool.and(Bool.pick(Bool,own,gap,True{}),room)
  +one = left(fit,Bool.and(sum,tail),ok)
  +more = right(fit,Bool.and(sum,tail),ok)
  +two = left(sum,tail,more)
  +last = right(sum,tail,more)
  +fits : {Nat.is_lt(Nat.add(t,size),Z.weight(63n)) == True{} : Bool} =
    Equal.trans(Bool,Nat.is_lt(Nat.add(t,size),Z.weight(63n)),room,True{},
      Equal.sym(Bool,room,Nat.is_lt(Nat.add(t,size),Z.weight(63n)),Z.within(63n,Nat.add(t,size))),
      right(Bool.pick(Bool,own,gap,True{}),room,last))
  +small = R.smaller(size,Z.weight(63n),A.second_addend(t,size,Z.weight(63n),H.less(Nat.add(t,size),Z.weight(63n),fits)))
  decided(fit,t,first,root,size,search(1n+size,k,S.Exact{},xs,root,S.word(base),0n),L.later(t,L.position(xs,root,0n)),one,two,last,
    scanned(1n+size,t,k,xs,root,base,0n,Nat.is_lt(0n,size),{==},times(k,base,one),fits,small,{==},whole(size)))

def reached(live: Bool, +k: Nat, +xs: List<&2,List<&2,Nat>>, +root: Nat, +first: Nat, +base: Nat,
            ok: {demand(k,S.within(live,S.word(first)),S.within(live,S.word(base)),root,S.rows(xs),live) == S.bit(True{}) : S.Value}) ->
  {entry(k,0n,S.Exact{},xs,root,S.within(live,S.word(first)),S.within(live,S.word(base))) ==
   S.Good{L.ordinal(k,root,first,base,xs)} : S.Value}:
  match live:
    case True{}: answered(k,xs,root,first,base,accepted(k,first,base,root,S.rows(xs),ok))
    case False{}:
      Empty.absurd({S.Fault{} == S.Good{L.ordinal(k,root,first,base,xs)} : S.Value},
        %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : N.Assert(_) Unit{})

# The table cells stay values, so that the known factor 3 is never
# multiplied out when they are compared.
def concluded(+live: Bool, +k: Nat, +xs: List<&2,List<&2,Nat>>, +root: Nat, +first: Nat, +base: Nat, +f: S.Value, +b: S.Value,
              one: {S.within(live,S.word(first)) == f : S.Value}, two: {S.within(live,S.word(base)) == b : S.Value},
              ok: {demand(k,f,b,root,S.rows(xs),live) == S.bit(True{}) : S.Value}) ->
  {entry(k,0n,S.Exact{},xs,root,f,b) == S.Good{L.ordinal(k,root,first,base,xs)} : S.Value}:
  +one = one
  +two = two
  %one : {entry(k,0n,S.Exact{},xs,root,_,b) == S.Good{L.ordinal(k,root,first,base,xs)} : S.Value}
  %two : {entry(k,0n,S.Exact{},xs,root,S.within(live,S.word(first)),_) == S.Good{L.ordinal(k,root,first,base,xs)} : S.Value}
  reached(live,k,xs,root,first,base,
    %Equal.sym(S.Value,S.within(live,S.word(first)),f,one) : {demand(k,_,S.within(live,S.word(base)),root,S.rows(xs),live) == S.bit(True{}) : S.Value}
    %Equal.sym(S.Value,S.within(live,S.word(base)),b,two) : {demand(k,f,_,root,S.rows(xs),live) == S.bit(True{}) : S.Value}
    ok)

def L.class_ordinal(frames,frame,root,typed,ok):
  +r = S.bits64(root)
  +i = S.bits64(frame)
  +first = cell(frames,frame,39n)
  +base = cell(frames,frame,41n)
  %Equal.sym(S.Value,Model.run(frames,frame,root,typed),entry(3n,0n,S.Exact{},typed,r,first,base),modeled(frames,frame,root,typed)) :
    {_ == S.Good{L.ordinal(3n,r,L.field(frames,frame,39n),L.field(frames,frame,41n),typed)} : S.Value}
  concluded(Nat.is_lt(i,S.rows(frames)),3n,typed,r,L.field(frames,frame,39n),L.field(frames,frame,41n),first,base,{==},{==},
    %demanded(frames,frame,root,typed) : {_ == S.bit(True{}) : S.Value} ok)

def Safety.total(p0,p1,p2,p3,allowed):
  (L.ordinal(3n,S.bits64(p2),L.field(p0,p1,39n),L.field(p0,p1,41n),p3),L.class_ordinal(p0,p1,p2,p3,allowed))

# One frame without classes, and an empty list.
def Safety.satisfiable():
  ([[]],(0n,(0n,([],{==}))))
