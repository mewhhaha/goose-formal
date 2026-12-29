import Base
import ./Bits.bend as B
import ./FlatScanAccepted.bend as A
import ./FlatScanMemoSource.bend as Q
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as J
import ./TailRule.bend as K

# Check only reached visits. The cursor and rows for a subsequent
# visit come from the selected calls. At a break or the end of the
# chain we need a writable slot, regardless of the resulting flag.
def visit(+i: Nat,a: Z.Action,more: @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> Bool) -> Bool:
  match a:
    case Z.Fault{}: False{}
    case Z.More{j,b,zs}: more(zs,j,b)
    case Z.Finished{j,b,ok,zs}: Nat.is_lt(i,S.rows(zs))

def room(n: Nat,+xs: K.Rows(),+i: Nat,ys: K.Rows(),j: Nat,b: Bool) -> Bool:
  match n:
    case 0n: False{}
    case 1n+k: visit(i,Z.step(K.Checked{},xs,ys,j,b),+zs => +l => +v => room(k,xs,i,zs,l,v))

def scan(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) -> Bool:
  Bool.pick(Bool,Bool.and(Nat.is_lt(i,S.rows(ys)),Nat.is_lt(R.declaration(ys,i),S.rows(xs))),
    room(1n+S.rows(xs),xs,i,ys,R.first(xs,ys,i),False{}),False{})

def after(xs: K.Rows(),+i: Nat,r: D.Reply) -> Bool:
  match r:
    case D.Failed{}: False{}
    case D.Sized{c,+zs}:
      Bool.pick(Bool,Nat.is_eq(D.size(c),1n),scan(xs,zs,i),Nat.is_lt(i,S.rows(zs)))

def miss(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) -> Bool:
  Bool.pick(Bool,A.kind(ys,i),
    Bool.pick(Bool,J.allowed(xs,ys,i),after(xs,i,X.classify(xs,ys,i,S.Exact{})),False{}),
    Nat.is_lt(i,S.rows(ys)))

def memo(xs: K.Rows(),ys: K.Rows(),i: Nat,c: Maybe<&2,D.Class>) -> Bool:
  match c:
    case Some{v}: True{}
    case None{}: miss(xs,ys,i)

# An out-of-range key returns false directly. A valid cached key
# needs no size graph. A miss can reach a graph or require a write.
def entry(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) -> Bool:
  +i = S.bits64(id)
  Bool.pick(Bool,X.outside(i,ys),True{},
    Bool.pick(Bool,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),
      memo(xs,ys,i,Q.cache(ys,i)),False{}))

# This input check is necessary and sufficient for an answer of
# the independent checked rule. In particular it admits false answers.
def choose(+test: Bool,+a: X.Reply,+b: X.Reply,+x: Bool,+y: Bool,
           ca: {A.accepted(a) == x : Bool},cb: {A.accepted(b) == y : Bool}) ->
  {A.accepted(Bool.pick(X.Reply,test,a,b)) == Bool.pick(Bool,test,x,y) : Bool}:
  match test:
    case True{}: ca
    case False{}: cb

def marked(+b: Bool,+v: Bool,+zs: K.Rows()) ->
  {A.accepted(Bool.pick(X.Reply,b,X.Flagged{v,zs},X.Failed{})) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def write(+ys: K.Rows(),+i: Nat,+v: Bool) ->
  {A.accepted(Z.write(ys,i,v)) == Nat.is_lt(i,S.rows(ys)) : Bool}:
  marked(Nat.is_lt(i,S.rows(ys)),v,I.replace(M.clean(ys,i,B.low(32n,i)),i,6n,X.code(v)))

def forward(+n: Nat,+xs: K.Rows(),+i: Nat,+a: Z.Action,
            done: @+ys: K.Rows() -> @+j: Nat -> @+b: Bool ->
              {A.accepted(Z.finish(i,Z.walk(n,K.Checked{},xs,ys,j,b))) == room(n,xs,i,ys,j,b) : Bool}) ->
  {A.accepted(Z.finish(i,Z.resume(a,+zs => +l => +v => Z.walk(n,K.Checked{},xs,zs,l,v)))) ==
    visit(i,a,+zs => +l => +v => room(n,xs,i,zs,l,v)) : Bool}:
  match a:
    case Z.Fault{}: {==}
    case Z.More{+j,+b,+zs}: done(zs,j,b)
    case Z.Finished{j,+b,+ok,+zs}: write(zs,i,Bool.and(ok,b))

def trace(+n: Nat,+xs: K.Rows(),+i: Nat,+ys: K.Rows(),+j: Nat,+b: Bool) ->
  {A.accepted(Z.finish(i,Z.walk(n,K.Checked{},xs,ys,j,b))) == room(n,xs,i,ys,j,b) : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      forward(k,xs,i,Z.step(K.Checked{},xs,ys,j,b),+zs => +l => +v => trace(k,xs,i,zs,l,v))

def scanned(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {A.accepted(Z.scan(K.Checked{},xs,ys,i)) == scan(xs,ys,i) : Bool}:
  +n : Nat = 1n+S.rows(xs)
  +j = R.first(xs,ys,i)
  choose(Bool.and(Nat.is_lt(i,S.rows(ys)),Nat.is_lt(R.declaration(ys,i),S.rows(xs))),
    Z.finish(i,Z.walk(n,K.Checked{},xs,ys,j,False{})),X.Failed{},
    room(n,xs,i,ys,j,False{}),False{},trace(n,xs,i,ys,j,False{}),{==})

def sized(+xs: K.Rows(),+i: Nat,+r: D.Reply) ->
  {A.accepted(Z.after(K.Checked{},xs,i,r)) == after(xs,i,r) : Bool}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{+c,+zs}:
      choose(Nat.is_eq(D.size(c),1n),Z.scan(K.Checked{},xs,zs,i),Z.write(zs,i,False{}),
        scan(xs,zs,i),Nat.is_lt(i,S.rows(zs)),scanned(xs,zs,i),write(zs,i,False{}))

def missed(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {A.accepted(Z.miss(K.Checked{},xs,ys,i)) == miss(xs,ys,i) : Bool}:
  +r = X.classify(xs,ys,i,S.Exact{})
  +g = J.allowed(xs,ys,i)
  +v = Z.after(K.Checked{},xs,i,r)
  +b = after(xs,i,r)
  choose(A.kind(ys,i),K.allow(K.Checked{},g,v),Z.write(ys,i,False{}),
    Bool.pick(Bool,g,b,False{}),Nat.is_lt(i,S.rows(ys)),
    choose(g,v,X.Failed{},b,False{},sized(xs,i,r),{==}),write(ys,i,False{}))

def selected(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+c: Maybe<&2,D.Class>) ->
  {A.accepted(X.select(ys,c,Z.miss(K.Checked{},xs,ys,i))) == memo(xs,ys,i,c) : Bool}:
  match c:
    case Some{v}: {==}
    case None{}: missed(xs,ys,i)

def exact(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {A.accepted(Z.run(K.Checked{},xs,ys,S.bits64(id))) == entry(xs,ys,id) : Bool}:
  +i = S.bits64(id)
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  +c = Q.cache(ys,i)
  +q = X.select(ys,c,Z.miss(K.Checked{},xs,ys,i))
  +b = memo(xs,ys,i,c)
  choose(X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,valid,q,X.Failed{}),
    True{},Bool.pick(Bool,valid,b,False{}),{==},
    choose(valid,q,X.Failed{},b,False{},selected(xs,ys,i,c),{==}))

def admitted(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,ready: {entry(xs,ys,id) == True{} : Bool}) ->
  A.Answer(Z.run(K.Checked{},xs,ys,S.bits64(id))):
  Equal.trans(Bool,A.accepted(Z.run(K.Checked{},xs,ys,S.bits64(id))),entry(xs,ys,id),True{},
    exact(xs,ys,id),ready)

# A scalar miss is defined. A struct with no declaration fails its
# graph on a miss, but even this row can return a cached false answer.
def example(k: Nat,bits: Nat) -> K.Rows():
  [[k,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,bits,0n,0n]]

def witness() -> {entry([],example(3n,0n),0n) == True{} : Bool}:
  {==}

def invalid() -> {entry([],example(8n,0n),0n) == False{} : Bool}:
  {==}

def warm() -> {entry([],example(8n,64n),0n) == True{} : Bool}:
  {==}

def spent() -> {room(0n,[],0n,[],0n,False{}) == False{} : Bool}:
  {==}

# The first reference reads the child's true image memo. The next
# field rejects this scan. The result is a defined false answer.
def links() -> K.Rows():
  [[0n,0n,4n,0n,0n,0n,1n,0n,0n,0n,0n],
   [0n,0n,4n,0n,0n,0n,0n,0n,0n,0n,2n]]

def samples(kind: Nat, old: Nat) -> K.Rows():
  [[7n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,old,0n,0n],
   [kind,0n,0n,9n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n,8n,0n,0n],
   [4n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,2n,0n,0n,0n]]

def positive() ->
  {Z.step(K.Checked{},links(),samples(3n,0n),0n,False{}) == Z.More{1n,True{},samples(3n,0n)} : Z.Action}:
  {==}

def omitted() -> {room(1n,links(),0n,samples(3n,0n),0n,False{}) == False{} : Bool}:
  {==}

def genuine() -> {room(2n,links(),0n,samples(3n,0n),0n,False{}) == True{} : Bool}:
  {==}

def damaged() -> {room(2n,links(),0n,samples(8n,0n),0n,False{}) == False{} : Bool}:
  {==}

def broken() ->
  {Z.finish(0n,Z.walk(2n,K.Checked{},links(),samples(3n,0n),0n,False{})) ==
   X.Flagged{False{},samples(3n,64n)} : X.Reply}:
  {==}
