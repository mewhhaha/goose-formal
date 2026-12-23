import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
import ./RootLists.bend as L
import ./RootCopy.bend as P
import ./RootWalk.bend as N
import ./RootTree.bend as T
import ./RootTables.bend as K
import ./Wasm.bend as W

# The function around its walk, for heads that are already known.
def around(+from: S.Value, +own: S.Value, +owner: S.Value, +indexed: S.Value, +later: S.Value) -> S.Value:
  S.seq(from,S.choose(S.binary(S.SignedLt{},S.Exact{},from,S.word(0n)),owner,S.seq(own,S.choose(S.binary(S.Eq{},S.Exact{},own,from),owner,
    S.choose(S.binary(S.SignedLt{},S.Exact{},own,S.word(0n)),indexed,S.seq(from,later))))))

# check_root_index with a head that has not been narrowed yet.
def store(+side: Bool, +owner: S.Value, +i: Nat, +v: S.Value) -> S.Value:
  +key = K.key(side)
  +table = S.member(owner,key)
  +grown = S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(table),S.word(i)),
    S.update(S.apply(~S.resize,table,S.Good{S.Pair{S.Word{S.sum(64n,i,1n)},S.PendingRow{[S.Ones{32n}]}}}),owner,key),owner)
  S.seq(grown,S.update(S.apply(~S.revise,S.member(grown,key),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),v))),grown,key))

def index(+owner: S.Value, +a: Nat, +from: S.Value) -> S.Value:
  +v = S.apply(~S.narrow,S.word(32n),from)
  S.seq(from,S.choose(S.bit(Cmp.is_ge(Z.compare(a,0n))),store(True{},owner,a,v),store(False{},owner,L.key_index(a),v)))

def scope(+owner: S.Value, +a: S.Value, +b: S.Value, +from: S.Value, +own: S.Value) -> G.Env:
  G.Bind{12n,from,G.Bind{7n,own,G.Bind{6n,from,G.Bind{2n,b,G.Bind{1n,a,G.Bind{0n,owner,G.EmptyEnv{}}}}}}}

def framed(+walk: G.Expr, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) ->
  {G.execute(P.plant(C.tree(),walk),T.plain(L.receiver(rows,xs,ys),S.word(a),S.word(b)),S.Modulo{m}) ==
   around(P.head(xs,ys,b),P.head(xs,ys,a),L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,P.head(xs,ys,b)),
     G.execute(walk,scope(L.receiver(rows,xs,ys),S.word(a),S.word(b),P.head(xs,ys,b),P.head(xs,ys,a)),S.Modulo{m})) : S.Value}:
  {==}

def limit(+x: Nat, +owner: S.Value, +index: S.Value, +walk: S.Value) ->
  {around(S.word(x),S.boundary(True{},0n),owner,index,walk) == S.choose(S.bit(Cmp.is_lt(Z.compare(x,0n))),owner,
    S.choose(S.bit(S.negative_equal(0n,x)),owner,index)) : S.Value}:
  {==}

def words(+x: Nat, +y: Nat, +owner: S.Value, +index: S.Value, +walk: S.Value) ->
  {around(S.word(x),S.word(y),owner,index,walk) == S.choose(S.bit(Cmp.is_lt(Z.compare(x,0n))),owner,
    S.choose(S.bit(Nat.is_eq(y,x)),owner,S.choose(S.bit(Cmp.is_lt(Z.compare(y,0n))),index,walk))) : S.Value}:
  {==}

def ends(+own: S.Value, +owner: S.Value, +index: S.Value, +walk: S.Value) -> {around(S.boundary(True{},0n),own,owner,index,walk) == owner : S.Value}:
  {==}

def grows(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +x: Nat) ->
  {index(L.receiver(rows,xs,ys),a,S.word(x)) == P.shared(rows,xs,ys,a,x) : S.Value}:
  {==}

# The walk in the scope that the function builds for it.
def walked(+from: S.Value, +own: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> S.Value:
  G.execute(T.rounds(rows),scope(L.receiver(rows,xs,ys),S.word(a),S.word(b),from,own),S.Modulo{m})

def walks(+x: Nat, +y: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> {walked(S.word(x),S.word(y),rows,xs,ys,a,b,m) == P.copying(1n+S.rows(rows),rows,xs,ys,a,x,y) : S.Value}:
  N.walk(1n+S.rows(rows),scope(L.receiver(rows,xs,ys),S.word(a),S.word(b),S.word(x),S.word(y)),rows,xs,ys,a,x,y,m,{==})

def word_arms(+up: Cmp, +equal: Bool, +full: Cmp, +owner: S.Value, +index: S.Value, +shared: S.Value, +walk: S.Value, +copy: S.Value,
              one: {index == shared : S.Value}, two: {walk == copy : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(up)),owner,S.choose(S.bit(equal),owner,S.choose(S.bit(Cmp.is_lt(full)),index,walk))) ==
   S.choose(S.bit(Cmp.is_ge(up)),S.choose(S.bit(Bool.not(equal)),S.choose(S.bit(Cmp.is_ge(full)),copy,shared),owner),owner) : S.Value}:
  match up equal full:
    case LT{} _ _: {==}
    case EQ{} True{} _: {==}
    case GT{} True{} _: {==}
    case EQ{} False{} LT{}: one
    case GT{} False{} LT{}: one
    case EQ{} False{} EQ{}: two
    case GT{} False{} EQ{}: two
    case EQ{} False{} GT{}: two
    case GT{} False{} GT{}: two

def limit_arms(+up: Cmp, +equal: Bool, +owner: S.Value, +index: S.Value, +shared: S.Value, one: {index == shared : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(up)),owner,S.choose(S.bit(equal),owner,index)) ==
   S.choose(S.bit(Cmp.is_ge(up)),S.choose(S.bit(Bool.not(equal)),shared,owner),owner) : S.Value}:
  match up equal:
    case LT{} _: {==}
    case EQ{} True{}: {==}
    case GT{} True{}: {==}
    case EQ{} False{}: one
    case GT{} False{}: one

# Both heads are words.
def both(+x: Nat, +y: Nat, +owner: S.Value, +index: S.Value, +shared: S.Value, +walk: S.Value, +copy: S.Value,
         one: {index == shared : S.Value}, two: {walk == copy : S.Value}) ->
  {around(S.word(x),S.word(y),owner,index,walk) == P.listed(S.word(x),P.choice(x,S.word(y),copy,shared,owner),owner) : S.Value}:
  N.joined(around(S.word(x),S.word(y),owner,index,walk),S.choose(S.bit(Cmp.is_lt(Z.compare(x,0n))),owner,S.choose(S.bit(Nat.is_eq(y,x)),owner,S.choose(S.bit(Cmp.is_lt(Z.compare(y,0n))),index,walk))),
    P.listed(S.word(x),P.choice(x,S.word(y),copy,shared,owner),owner),words(x,y,owner,index,walk),
    word_arms(Z.compare(x,0n),Nat.is_eq(y,x),Z.compare(y,0n),owner,index,shared,walk,copy,one,two))

def unlisted(+x: Nat, +owner: S.Value, +index: S.Value, +shared: S.Value, +walk: S.Value, +copy: S.Value, one: {index == shared : S.Value}) ->
  {around(S.word(x),S.boundary(True{},0n),owner,index,walk) == P.listed(S.word(x),P.choice(x,S.boundary(True{},0n),copy,shared,owner),owner) : S.Value}:
  N.joined(around(S.word(x),S.boundary(True{},0n),owner,index,walk),S.choose(S.bit(Cmp.is_lt(Z.compare(x,0n))),owner,S.choose(S.bit(S.negative_equal(0n,x)),owner,index)),
    P.listed(S.word(x),P.choice(x,S.boundary(True{},0n),copy,shared,owner),owner),limit(x,owner,index,walk),
    limit_arms(Z.compare(x,0n),S.negative_equal(0n,x),owner,index,shared,one))

def failed(+up: Cmp, +owner: S.Value) -> {S.choose(S.bit(Cmp.is_lt(up)),owner,S.Fault{}) == S.choose(S.bit(Cmp.is_ge(up)),S.Fault{},owner) : S.Value}:
  match up:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def unread(+x: Nat, +owner: S.Value, +index: S.Value, +shared: S.Value, +walk: S.Value, +copy: S.Value) ->
  {around(S.word(x),S.Fault{},owner,index,walk) == P.listed(S.word(x),P.choice(x,S.Fault{},copy,shared,owner),owner) : S.Value}:
  failed(Z.compare(x,0n),owner)

# The destination's head, for a source head that is a word.
def Inner(+own: S.Value, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Type:
  {around(S.word(x),own,L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,S.word(x)),walked(S.word(x),own,rows,xs,ys,a,b,m)) ==
   P.listed(S.word(x),P.choice(x,own,P.copying(1n+S.rows(rows),rows,xs,ys,a,x,W.number_of(own)),P.shared(rows,xs,ys,a,x),L.receiver(rows,xs,ys)),L.receiver(rows,xs,ys)) : S.Value}

def renamed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +x: Nat, +y: Nat, +z: Nat, +run: S.Value, same: {y == z : Nat},
            rest: {run == P.copying(1n+S.rows(rows),rows,xs,ys,a,x,y) : S.Value}) -> {run == P.copying(1n+S.rows(rows),rows,xs,ys,a,x,z) : S.Value}:
  %same : {run == P.copying(1n+S.rows(rows),rows,xs,ys,a,x,_) : S.Value}
    rest

def inner_word(+y: Nat, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Inner(S.word(y),x,rows,xs,ys,a,b,m):
  both(x,y,L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,S.word(x)),P.shared(rows,xs,ys,a,x),walked(S.word(x),S.word(y),rows,xs,ys,a,b,m),
    P.copying(1n+S.rows(rows),rows,xs,ys,a,x,W.number_of(S.word(y))),grows(rows,xs,ys,a,x),
    renamed(rows,xs,ys,a,x,y,W.number_of(S.word(y)),walked(S.word(x),S.word(y),rows,xs,ys,a,b,m),{==},walks(x,y,rows,xs,ys,a,b,m)))

def inner_limit(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Inner(S.boundary(True{},0n),x,rows,xs,ys,a,b,m):
  unlisted(x,L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,S.word(x)),P.shared(rows,xs,ys,a,x),walked(S.word(x),S.boundary(True{},0n),rows,xs,ys,a,b,m),
    P.copying(1n+S.rows(rows),rows,xs,ys,a,x,W.number_of(S.boundary(True{},0n))),grows(rows,xs,ys,a,x))

def inner_fault(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Inner(S.Fault{},x,rows,xs,ys,a,b,m):
  unread(x,L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,S.word(x)),P.shared(rows,xs,ys,a,x),walked(S.word(x),S.Fault{},rows,xs,ys,a,b,m),
    P.copying(1n+S.rows(rows),rows,xs,ys,a,x,W.number_of(S.Fault{})))

def inner_replaced(+one: S.Value, +two: S.Value, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat, same: {one == two : S.Value}, known: Inner(two,x,rows,xs,ys,a,b,m)) -> Inner(one,x,rows,xs,ys,a,b,m):
  %Equal.sym(S.Value,one,two,same) : Inner(_,x,rows,xs,ys,a,b,m)
    known

def inner_case(+past: Bool, +inside: Bool, +v: Nat, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Inner(P.loaded(past,inside,v),x,rows,xs,ys,a,b,m):
  match past inside:
    case True{} _: inner_replaced(P.loaded(True{},inside,v),S.boundary(True{},0n),x,rows,xs,ys,a,b,m,{==},inner_limit(x,rows,xs,ys,a,b,m))
    case False{} False{}: inner_replaced(P.loaded(False{},False{},v),S.Fault{},x,rows,xs,ys,a,b,m,{==},inner_fault(x,rows,xs,ys,a,b,m))
    case False{} True{}: inner_replaced(P.loaded(False{},True{},v),S.word(B.extend(31n,32n,v)),x,rows,xs,ys,a,b,m,{==},inner_word(B.extend(31n,32n,v),x,rows,xs,ys,a,b,m))

def inner_table(+zs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Inner(L.source_head(zs,i),x,rows,xs,ys,a,b,m):
  +past = Cmp.is_ge(Z.compare(i,S.rows(zs)))
  +inside = Nat.is_lt(i,S.rows(zs))
  +v = S.cell(S.row_at(zs,i),0n)
  inner_replaced(L.source_head(zs,i),P.loaded(past,inside,v),x,rows,xs,ys,a,b,m,{==},inner_case(past,inside,v,x,rows,xs,ys,a,b,m))

def inner_choice(+sign: Cmp, +i: Nat, +j: Nat, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Inner(L.first(xs,ys,i,j,sign),x,rows,xs,ys,a,b,m):
  match sign:
    case LT{}: inner_replaced(L.first(xs,ys,i,j,LT{}),L.source_head(ys,j),x,rows,xs,ys,a,b,m,{==},inner_table(ys,j,x,rows,xs,ys,a,b,m))
    case EQ{}: inner_replaced(L.first(xs,ys,i,j,EQ{}),L.source_head(xs,i),x,rows,xs,ys,a,b,m,{==},inner_table(xs,i,x,rows,xs,ys,a,b,m))
    case GT{}: inner_replaced(L.first(xs,ys,i,j,GT{}),L.source_head(xs,i),x,rows,xs,ys,a,b,m,{==},inner_table(xs,i,x,rows,xs,ys,a,b,m))

def Outer(+from: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Type:
  {around(from,P.head(xs,ys,a),L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,from),walked(from,P.head(xs,ys,a),rows,xs,ys,a,b,m)) ==
   P.copied(rows,xs,ys,a,from,P.head(xs,ys,a)) : S.Value}

def outer_renamed(+run: S.Value, +x: Nat, +z: Nat, +own: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat, same: {x == z : Nat},
                  rest: {run == P.listed(S.word(x),P.opening(rows,xs,ys,a,x,own),L.receiver(rows,xs,ys)) : S.Value}) ->
  {run == P.listed(S.word(x),P.opening(rows,xs,ys,a,z,own),L.receiver(rows,xs,ys)) : S.Value}:
  %same : {run == P.listed(S.word(x),P.opening(rows,xs,ys,a,_,own),L.receiver(rows,xs,ys)) : S.Value}
    rest

def inner_head(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Inner(P.head(xs,ys,a),x,rows,xs,ys,a,b,m):
  inner_replaced(P.head(xs,ys,a),L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),x,rows,xs,ys,a,b,m,{==},inner_choice(Z.compare(a,0n),a,L.key_index(a),x,rows,xs,ys,a,b,m))

def inner_opened(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) ->
  {around(S.word(x),P.head(xs,ys,a),L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,S.word(x)),walked(S.word(x),P.head(xs,ys,a),rows,xs,ys,a,b,m)) ==
   P.listed(S.word(x),P.opening(rows,xs,ys,a,x,P.head(xs,ys,a)),L.receiver(rows,xs,ys)) : S.Value}:
  inner_head(x,rows,xs,ys,a,b,m)

def outer_word(+x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Outer(S.word(x),rows,xs,ys,a,b,m):
  outer_renamed(around(S.word(x),P.head(xs,ys,a),L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,S.word(x)),walked(S.word(x),P.head(xs,ys,a),rows,xs,ys,a,b,m)),
    x,W.number_of(S.word(x)),P.head(xs,ys,a),rows,xs,ys,a,b,m,{==},inner_opened(x,rows,xs,ys,a,b,m))

def outer_limit(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Outer(S.boundary(True{},0n),rows,xs,ys,a,b,m):
  ends(P.head(xs,ys,a),L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,S.boundary(True{},0n)),walked(S.boundary(True{},0n),P.head(xs,ys,a),rows,xs,ys,a,b,m))

def outer_fault(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Outer(S.Fault{},rows,xs,ys,a,b,m):
  {==}

def outer_replaced(+one: S.Value, +two: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat, same: {one == two : S.Value}, known: Outer(two,rows,xs,ys,a,b,m)) -> Outer(one,rows,xs,ys,a,b,m):
  %Equal.sym(S.Value,one,two,same) : Outer(_,rows,xs,ys,a,b,m)
    known

def outer_case(+past: Bool, +inside: Bool, +v: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Outer(P.loaded(past,inside,v),rows,xs,ys,a,b,m):
  match past inside:
    case True{} _: outer_replaced(P.loaded(True{},inside,v),S.boundary(True{},0n),rows,xs,ys,a,b,m,{==},outer_limit(rows,xs,ys,a,b,m))
    case False{} False{}: outer_replaced(P.loaded(False{},False{},v),S.Fault{},rows,xs,ys,a,b,m,{==},outer_fault(rows,xs,ys,a,b,m))
    case False{} True{}: outer_replaced(P.loaded(False{},True{},v),S.word(B.extend(31n,32n,v)),rows,xs,ys,a,b,m,{==},outer_word(B.extend(31n,32n,v),rows,xs,ys,a,b,m))

def outer_table(+zs: List<&2,List<&2,Nat>>, +i: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Outer(L.source_head(zs,i),rows,xs,ys,a,b,m):
  +past = Cmp.is_ge(Z.compare(i,S.rows(zs)))
  +inside = Nat.is_lt(i,S.rows(zs))
  +v = S.cell(S.row_at(zs,i),0n)
  outer_replaced(L.source_head(zs,i),P.loaded(past,inside,v),rows,xs,ys,a,b,m,{==},outer_case(past,inside,v,rows,xs,ys,a,b,m))

def outer_choice(+sign: Cmp, +i: Nat, +j: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Outer(L.first(xs,ys,i,j,sign),rows,xs,ys,a,b,m):
  match sign:
    case LT{}: outer_replaced(L.first(xs,ys,i,j,LT{}),L.source_head(ys,j),rows,xs,ys,a,b,m,{==},outer_table(ys,j,rows,xs,ys,a,b,m))
    case EQ{}: outer_replaced(L.first(xs,ys,i,j,EQ{}),L.source_head(xs,i),rows,xs,ys,a,b,m,{==},outer_table(xs,i,rows,xs,ys,a,b,m))
    case GT{}: outer_replaced(L.first(xs,ys,i,j,GT{}),L.source_head(xs,i),rows,xs,ys,a,b,m,{==},outer_table(xs,i,rows,xs,ys,a,b,m))

def outer_head(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) -> Outer(P.head(xs,ys,b),rows,xs,ys,a,b,m):
  outer_replaced(P.head(xs,ys,b),L.first(xs,ys,b,L.key_index(b),Z.compare(b,0n)),rows,xs,ys,a,b,m,{==},outer_choice(Z.compare(b,0n),b,L.key_index(b),rows,xs,ys,a,b,m))

def entered(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) ->
  {G.execute(P.plant(C.tree(),T.rounds(rows)),T.plain(L.receiver(rows,xs,ys),S.word(a),S.word(b)),S.Modulo{m}) ==
   around(P.head(xs,ys,b),P.head(xs,ys,a),L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,P.head(xs,ys,b)),walked(P.head(xs,ys,b),P.head(xs,ys,a),rows,xs,ys,a,b,m)) : S.Value}:
  framed(T.rounds(rows),rows,xs,ys,a,b,m)

def prepared(+env: G.Env, +expanded: G.Expr, +m: Nat, +goal: S.Value, same: {G.prepare(C.tree(),env) == expanded : G.Expr},
             rest: {G.execute(expanded,env,S.Modulo{m}) == goal : S.Value}) -> {G.eval(C.tree(),env,S.Modulo{m}) == goal : S.Value}:
  %Equal.sym(G.Expr,G.prepare(C.tree(),env),expanded,same) : {G.execute(_,env,S.Modulo{m}) == goal : S.Value}
    rest

def source(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) ->
  {G.eval(C.tree(),T.plain(L.receiver(rows,xs,ys),S.word(a),S.word(b)),S.Modulo{m}) == P.copied(rows,xs,ys,a,P.head(xs,ys,b),P.head(xs,ys,a)) : S.Value}:
  +env = T.plain(L.receiver(rows,xs,ys),S.word(a),S.word(b))
  +goal = P.copied(rows,xs,ys,a,P.head(xs,ys,b),P.head(xs,ys,a))
  prepared(env,P.plant(C.tree(),T.rounds(rows)),m,goal,T.unrolled(rows,xs,ys,S.word(a),S.word(b)),
    N.joined(G.execute(P.plant(C.tree(),T.rounds(rows)),env,S.Modulo{m}),
      around(P.head(xs,ys,b),P.head(xs,ys,a),L.receiver(rows,xs,ys),index(L.receiver(rows,xs,ys),a,P.head(xs,ys,b)),walked(P.head(xs,ys,b),P.head(xs,ys,a),rows,xs,ys,a,b,m)),goal,
      entered(rows,xs,ys,a,b,m),outer_head(rows,xs,ys,a,b,m)))
