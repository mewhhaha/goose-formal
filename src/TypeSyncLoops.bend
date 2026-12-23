import Base
import ./Bits.bend as B
import ./BitmapMath.bend as A
import ./Bounds.bend as D
import ./BucketIndex.bend as I
import ./Enlarge.bend as E
import ./OrderedLink.bend as O
import ./Residue.bend as Q
import ./RowPush.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeHash.bend as H
import ./TypeIndex.bend as X
import ./TypeIndexLink.bend as K
import ./TypeLink.bend as T
import ./TypeLinkResult.bend as L
import ./TypeSync.bend as Y
import ./TypeSyncResult.bend as R
import ./TypeSyncSize.bend as N

def advance(+i: Nat, +n: Nat, row: {Nat.is_lt(i,n) == True{} : Bool}, few: {Z.high(30n,n) == False{} : Bool}) ->
  {X.next(S.Exact{},S.word(i)) == S.word(1n+i) : S.Value}:
  A.increment(i,E.below(32n,i,E.above(2n,30n,i,R.shrunk(30n,i,n,row,few))))

def written(x: Bool, yes: {x == True{} : Bool}) -> {S.bit(x) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,x,True{},yes) : {S.bit(_) == S.bit(True{}) : S.Value} {==}

def admitted(+row: Bool, +some: Bool, +rest: S.Value, yes: {row == True{} : Bool}, more: {S.bit(some) == S.bit(True{}) : S.Value},
             last: {rest == S.bit(True{}) : S.Value}) ->
  {S.binary(S.And{},S.Exact{},S.bit(row),S.binary(S.And{},S.Exact{},S.bit(some),rest)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,row,True{},yes) : {S.binary(S.And{},S.Exact{},S.bit(_),S.binary(S.And{},S.Exact{},S.bit(some),rest)) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,S.bit(some),S.bit(True{}),more) : {S.binary(S.And{},S.Exact{},S.bit(True{}),S.binary(S.And{},S.Exact{},_,rest)) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,rest,S.bit(True{}),last) : {S.binary(S.And{},S.Exact{},S.bit(True{}),S.binary(S.And{},S.Exact{},S.bit(True{}),_)) == S.bit(True{}) : S.Value}
  {==}

# Every call meets the precondition of type_link, so checking it changes nothing.
def linked(guard: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +ok: R.Before(a,i),
           +row: {Nat.is_lt(i,S.rows(b)) == True{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(S.rows(a),0n))) == S.bit(True{}) : S.Value},
           +sign: {Z.high(63n,i) == False{} : Bool}) ->
  {X.link(guard,S.Exact{},K.full(t,n,S.Table{a},S.Table{b}),S.word(i)) == R.full(t,n,Y.put(a,b,i)) : S.Value}:
  match guard:
    case False{}: R.linking(t,n,a,b,i,ok,row,some,sign)
    case True{}:
      +r = K.full(t,n,S.Table{a},S.Table{b})
      +ready = R.ready(a,b,i,ok,row,some,sign,R.slotted(a,b,i,some))
      %Equal.sym(S.Value,X.allowed(S.Exact{},r,S.word(i)),S.bit(True{}),
          admitted(Nat.is_lt(i,S.rows(b)),Cmp.is_gt(Z.compare(S.rows(a),0n)),O.ready(b,i,O.cell(a,O.chosen(a,b,i),0n),O.cell(a,O.chosen(a,b,i),1n)),row,some,ready)) :
        {S.choose(_,T.steps(r,S.word(i),S.Exact{}),S.Fault{}) == R.full(t,n,Y.put(a,b,i)) : S.Value}
      R.linking(t,n,a,b,i,ok,row,some,sign)

def positive(+size: Nat, +count: Nat, same: {count == size : Nat}, some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}) ->
  {S.bit(Cmp.is_gt(Z.compare(count,0n))) == S.bit(True{}) : S.Value}:
  %Equal.sym(Nat,count,size,same) : {S.bit(Cmp.is_gt(Z.compare(_,0n))) == S.bit(True{}) : S.Value} some

def nonnegative(+i: Nat, +n: Nat, row: {Nat.is_lt(i,n) == True{} : Bool}, few: {Z.high(30n,n) == False{} : Bool}) -> {Z.high(63n,i) == False{} : Bool}:
  E.above(33n,30n,i,R.shrunk(30n,i,n,row,few))

def before(+j: Nat, +i: Nat, +n: Nat, sum: {Nat.add(1n+j,i) == n : Nat}) -> {Nat.is_lt(i,n) == True{} : Bool}:
  %sum : {Nat.is_lt(i,_) == True{} : Bool}
  %D.right_succ(j,i) : {Nat.is_lt(i,_) == True{} : Bool}

  R.later_by(j,i)

def visited(+i: Nat, +n: Nat, +more: S.Value, +stay: S.Value, row: {Nat.is_lt(i,n) == True{} : Bool}, few: {Z.high(63n,n) == False{} : Bool}) ->
  {S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.word(n)),more,stay) == more : S.Value}:
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,n)),True{},R.signed(i,n,R.whichever(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,n),row),few)) :
    {S.choose(S.bit(_),more,stay) == more : S.Value}
  {==}

def left(+n: Nat, +more: S.Value, +stay: S.Value) ->
  {S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(n),S.word(n)),more,stay) == stay : S.Value}:
  %Equal.sym(Cmp,Z.compare(n,n),EQ{},L.unordered(Z.high(63n,n),n)) : {S.choose(S.bit(Cmp.is_lt(_)),more,stay) == stay : S.Value}
  {==}

# One more row keeps what the next step needs.
def after(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +size: Nat, +count: Nat, kept: R.Kept(Y.Index{a,b},i,size,count)) ->
  R.Kept(Y.put(a,b,i),1n+i,size,count):
  (ok,(one,two)) = kept
  %one : R.Kept(Y.put(a,b,i),1n+i,_,count)
  %two : R.Kept(Y.put(a,b,i),1n+i,S.rows(a),_)
  R.keeps(a,b,i,ok)

def next(+j: Nat, +i: Nat, +n: Nat, sum: {Nat.add(1n+j,i) == n : Nat}) -> {Nat.add(j,1n+i) == n : Nat}:
  %Equal.sym(Nat,Nat.add(j,1n+i),1n+Nat.add(j,i),D.right_succ(j,i)) : {_ == n : Nat} sum

def tables(k: Nat, x: Y.Index, +i: Nat, +size: Nat, +n: Nat, +count: Nat, +sum: {Nat.add(k,i) == n : Nat}, +kept: R.Kept(x,i,size,count)) ->
  R.Kept(Y.relinked(k,x,i),n,size,count):
  match k x:
    case 0n Y.Index{+a,+b}: %sum : R.Kept(Y.Index{a,b},_,size,count) kept
    case 1n+ +j Y.Index{+a,+b}: tables(j,Y.put(a,b,i),1n+i,size,n,count,next(j,i,n,sum),after(a,b,i,size,count,kept))

def link(+guard: Bool, +t: List<&2,List<&2,Nat>>, +m: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +size: Nat, +count: Nat,
         +row: {Nat.is_lt(i,count) == True{} : Bool}, +sign: {Z.high(63n,i) == False{} : Bool},
         +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, kept: R.Kept(Y.Index{a,b},i,size,count)) ->
  {X.link(guard,S.Exact{},K.full(t,m,S.Table{a},S.Table{b}),S.word(i)) == R.full(t,m,Y.put(a,b,i)) : S.Value}:
  (ok,(one,two)) = kept
  linked(guard,t,m,a,b,i,ok,%Equal.sym(Nat,S.rows(b),count,two) : {Nat.is_lt(i,_) == True{} : Bool} row,positive(size,S.rows(a),one,some),sign)

# A record is always there, so its continuation runs.
def opened(+t: List<&2,List<&2,Nat>>, +n: Nat, x: Y.Index, -f: @+v:S.Value -> S.Value, +goal: S.Value, same: {f(R.full(t,n,x)) == goal : S.Value}) ->
  {S.chain(R.full(t,n,x),f) == goal : S.Value}:
  match x:
    case Y.Index{a,b}: same

def advanced(+v: Nat, +i: Nat, +n: Nat, same: {v == 1n+i : Nat}, row: {Nat.is_lt(i,n) == True{} : Bool}, few: {Z.high(30n,n) == False{} : Bool}) ->
  {X.next(S.Exact{},S.word(i)) == S.word(v) : S.Value}:
  %Equal.sym(Nat,v,1n+i,same) : {X.next(S.Exact{},S.word(i)) == S.word(_) : S.Value} advance(i,n,row,few)

# One visit of the relink loop. The next row stays a variable, so that
# checking this step does not evaluate the step behind it.
def relink(+j: Nat, +v: Nat, +guard: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +size: Nat,
           +same: {v == 1n+i : Nat}, +row: {Nat.is_lt(i,n) == True{} : Bool}, +few: {Z.high(30n,n) == False{} : Bool},
           +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(Y.Index{a,b},i,size,n), +goal: S.Value,
           rest: {X.relinks(guard,1n+j,S.Exact{},R.full(t,n,Y.put(a,b,i)),S.word(v),S.word(n)) == goal : S.Value}) ->
  {X.relinks(guard,2n+j,S.Exact{},K.full(t,n,S.Table{a},S.Table{b}),S.word(i),S.word(n)) == goal : S.Value}:
  +r = K.full(t,n,S.Table{a},S.Table{b})
  +x = Y.put(a,b,i)
  +more = S.chain(X.link(guard,S.Exact{},r,S.word(i)), +r => S.bind(X.next(S.Exact{},S.word(i)), +i => X.relinks(guard,1n+j,S.Exact{},r,i,S.word(n))))
  %Equal.sym(S.Value,X.relinks(guard,2n+j,S.Exact{},r,S.word(i),S.word(n)),more,visited(i,n,more,r,row,E.above(33n,30n,n,few))) : {_ == goal : S.Value}
  %Equal.sym(S.Value,X.link(guard,S.Exact{},r,S.word(i)),R.full(t,n,x),link(guard,t,n,a,b,i,size,n,row,nonnegative(i,n,row,few),some,kept)) :
    {S.chain(_, +r => S.bind(X.next(S.Exact{},S.word(i)), +i => X.relinks(guard,1n+j,S.Exact{},r,i,S.word(n)))) == goal : S.Value}
  %Equal.sym(S.Value,X.next(S.Exact{},S.word(i)),S.word(v),advanced(v,i,n,same,row,few)) :
    {S.chain(R.full(t,n,x), +r => S.bind(_, +i => X.relinks(guard,1n+j,S.Exact{},r,i,S.word(n)))) == goal : S.Value}
  opened(t,n,x,+r => X.relinks(guard,1n+j,S.Exact{},r,S.word(v),S.word(n)),goal,rest)

# Relink the k rows from i up to the limit n.
def relinks(k: Nat, +guard: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, x: Y.Index, +i: Nat, +size: Nat, +sum: {Nat.add(k,i) == n : Nat},
            +few: {Z.high(30n,n) == False{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(x,i,size,n)) ->
  {X.relinks(guard,1n+k,S.Exact{},R.full(t,n,x),S.word(i),S.word(n)) == R.full(t,n,Y.relinked(k,x,i)) : S.Value}:
  match k x:
    case 0n Y.Index{+a,+b}:
      +r = R.full(t,n,Y.Index{a,b})
      %Equal.sym(Nat,i,n,sum) : {X.relinks(guard,1n,S.Exact{},r,S.word(_),S.word(n)) == r : S.Value}
      left(n,S.chain(X.link(guard,S.Exact{},r,S.word(n)), +r => S.bind(X.next(S.Exact{},S.word(n)), +i => X.relinks(guard,0n,S.Exact{},r,i,S.word(n)))),r)
    case 1n+ +j Y.Index{+a,+b}:
      relink(j,1n+i,guard,t,n,a,b,i,size,{==},before(j,i,n,sum),few,some,kept,R.full(t,n,Y.relinked(j,Y.put(a,b,i),1n+i)),
        relinks(j,guard,t,n,Y.put(a,b,i),1n+i,size,next(j,i,n,sum),few,some,after(a,b,i,size,n,kept)))
