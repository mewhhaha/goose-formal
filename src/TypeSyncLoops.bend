import Base
import ./Bits.bend as B
import ./BitmapMath.bend as A
import ./Bounds.bend as D
import ./BucketIndex.bend as I
import ./Enlarge.bend as E
import ./Bucket.bend as M
import ./Mix.bend as Mix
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

def renamed(+t: List<&2,List<&2,Nat>>, +n: Nat, x: Y.Index, +w: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, +goal: S.Value,
            same: {f(R.full(t,n,x)) == w : S.Value}, last: {S.chain(w,g) == goal : S.Value}) ->
  {S.chain(S.chain(R.full(t,n,x),f),g) == goal : S.Value}:
  match x:
    case Y.Index{+a,+b}:
      %Equal.sym(S.Value,f(R.full(t,n,Y.Index{a,b})),w,same) : {S.chain(_,g) == goal : S.Value} last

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

# Relink the k rows from i up to the limit n. Visits left over are not used.
def relinks(k: Nat, +spare: Nat, +guard: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, x: Y.Index, +i: Nat, +size: Nat, +sum: {Nat.add(k,i) == n : Nat},
            +few: {Z.high(30n,n) == False{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(x,i,size,n)) ->
  {X.relinks(guard,1n+Nat.add(k,spare),S.Exact{},R.full(t,n,x),S.word(i),S.word(n)) == R.full(t,n,Y.relinked(k,x,i)) : S.Value}:
  match k x:
    case 0n Y.Index{+a,+b}:
      +r = R.full(t,n,Y.Index{a,b})
      %Equal.sym(Nat,i,n,sum) : {X.relinks(guard,1n+spare,S.Exact{},r,S.word(_),S.word(n)) == r : S.Value}
      left(n,S.chain(X.link(guard,S.Exact{},r,S.word(n)), +r => S.bind(X.next(S.Exact{},S.word(n)), +i => X.relinks(guard,spare,S.Exact{},r,i,S.word(n)))),r)
    case 1n+ +j Y.Index{+a,+b}:
      relink(Nat.add(j,spare),1n+i,guard,t,n,a,b,i,size,{==},before(j,i,n,sum),few,some,kept,R.full(t,n,Y.relinked(j,Y.put(a,b,i),1n+i)),
        relinks(j,spare,guard,t,n,Y.put(a,b,i),1n+i,size,next(j,i,n,sum),few,some,after(a,b,i,size,n,kept)))

def inside(ok: Bool, +v: S.Value, yes: {ok == True{} : Bool}) -> {S.within(ok,v) == v : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: L.conflict({S.Fault{} == v : S.Value},yes)

def named(+xs: List<&2,Nat>, +n: Nat, +p: Nat, +s: Nat, +z: Nat) ->
  {S.word(B.half(Mix.fold([S.cell(xs,0n),S.cell(xs,1n),S.cell(xs,2n),S.cell(xs,5n),H.last(Nat.is_eq(S.cell(xs,0n),5n),S.cell(xs,3n),z)],n,p,29n,s))) == S.word(Y.mixed(n,p,s,xs,z)) : S.Value}:
  {==}

def keyed(+xs: List<&2,Nat>) ->
  {X.key(S.Exact{},S.Good{S.Row{xs}}) ==
   H.choice(S.Exact{},H.prefix(S.cell(xs,0n),S.cell(xs,1n),S.cell(xs,2n),S.cell(xs,5n)),S.cell(xs,3n),Nat.is_eq(S.cell(xs,0n),5n),0n) : S.Value}:
  {==}

def identity(+xs: List<&2,Nat>) -> {X.key(S.Exact{},S.Good{S.Row{xs}}) == S.word(Y.mixed(64n,B.value(M.prime()),B.value(M.seed()),xs,0n)) : S.Value}:
  %named(xs,64n,B.value(M.prime()),B.value(M.seed()),0n) : {X.key(S.Exact{},S.Good{S.Row{xs}}) == _ : S.Value}
  %H.sound(S.cell(xs,0n),S.cell(xs,1n),S.cell(xs,2n),S.cell(xs,5n),S.cell(xs,3n),0n) : {X.key(S.Exact{},S.Good{S.Row{xs}}) == _ : S.Value}
  keyed(xs)

# Hash parameters that stay names, so that no proof expands them.
def Hash(+w: Nat, +p: Nat, +s: Nat, +z: Nat) -> Data:
  +Sigma<{w == 64n : Nat}, _ => +Sigma<{p == B.value(M.prime()) : Nat}, _ => +Sigma<{s == B.value(M.seed()) : Nat}, _ => {z == 0n : Nat}>>>

def read(+xs: List<&2,Nat>, +w: Nat, +p: Nat, +s: Nat, +z: Nat, same: Hash(w,p,s,z)) ->
  {X.key(S.Exact{},S.Good{S.Row{xs}}) == S.word(Y.mixed(w,p,s,xs,z)) : S.Value}:
  (width,(prime,(seed,zero))) = same
  %Equal.sym(Nat,w,64n,width) : {X.key(S.Exact{},S.Good{S.Row{xs}}) == S.word(Y.mixed(_,p,s,xs,z)) : S.Value}
  %Equal.sym(Nat,p,B.value(M.prime()),prime) : {X.key(S.Exact{},S.Good{S.Row{xs}}) == S.word(Y.mixed(64n,_,s,xs,z)) : S.Value}
  %Equal.sym(Nat,s,B.value(M.seed()),seed) : {X.key(S.Exact{},S.Good{S.Row{xs}}) == S.word(Y.mixed(64n,B.value(M.prime()),_,xs,z)) : S.Value}
  %Equal.sym(Nat,z,0n,zero) : {X.key(S.Exact{},S.Good{S.Row{xs}}) == S.word(Y.mixed(64n,B.value(M.prime()),B.value(M.seed()),xs,_)) : S.Value}
  identity(xs)

def hashed(+t: List<&2,List<&2,Nat>>, +m: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat,
           row: {Nat.is_lt(i,S.rows(t)) == True{} : Bool}, same: {X.key(S.Exact{},S.Good{S.Row{S.row_at(t,i)}}) == S.word(h) : S.Value}) ->
  {X.hash(S.Exact{},K.full(t,m,S.Table{a},S.Table{b}),S.word(i)) == S.word(h) : S.Value}:
  +item : S.Value = S.Good{S.Row{S.row_at(t,i)}}
  %Equal.sym(S.Value,S.within(Nat.is_lt(i,S.rows(t)),item),item,inside(Nat.is_lt(i,S.rows(t)),item,row)) : {X.key(S.Exact{},_) == S.word(h) : S.Value}
  same

def pushed(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat,
           row: {Nat.is_lt(i,S.rows(t)) == True{} : Bool}, same: {X.key(S.Exact{},S.Good{S.Row{S.row_at(t,i)}}) == S.word(h) : S.Value}) ->
  {X.pushed(S.Exact{},K.full(t,i,S.Table{a},S.Table{b}),S.word(i)) == K.full(t,i,S.Table{a},S.Table{Y.linked(b,h)}) : S.Value}:
  +r = K.full(t,i,S.Table{a},S.Table{b})
  %Equal.sym(S.Value,X.hash(S.Exact{},r,S.word(i)),S.word(h),hashed(t,i,a,b,i,h,row,same)) :
    {S.update(S.apply(~S.push_row,S.member(r,17n),P.cons(S.boundary(False{},64n),P.cons(_,P.empty()))),r,17n) ==
     K.full(t,i,S.Table{a},S.Table{Y.linked(b,h)}) : S.Value}
  {==}

def longer(b: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) -> {S.rows(S.extend_cells(b,cells)) == 1n+S.rows(b) : Nat}:
  match b:
    case Nil{}: {==}
    case h <> +rest: %longer(rest,cells) : {1n+S.rows(S.extend_cells(rest,cells)) == 1n+_ : Nat} {==}

def counted(+t: List<&2,List<&2,Nat>>, +v: Nat, +i: Nat, x: Y.Index, same: {X.next(S.Exact{},S.word(i)) == S.word(v) : S.Value}) ->
  {S.update(X.next(S.Exact{},S.member(R.full(t,i,x),18n)),R.full(t,i,x),18n) == R.full(t,v,x) : S.Value}:
  match x:
    case Y.Index{+a,+b}:
      %Equal.sym(S.Value,X.next(S.Exact{},S.word(i)),S.word(v),same) : {S.update(_,K.full(t,i,S.Table{a},S.Table{b}),18n) == K.full(t,v,S.Table{a},S.Table{b}) : S.Value}
      {==}

def extended(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +h: Nat, +i: Nat, +v: Nat, +size: Nat, same: {v == 1n+i : Nat}, kept: R.Kept(Y.Index{a,b},i,size,i)) ->
  R.Kept(Y.Index{a,Y.linked(b,h)},i,size,v):
  (ok,(one,two)) = kept
  (ok,(one,
    %Equal.sym(Nat,v,1n+i,same) : {S.rows(Y.linked(b,h)) == _ : Nat}
    %two : {S.rows(Y.linked(b,h)) == 1n+_ : Nat}
    longer(b,[S.Ones{64n},S.Scalar{h}])))

# One visit of the append loop.
def append(+j: Nat, +v: Nat, +guard: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +size: Nat, +h: Nat,
           +same: {v == 1n+i : Nat}, +row: {Nat.is_lt(i,S.rows(t)) == True{} : Bool}, +few: {Z.high(30n,S.rows(t)) == False{} : Bool},
           +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(Y.Index{a,b},i,size,i), +goal: S.Value,
           hash: {X.key(S.Exact{},S.Good{S.Row{S.row_at(t,i)}}) == S.word(h) : S.Value},
           rest: {X.adds(guard,1n+j,S.Exact{},R.full(t,v,Y.put(a,Y.linked(b,h),i))) == goal : S.Value}) ->
  {X.adds(guard,2n+j,S.Exact{},K.full(t,i,S.Table{a},S.Table{b})) == goal : S.Value}:
  +r = K.full(t,i,S.Table{a},S.Table{b})
  +c = Y.linked(b,h)
  +x = Y.put(a,c,i)
  +more = S.chain(X.added(guard,S.Exact{},r), +r => X.adds(guard,1n+j,S.Exact{},r))
  %Equal.sym(S.Value,X.adds(guard,2n+j,S.Exact{},r),more,visited(i,S.rows(t),more,r,row,E.above(33n,30n,S.rows(t),few))) : {_ == goal : S.Value}
  %Equal.sym(S.Value,X.pushed(S.Exact{},r,S.word(i)),K.full(t,i,S.Table{a},S.Table{c}),pushed(t,a,b,i,h,row,hash)) :
    {S.chain(S.chain(_, +r => S.chain(X.link(guard,S.Exact{},r,S.word(i)), +r => S.update(X.next(S.Exact{},S.member(r,18n)),r,18n))),
       +r => X.adds(guard,1n+j,S.Exact{},r)) == goal : S.Value}
  %Equal.sym(S.Value,X.link(guard,S.Exact{},K.full(t,i,S.Table{a},S.Table{c}),S.word(i)),R.full(t,i,x),
      link(guard,t,i,a,c,i,size,v,%Equal.sym(Nat,v,1n+i,same) : {Nat.is_lt(i,_) == True{} : Bool} E.last(i),
        nonnegative(i,S.rows(t),row,few),some,extended(a,b,h,i,v,size,same,kept))) :
    {S.chain(S.chain(_, +r => S.update(X.next(S.Exact{},S.member(r,18n)),r,18n)), +r => X.adds(guard,1n+j,S.Exact{},r)) == goal : S.Value}
  renamed(t,i,x,R.full(t,v,x),+r => S.update(X.next(S.Exact{},S.member(r,18n)),r,18n),+r => X.adds(guard,1n+j,S.Exact{},r),goal,
    counted(t,v,i,x,advanced(v,i,S.rows(t),same,row,few)),opened(t,v,x,+r => X.adds(guard,1n+j,S.Exact{},r),goal,rest))

def grown(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +h: Nat, +i: Nat, +size: Nat, +kept: R.Kept(Y.Index{a,b},i,size,i)) ->
  R.Kept(Y.put(a,Y.linked(b,h),i),1n+i,size,1n+i):
  after(a,Y.linked(b,h),i,size,1n+i,extended(a,b,h,i,1n+i,size,{==},kept))

def ended(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +guard: Bool, +spare: Nat, +i: Nat, +n: Nat, +size: {S.rows(t) == n : Nat}, sum: {i == n : Nat}) ->
  {X.adds(guard,1n+spare,S.Exact{},K.full(t,i,S.Table{a},S.Table{b})) == R.full(t,S.rows(t),Y.Index{a,b}) : S.Value}:
  %Equal.sym(Nat,i,n,sum) : {X.adds(guard,1n+spare,S.Exact{},K.full(t,_,S.Table{a},S.Table{b})) == R.full(t,S.rows(t),Y.Index{a,b}) : S.Value}
  %size : {X.adds(guard,1n+spare,S.Exact{},K.full(t,_,S.Table{a},S.Table{b})) == R.full(t,S.rows(t),Y.Index{a,b}) : S.Value}
  +r = K.full(t,S.rows(t),S.Table{a},S.Table{b})
  left(S.rows(t),S.chain(X.added(guard,S.Exact{},r), +r => X.adds(guard,spare,S.Exact{},r)),r)

# Append a link for each of the k types from i on.
def appends(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: Hash(w,p,s,z), k: Nat, +spare: Nat, +guard: Bool, +t: List<&2,List<&2,Nat>>, x: Y.Index, +i: Nat, +size: Nat, +sum: {Nat.add(k,i) == S.rows(t) : Nat},
            +few: {Z.high(30n,S.rows(t)) == False{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(x,i,size,i)) ->
  {X.adds(guard,1n+Nat.add(k,spare),S.Exact{},R.full(t,i,x)) == R.full(t,S.rows(t),Y.appended(k,w,p,s,z,t,x,i)) : S.Value}:
  match k x:
    case 0n Y.Index{+a,+b}: ended(t,a,b,guard,spare,i,S.rows(t),{==},sum)
    case 1n+ +j Y.Index{+a,+b}:
      +h = Y.mixed(w,p,s,S.row_at(t,i),z)
      append(Nat.add(j,spare),1n+i,guard,t,a,b,i,size,h,{==},before(j,i,S.rows(t),sum),few,some,kept,R.full(t,S.rows(t),Y.appended(j,w,p,s,z,t,Y.put(a,Y.linked(b,h),i),1n+i)),
        read(S.row_at(t,i),w,p,s,z,same),
        appends(w,p,s,z,same,j,spare,guard,t,Y.put(a,Y.linked(b,h),i),1n+i,size,next(j,i,S.rows(t),sum),few,some,grown(a,b,h,i,size,kept)))
