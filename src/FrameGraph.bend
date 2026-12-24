import Base
import ./ImageGraph.bend as I
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
import ./RegionGraph.bend as E
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as V
import ./StorageGraph.bend as H
import ./TailGraph.bend as T
import ./TailRule.bend as U

def frames() -> S.Frames:
  S.FrameColumns{7n,11n,26n,21n,25n,2n,5n,43n}

def valid(s: S.Schedule,skip: Bool,loose: Bool,xs: U.Rows(),ys: U.Rows(),at: D.Cursor) -> Bool:
  S.frame(s,A.shape(),H.arrays(),13n,4n,0n,E.memo(),T.tails(),frames(),skip,loose,xs,ys,D.index(at))

def weight(s: S.Schedule,skip: Bool,xs: U.Rows(),ys: U.Rows(),at: D.Cursor) -> Nat:
  S.frame_weight(s,A.shape(),13n,4n,E.memo(),T.tails(),frames(),skip,xs,ys,D.index(at))

def allowed(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Bool:
  S.frame_allowed(A.shape(),H.arrays(),13n,4n,0n,E.memo(),T.tails(),frames(),xs,ys,S.word(i))

def query(s: S.Schedule,xs: U.Rows(),ys: U.Rows(),i: Nat) -> Bool:
  valid(s,False{},False{},xs,ys,D.At{i})

def score(s: S.Schedule,xs: U.Rows(),ys: U.Rows(),i: Nat) -> Nat:
  weight(s,False{},xs,ys,D.At{i})

def cached(+ys: U.Rows(),+i: Nat) -> Nat:
  S.frame_cached(E.memo(),frames(),S.row_at(ys,i),i)

def answered(+ys: U.Rows(),+i: Nat) -> Bool:
  S.frame_hit(E.memo(),25n,S.row_at(ys,i),i)

# The parts of the condition, in the terms of the rule.
def decl(row: List<&2,Nat>) -> Nat:
  S.cell(row,3n)

def stop(row: List<&2,Nat>) -> Nat:
  S.cell(row,16n)

def rooted(+xs: U.Rows(),+row: List<&2,Nat>) -> Bool:
  Bool.and(T.named(row),D.root(S.row_at(xs,decl(row))))

def ends(+xs: U.Rows(),+row: List<&2,Nat>) -> Bool:
  Bool.and(Bool.and(T.named(row),Bool.not(rooted(xs,row))),D.nonnegative(stop(row)))

def last(+xs: U.Rows(),+row: List<&2,Nat>) -> Nat:
  D.wide(S.row_at(xs,stop(row)),10n)

def choice(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),9n),D.nonnegative(decl(row)))

def loose(+xs: U.Rows(),+row: List<&2,Nat>) -> Bool:
  Bool.or(rooted(xs,row),choice(row))

def skip(row: List<&2,Nat>) -> Bool:
  Nat.is_eq(S.cell(row,0n),8n)

def own(+row: List<&2,Nat>) -> Nat:
  Nat.add(32n,Nat.add(S.frame_size(S.cell(row,7n)),S.frame_size(S.cell(row,11n))))

def images(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Bool:
  +row = S.row_at(ys,i)
  Bool.and(E.call(xs,ys,i),Bool.or(Nat.is_ne(S.cell(row,0n),5n),
    Bool.or(Nat.is_ne(S.cell(row,9n),3n),T.image(xs,ys,S.cell(row,1n)))))

def tail(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,sub: Bool) -> Bool:
  +row = S.row_at(ys,i)
  Bool.and(Bool.or(Bool.not(answered(ys,i)),ends(xs,row)),
    Bool.and(Bool.or(rooted(xs,row),T.allowed(xs,ys,i)),
      Bool.pick(Bool,ends(xs,row),Bool.and(Nat.is_lt(stop(row),S.rows(xs)),sub),True{})))

def fields(s: S.Schedule,+xs: U.Rows(),ys: U.Rows(),+row: List<&2,Nat>) -> Bool:
  valid(s,skip(row),loose(xs,row),xs,ys,R.first(xs,row))

def sum(s: S.Schedule,+xs: U.Rows(),ys: U.Rows(),+row: List<&2,Nat>) -> Nat:
  weight(s,skip(row),xs,ys,R.first(xs,row))

def level(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Bool:
  +row = S.row_at(ys,i)
  Bool.and(K.small(i),Bool.and(images(xs,ys,i),
    Bool.and(Bool.or(Bool.not(T.named(row)),Nat.is_lt(decl(row),S.rows(xs))),
      Bool.and(tail(xs,ys,i,query(sub,xs,ys,last(xs,row))),
        Bool.and(Bool.or(Bool.not(choice(row)),T.width(xs,ys,i)),fields(S.Visit{sub,rest},xs,ys,row))))))

def cost(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+row: List<&2,Nat>) -> Nat:
  Nat.add(own(row),Nat.add(Bool.pick(Nat,ends(xs,row),score(sub,xs,ys,last(xs,row)),0n),sum(S.Visit{sub,rest},xs,ys,row)))

# The trusted condition is stated for any column layout. For the layout of
# the compiler tables it is the same test as the one above.
def unfold(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {query(S.Query{S.Visit{sub,rest}},xs,ys,i) == Bool.or(X.outside(i,ys),level(sub,rest,xs,ys,i)) : Bool}:
  +row = S.row_at(ys,i)
  +s : S.Schedule = S.Visit{sub,rest}
  +here = Bool.or(Bool.not(choice(row)),T.width(xs,ys,i))
  %E.index(xs,row) :
    {query(S.Query{s},xs,ys,i) == Bool.or(X.outside(i,ys),Bool.and(K.small(i),Bool.and(images(xs,ys,i),
      Bool.and(Bool.or(Bool.not(T.named(row)),Nat.is_lt(decl(row),S.rows(xs))),
        Bool.and(tail(xs,ys,i,query(sub,xs,ys,last(xs,row))),Bool.and(here,
          S.frame(s,A.shape(),H.arrays(),13n,4n,0n,E.memo(),T.tails(),frames(),skip(row),loose(xs,row),xs,ys,_))))))) : Bool}
  {==}

def amount(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {score(S.Query{S.Visit{sub,rest}},xs,ys,i) ==
   Bool.pick(Nat,X.outside(i,ys),0n,S.region_max(cached(ys,i),cost(sub,rest,xs,ys,S.row_at(ys,i)))) : Nat}:
  +row = S.row_at(ys,i)
  +s : S.Schedule = S.Visit{sub,rest}
  %E.index(xs,row) :
    {score(S.Query{s},xs,ys,i) == Bool.pick(Nat,X.outside(i,ys),0n,S.region_max(cached(ys,i),
      Nat.add(own(row),Nat.add(Bool.pick(Nat,ends(xs,row),score(sub,xs,ys,last(xs,row)),0n),
        S.frame_weight(s,A.shape(),13n,4n,E.memo(),T.tails(),frames(),skip(row),xs,ys,_))))) : Nat}
  {==}

# One link of a field scan.
def active(+skip: Bool,+row: List<&2,Nat>) -> Bool:
  Bool.or(Bool.not(skip),D.active(row))

def inside(+loose: Bool,+ys: U.Rows(),+k: Nat) -> Bool:
  Bool.or(Bool.and(loose,Cmp.is_lt(Z.compare(k,0n))),Nat.is_lt(k,S.rows(ys)))

def link(+sub: S.Schedule,+rest: S.Schedule,+skip: Bool,+loose: Bool,+xs: U.Rows(),+ys: U.Rows(),+j: Nat) -> Bool:
  +row = S.row_at(xs,j)
  +k = D.wide(row,10n)
  Bool.pick(Bool,D.nonnegative(j),Bool.and(Nat.is_lt(j,S.rows(xs)),
    Bool.and(Bool.pick(Bool,active(skip,row),Bool.and(inside(loose,ys,k),query(sub,xs,ys,k)),True{}),
      valid(rest,skip,loose,xs,ys,D.At{D.wide(row,6n)}))),True{})

def item(+sub: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Nat:
  Nat.add(10n,Nat.add(S.frame_size(S.cell(S.row_at(ys,k),7n)),score(sub,xs,ys,k)))

def steps(+sub: S.Schedule,+rest: S.Schedule,+skip: Bool,+xs: U.Rows(),+ys: U.Rows(),+j: Nat) -> Nat:
  +row = S.row_at(xs,j)
  Bool.pick(Nat,D.nonnegative(j),
    Nat.add(Bool.pick(Nat,active(skip,row),item(sub,xs,ys,D.wide(row,10n)),0n),weight(rest,skip,xs,ys,D.At{D.wide(row,6n)})),0n)

def linked(+sub: S.Schedule,+rest: S.Schedule,+skip: Bool,+loose: Bool,+xs: U.Rows(),+ys: U.Rows(),+j: Nat) ->
  {valid(S.Visit{sub,rest},skip,loose,xs,ys,D.At{j}) == link(sub,rest,skip,loose,xs,ys,j) : Bool}:
  {==}

def summed(+sub: S.Schedule,+rest: S.Schedule,+skip: Bool,+xs: U.Rows(),+ys: U.Rows(),+j: Nat) ->
  {weight(S.Visit{sub,rest},skip,xs,ys,D.At{j}) == steps(sub,rest,skip,xs,ys,j) : Nat}:
  {==}

def Facts(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Type:
  {K.small(i) == True{} : Bool} & {images(xs,ys,i) == True{} : Bool} &
  {Bool.or(Bool.not(T.named(S.row_at(ys,i))),Nat.is_lt(decl(S.row_at(ys,i)),S.rows(xs))) == True{} : Bool} &
  {tail(xs,ys,i,query(sub,xs,ys,last(xs,S.row_at(ys,i)))) == True{} : Bool} &
  {Bool.or(Bool.not(choice(S.row_at(ys,i))),T.width(xs,ys,i)) == True{} : Bool} &
  {fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool}

def opened(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
           +ok: {level(sub,rest,xs,ys,i) == True{} : Bool}) -> Facts(sub,rest,xs,ys,i):
  +row = S.row_at(ys,i)
  +a = K.small(i)
  +b = images(xs,ys,i)
  +c = Bool.or(Bool.not(T.named(row)),Nat.is_lt(decl(row),S.rows(xs)))
  +d = tail(xs,ys,i,query(sub,xs,ys,last(xs,row)))
  +e = Bool.or(Bool.not(choice(row)),T.width(xs,ys,i))
  +f = fields(S.Visit{sub,rest},xs,ys,row)
  +one = V.right(a,Bool.and(b,Bool.and(c,Bool.and(d,Bool.and(e,f)))),ok)
  +two = V.right(b,Bool.and(c,Bool.and(d,Bool.and(e,f))),one)
  +three = V.right(c,Bool.and(d,Bool.and(e,f)),two)
  +four = V.right(d,Bool.and(e,f),three)
  (V.left(a,Bool.and(b,Bool.and(c,Bool.and(d,Bool.and(e,f)))),ok),
    V.left(b,Bool.and(c,Bool.and(d,Bool.and(e,f))),one),V.left(c,Bool.and(d,Bool.and(e,f)),two),
    V.left(d,Bool.and(e,f),three),V.left(e,f,four),V.right(e,f,four))

def other(+a: Bool,+b: Bool,ok: {Bool.or(a,b) == True{} : Bool},out: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: V.impossible({b == True{} : Bool},Equal.sym(Bool,True{},False{},out))
    case False{}: ok

def reached(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
            +ok: {query(S.Query{S.Visit{sub,rest}},xs,ys,i) == True{} : Bool},out: {X.outside(i,ys) == False{} : Bool}) ->
  {level(sub,rest,xs,ys,i) == True{} : Bool}:
  other(X.outside(i,ys),level(sub,rest,xs,ys,i),(%unfold(sub,rest,xs,ys,i) : {_ == True{} : Bool} ok),out)

# The three facts about the tail of a type inside the table.
def Ending(+sub: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Type:
  {Bool.or(Bool.not(answered(ys,i)),ends(xs,S.row_at(ys,i))) == True{} : Bool} &
  {Bool.or(rooted(xs,S.row_at(ys,i)),T.allowed(xs,ys,i)) == True{} : Bool} &
  {Bool.pick(Bool,ends(xs,S.row_at(ys,i)),Bool.and(Nat.is_lt(stop(S.row_at(ys,i)),S.rows(xs)),
    query(sub,xs,ys,last(xs,S.row_at(ys,i)))),True{}) == True{} : Bool}

def ending(+sub: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
           +ok: {tail(xs,ys,i,query(sub,xs,ys,last(xs,S.row_at(ys,i)))) == True{} : Bool}) -> Ending(sub,xs,ys,i):
  +row = S.row_at(ys,i)
  +a = Bool.or(Bool.not(answered(ys,i)),ends(xs,row))
  +b = Bool.or(rooted(xs,row),T.allowed(xs,ys,i))
  +c = Bool.pick(Bool,ends(xs,row),Bool.and(Nat.is_lt(stop(row),S.rows(xs)),query(sub,xs,ys,last(xs,row))),True{})
  +more = V.right(a,Bool.and(b,c),ok)
  (V.left(a,Bool.and(b,c),ok),V.left(b,c,more),V.right(b,c,more))

# Two certificates for one key charge the same amount, so a frame that was
# stored for a shared child fits wherever the child is used again.
def Same(s: S.Schedule,t: S.Schedule,+skip: Bool,+xs: U.Rows(),+ys: U.Rows(),+at: D.Cursor) -> Data:
  {weight(s,skip,xs,ys,at) == weight(t,skip,xs,ys,at) : Nat}

def Agree(+s: S.Schedule,+t: S.Schedule,+xs: U.Rows(),+ys: U.Rows()) -> Type:
  @+skip: Bool -> @+loose: Bool -> @+at: D.Cursor -> @+a: {valid(s,skip,loose,xs,ys,at) == True{} : Bool} ->
  @+b: {valid(t,skip,loose,xs,ys,at) == True{} : Bool} -> Same(s,t,skip,xs,ys,at)

def pick_same(+t: Bool,+x: Nat,+y: Nat,go: @+on: {t == True{} : Bool} -> {x == y : Nat}) ->
  {Bool.pick(Nat,t,x,0n) == Bool.pick(Nat,t,y,0n) : Nat}:
  match t:
    case True{}: go({==})
    case False{}: {==}

def chosen(+t: Bool,+x: Bool,on: {t == True{} : Bool},ok: {Bool.pick(Bool,t,x,True{}) == True{} : Bool}) -> {x == True{} : Bool}:
  %on : {Bool.pick(Bool,_,x,True{}) == True{} : Bool} ok

def add_same(+a: Nat,+b: Nat,+c: Nat,+d: Nat,x: {a == c : Nat},y: {b == d : Nat}) -> {Nat.add(a,b) == Nat.add(c,d) : Nat}:
  %x : {Nat.add(a,b) == Nat.add(_,d) : Nat}
  %y : {Nat.add(a,b) == Nat.add(a,_) : Nat}
  {==}

def max_same(+out: Bool,+old: Nat,+x: Nat,+y: Nat,go: @+in: {out == False{} : Bool} -> {x == y : Nat}) ->
  {Bool.pick(Nat,out,0n,S.region_max(old,x)) == Bool.pick(Nat,out,0n,S.region_max(old,y)) : Nat}:
  match out:
    case True{}: {==}
    case False{}: %go({==}) : {S.region_max(old,x) == S.region_max(old,_) : Nat} {==}

def last_valid(+sub: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,e: Ending(sub,xs,ys,i),
               on: {ends(xs,S.row_at(ys,i)) == True{} : Bool}) -> {query(sub,xs,ys,last(xs,S.row_at(ys,i))) == True{} : Bool}:
  (_,_,c) = e
  +row = S.row_at(ys,i)
  +a = Nat.is_lt(stop(row),S.rows(xs))
  +b = query(sub,xs,ys,last(xs,row))
  V.right(a,b,chosen(ends(xs,row),Bool.and(a,b),on,c))

def cost_same(+sub: S.Schedule,+rest: S.Schedule,+sub2: S.Schedule,+rest2: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
              f: Facts(sub,rest,xs,ys,i),g: Facts(sub2,rest2,xs,ys,i),child: Agree(sub,sub2,xs,ys),
              more: Agree(S.Visit{sub,rest},S.Visit{sub2,rest2},xs,ys)) ->
  {cost(sub,rest,xs,ys,S.row_at(ys,i)) == cost(sub2,rest2,xs,ys,S.row_at(ys,i)) : Nat}:
  (_,_,_,+t,_,h) = f
  (_,_,_,+t2,_,h2) = g
  +row = S.row_at(ys,i)
  +e = ends(xs,row)
  +k = last(xs,row)
  +x = Bool.pick(Nat,e,score(sub,xs,ys,k),0n)
  +y = Bool.pick(Nat,e,score(sub2,xs,ys,k),0n)
  add_same(own(row),Nat.add(x,sum(S.Visit{sub,rest},xs,ys,row)),own(row),Nat.add(y,sum(S.Visit{sub2,rest2},xs,ys,row)),{==},
    add_same(x,sum(S.Visit{sub,rest},xs,ys,row),y,sum(S.Visit{sub2,rest2},xs,ys,row),
      pick_same(e,score(sub,xs,ys,k),score(sub2,xs,ys,k),
        +on => child(False{},False{},D.At{k},last_valid(sub,xs,ys,i,ending(sub,xs,ys,i,t),on),last_valid(sub2,xs,ys,i,ending(sub2,xs,ys,i,t2),on))),
      more(skip(row),loose(xs,row),R.first(xs,row),h,h2)))

def query_same(+sub: S.Schedule,+rest: S.Schedule,+sub2: S.Schedule,+rest2: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
               +a: {query(S.Query{S.Visit{sub,rest}},xs,ys,i) == True{} : Bool},+b: {query(S.Query{S.Visit{sub2,rest2}},xs,ys,i) == True{} : Bool},
               child: Agree(sub,sub2,xs,ys),more: Agree(S.Visit{sub,rest},S.Visit{sub2,rest2},xs,ys)) ->
  {score(S.Query{S.Visit{sub,rest}},xs,ys,i) == score(S.Query{S.Visit{sub2,rest2}},xs,ys,i) : Nat}:
  +row = S.row_at(ys,i)
  +x = cost(sub,rest,xs,ys,row)
  +y = cost(sub2,rest2,xs,ys,row)
  %Equal.sym(Nat,score(S.Query{S.Visit{sub,rest}},xs,ys,i),Bool.pick(Nat,X.outside(i,ys),0n,S.region_max(cached(ys,i),x)),amount(sub,rest,xs,ys,i)) :
    {_ == score(S.Query{S.Visit{sub2,rest2}},xs,ys,i) : Nat}
  %Equal.sym(Nat,score(S.Query{S.Visit{sub2,rest2}},xs,ys,i),Bool.pick(Nat,X.outside(i,ys),0n,S.region_max(cached(ys,i),y)),amount(sub2,rest2,xs,ys,i)) :
    {Bool.pick(Nat,X.outside(i,ys),0n,S.region_max(cached(ys,i),x)) == _ : Nat}
  max_same(X.outside(i,ys),cached(ys,i),x,y,
    +out => cost_same(sub,rest,sub2,rest2,xs,ys,i,opened(sub,rest,xs,ys,i,reached(sub,rest,xs,ys,i,a,out)),
      opened(sub2,rest2,xs,ys,i,reached(sub2,rest2,xs,ys,i,b,out)),child,more))

# What a scan proves about the field that it reached.
def here(+sub: S.Schedule,+rest: S.Schedule,+skip: Bool,+loose: Bool,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,
         ok: {valid(S.Visit{sub,rest},skip,loose,xs,ys,D.At{j}) == True{} : Bool},on: {D.nonnegative(j) == True{} : Bool}) ->
  {Bool.and(Nat.is_lt(j,S.rows(xs)),Bool.and(
    Bool.pick(Bool,active(skip,S.row_at(xs,j)),Bool.and(inside(loose,ys,D.wide(S.row_at(xs,j),10n)),query(sub,xs,ys,D.wide(S.row_at(xs,j),10n))),True{}),
    valid(rest,skip,loose,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}))) == True{} : Bool}:
  +row = S.row_at(xs,j)
  +k = D.wide(row,10n)
  chosen(D.nonnegative(j),Bool.and(Nat.is_lt(j,S.rows(xs)),Bool.and(
    Bool.pick(Bool,active(skip,row),Bool.and(inside(loose,ys,k),query(sub,xs,ys,k)),True{}),
    valid(rest,skip,loose,xs,ys,D.At{D.wide(row,6n)}))),on,ok)

def Field(+sub: S.Schedule,+rest: S.Schedule,+skip: Bool,+loose: Bool,+xs: U.Rows(),+ys: U.Rows(),+j: Nat) -> Type:
  {Nat.is_lt(j,S.rows(xs)) == True{} : Bool} &
  {Bool.pick(Bool,active(skip,S.row_at(xs,j)),Bool.and(inside(loose,ys,D.wide(S.row_at(xs,j),10n)),
    query(sub,xs,ys,D.wide(S.row_at(xs,j),10n))),True{}) == True{} : Bool} &
  {valid(rest,skip,loose,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}) == True{} : Bool}

def field(+sub: S.Schedule,+rest: S.Schedule,+skip: Bool,+loose: Bool,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,
          ok: {valid(S.Visit{sub,rest},skip,loose,xs,ys,D.At{j}) == True{} : Bool},on: {D.nonnegative(j) == True{} : Bool}) ->
  Field(sub,rest,skip,loose,xs,ys,j):
  +row = S.row_at(xs,j)
  +k = D.wide(row,10n)
  +a = Nat.is_lt(j,S.rows(xs))
  +b = Bool.pick(Bool,active(skip,row),Bool.and(inside(loose,ys,k),query(sub,xs,ys,k)),True{})
  +c = valid(rest,skip,loose,xs,ys,D.At{D.wide(row,6n)})
  +all = here(sub,rest,skip,loose,xs,ys,j,ok,on)
  +more = V.right(a,Bool.and(b,c),all)
  (V.left(a,Bool.and(b,c),all),V.left(b,c,more),V.right(b,c,more))

def field_same(+sub: S.Schedule,+rest: S.Schedule,+sub2: S.Schedule,+rest2: S.Schedule,+skip: Bool,+loose: Bool,+xs: U.Rows(),+ys: U.Rows(),
               +j: Nat,f: Field(sub,rest,skip,loose,xs,ys,j),g: Field(sub2,rest2,skip,loose,xs,ys,j),
               child: Agree(sub,sub2,xs,ys),more: Agree(rest,rest2,xs,ys)) ->
  {Nat.add(Bool.pick(Nat,active(skip,S.row_at(xs,j)),item(sub,xs,ys,D.wide(S.row_at(xs,j),10n)),0n),weight(rest,skip,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)})) ==
   Nat.add(Bool.pick(Nat,active(skip,S.row_at(xs,j)),item(sub2,xs,ys,D.wide(S.row_at(xs,j),10n)),0n),weight(rest2,skip,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)})) : Nat}:
  (_,+b,c) = f
  (_,+b2,c2) = g
  +row = S.row_at(xs,j)
  +k = D.wide(row,10n)
  +t = active(skip,row)
  +in = inside(loose,ys,k)
  +next : D.Cursor = D.At{D.wide(row,6n)}
  add_same(Bool.pick(Nat,t,item(sub,xs,ys,k),0n),weight(rest,skip,xs,ys,next),Bool.pick(Nat,t,item(sub2,xs,ys,k),0n),weight(rest2,skip,xs,ys,next),
    pick_same(t,item(sub,xs,ys,k),item(sub2,xs,ys,k),+on =>
      %child(False{},False{},D.At{k},V.right(in,query(sub,xs,ys,k),chosen(t,Bool.and(in,query(sub,xs,ys,k)),on,b)),
          V.right(in,query(sub2,xs,ys,k),chosen(t,Bool.and(in,query(sub2,xs,ys,k)),on,b2))) :
        {item(sub,xs,ys,k) == Nat.add(10n,Nat.add(S.frame_size(S.cell(S.row_at(ys,k),7n)),_)) : Nat}
      {==}),
    more(skip,loose,next,c,c2))

def cursor_query(+sub: S.Schedule,+rest: S.Schedule,+sub2: S.Schedule,+rest2: S.Schedule,+skip: Bool,+loose: Bool,+xs: U.Rows(),+ys: U.Rows(),
                 +at: D.Cursor,+a: {valid(S.Query{S.Visit{sub,rest}},skip,loose,xs,ys,at) == True{} : Bool},
                 +b: {valid(S.Query{S.Visit{sub2,rest2}},skip,loose,xs,ys,at) == True{} : Bool},
                 child: Agree(sub,sub2,xs,ys),more: Agree(S.Visit{sub,rest},S.Visit{sub2,rest2},xs,ys)) ->
  Same(S.Query{S.Visit{sub,rest}},S.Query{S.Visit{sub2,rest2}},skip,xs,ys,at):
  match at:
    case D.At{+i}: query_same(sub,rest,sub2,rest2,xs,ys,i,a,b,child,more)
    case D.Outside{}: {==}
    case D.NoFields{}: {==}

def cursor_visit(+sub: S.Schedule,+rest: S.Schedule,+sub2: S.Schedule,+rest2: S.Schedule,+skip: Bool,+loose: Bool,+xs: U.Rows(),+ys: U.Rows(),
                 +at: D.Cursor,+a: {valid(S.Visit{sub,rest},skip,loose,xs,ys,at) == True{} : Bool},
                 +b: {valid(S.Visit{sub2,rest2},skip,loose,xs,ys,at) == True{} : Bool},
                 child: Agree(sub,sub2,xs,ys),more: Agree(rest,rest2,xs,ys)) ->
  Same(S.Visit{sub,rest},S.Visit{sub2,rest2},skip,xs,ys,at):
  match at:
    case D.At{+j}:
      +row = S.row_at(xs,j)
      pick_same(D.nonnegative(j),
        Nat.add(Bool.pick(Nat,active(skip,row),item(sub,xs,ys,D.wide(row,10n)),0n),weight(rest,skip,xs,ys,D.At{D.wide(row,6n)})),
        Nat.add(Bool.pick(Nat,active(skip,row),item(sub2,xs,ys,D.wide(row,10n)),0n),weight(rest2,skip,xs,ys,D.At{D.wide(row,6n)})),
        +on => field_same(sub,rest,sub2,rest2,skip,loose,xs,ys,j,field(sub,rest,skip,loose,xs,ys,j,a,on),field(sub2,rest2,skip,loose,xs,ys,j,b,on),child,more))
    case D.Outside{}: {==}
    case D.NoFields{}: {==}

def agree(+s: S.Schedule,+t: S.Schedule,+q: Bool,+xs: U.Rows(),+ys: U.Rows(),
          +a: {J.valid(s,q) == True{} : Bool},+b: {J.valid(t,q) == True{} : Bool}) -> Agree(s,t,xs,ys):
  match s t q:
    case S.Query{S.Visit{+sub,+rest}} S.Query{S.Visit{+sub2,+rest2}} True{}:
      +skip => +loose => +at => +x => +y => cursor_query(sub,rest,sub2,rest2,skip,loose,xs,ys,at,x,y,
        agree(sub,sub2,True{},xs,ys,V.left(J.valid(sub,True{}),J.valid(rest,False{}),a),V.left(J.valid(sub2,True{}),J.valid(rest2,False{}),b)),
        agree(S.Visit{sub,rest},S.Visit{sub2,rest2},False{},xs,ys,a,b))
    case S.Visit{+sub,+rest} S.Visit{+sub2,+rest2} False{}:
      +skip => +loose => +at => +x => +y => cursor_visit(sub,rest,sub2,rest2,skip,loose,xs,ys,at,x,y,
        agree(sub,sub2,True{},xs,ys,V.left(J.valid(sub,True{}),J.valid(rest,False{}),a),V.left(J.valid(sub2,True{}),J.valid(rest2,False{}),b)),
        agree(rest,rest2,False{},xs,ys,V.right(J.valid(sub,True{}),J.valid(rest,False{}),a),V.right(J.valid(sub2,True{}),J.valid(rest2,False{}),b)))
    case S.Query{S.Visit{+sub,+rest}} _ False{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Visit{sub,rest}},t,skip,xs,ys,at),a)
    case S.Visit{+sub,+rest} _ True{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Visit{sub,rest},t,skip,xs,ys,at),a)
    case S.Query{S.Visit{+sub,+rest}} S.NoChild{} True{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Visit{sub,rest}},S.NoChild{},skip,xs,ys,at),y)
    case S.Visit{+sub,+rest} S.NoChild{} False{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Visit{sub,rest},S.NoChild{},skip,xs,ys,at),y)
    case S.Query{S.Visit{+sub,+rest}} S.Exhausted{} True{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Visit{sub,rest}},S.Exhausted{},skip,xs,ys,at),y)
    case S.Visit{+sub,+rest} S.Exhausted{} False{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Visit{sub,rest},S.Exhausted{},skip,xs,ys,at),y)
    case S.Query{S.Visit{+sub,+rest}} S.Query{S.NoChild{}} True{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Visit{sub,rest}},S.Query{S.NoChild{}},skip,xs,ys,at),y)
    case S.Visit{+sub,+rest} S.Query{S.NoChild{}} False{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Visit{sub,rest},S.Query{S.NoChild{}},skip,xs,ys,at),y)
    case S.Query{S.Visit{+sub,+rest}} S.Query{S.Exhausted{}} True{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Visit{sub,rest}},S.Query{S.Exhausted{}},skip,xs,ys,at),y)
    case S.Visit{+sub,+rest} S.Query{S.Exhausted{}} False{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Visit{sub,rest},S.Query{S.Exhausted{}},skip,xs,ys,at),y)
    case S.Query{S.Visit{+sub,+rest}} S.Query{S.Query{+z}} True{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Visit{sub,rest}},S.Query{S.Query{z}},skip,xs,ys,at),y)
    case S.Visit{+sub,+rest} S.Query{S.Query{+z}} False{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Visit{sub,rest},S.Query{S.Query{z}},skip,xs,ys,at),y)
    case S.Query{S.Visit{+sub,+rest}} S.Visit{+u,+v} True{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Visit{sub,rest}},S.Visit{u,v},skip,xs,ys,at),b)
    case S.Visit{+sub,+rest} S.Query{S.Visit{+u,+v}} False{}: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Visit{sub,rest},S.Query{S.Visit{u,v}},skip,xs,ys,at),b)
    case S.NoChild{} _ _: +skip => +loose => +at => +x => +y => V.impossible(Same(S.NoChild{},t,skip,xs,ys,at),x)
    case S.Exhausted{} _ _: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Exhausted{},t,skip,xs,ys,at),x)
    case S.Query{S.NoChild{}} _ _: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.NoChild{}},t,skip,xs,ys,at),x)
    case S.Query{S.Exhausted{}} _ _: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Exhausted{}},t,skip,xs,ys,at),x)
    case S.Query{S.Query{+z}} _ _: +skip => +loose => +at => +x => +y => V.impossible(Same(S.Query{S.Query{z}},t,skip,xs,ys,at),x)
