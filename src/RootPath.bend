import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./Links.bend as P
import ./Narrowing.bend as W
import ./NodeLinks.bend as L
import ./RootKeys.bend as K
import ./RootStore.bend as R
import ./RootTables.bend as T
import ./RootCopy.bend as C

# What a walk over one list keeps true while it adds rows for another
# key. The receiver only grows at the end, so the rows still to be
# visited stay as they were.
def front(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},E.conflict(ok))

def back(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({b == True{} : Bool},E.conflict(ok))

def join(+a: Bool, +b: Bool, one: {a == True{} : Bool}, two: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},one) : {Bool.and(_,b) == True{} : Bool}
    two

def right(+a: Bool, +b: Bool, two: {b == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: two

# The rest of the list ends within the given number of visits, stays
# within the rows and holds values of type i32.
def good(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +at: Nat) -> Bool:
  match fuel:
    case 0n: False{}
    case 1n+n: Bool.or(Cmp.is_lt(Z.compare(at,0n)),Bool.and(Nat.is_lt(at,S.rows(rows)),
      Bool.and(K.fit(C.column(rows,at,1n)),Bool.and(K.fit(C.column(rows,at,2n)),good(n,rows,C.column(rows,at,3n))))))

def older(xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, at: Nat, inside: {Nat.is_lt(at,S.rows(xs)) == True{} : Bool}) ->
  {S.row_at(S.extend_cells(xs,cells),at) == S.row_at(xs,at) : List<&2,Nat>}:
  match xs at:
    case Nil{} 0n: Empty.absurd({S.materialize(cells) == Nil{} : List<&2,Nat>},E.conflict(inside))
    case Nil{} 1n+n: Empty.absurd({S.row_at(Nil{},n) == Nil{} : List<&2,Nat>},E.conflict(inside))
    case h <> t 0n: {==}
    case h <> t 1n+n: older(t,cells,n,inside)

def rest(n: Nat, +rows: List<&2,List<&2,Nat>>, +at: Nat) -> Bool:
  Bool.and(K.fit(C.column(rows,at,1n)),Bool.and(K.fit(C.column(rows,at,2n)),good(n,rows,C.column(rows,at,3n))))

# One visit, with the facts that its row provides.
def Visit(+n: Nat, +rows: List<&2,List<&2,Nat>>, +at: Nat) -> Type:
  {Nat.is_lt(at,S.rows(rows)) == True{} : Bool} & {K.fit(C.column(rows,at,1n)) == True{} : Bool} &
  {K.fit(C.column(rows,at,2n)) == True{} : Bool} & {good(n,rows,C.column(rows,at,3n)) == True{} : Bool}

def parted(+inside: Bool, +a: Bool, +b: Bool, +c: Bool, ok: {Bool.and(inside,Bool.and(a,Bool.and(b,c))) == True{} : Bool}) ->
  {inside == True{} : Bool} & {a == True{} : Bool} & {b == True{} : Bool} & {c == True{} : Bool}:
  match inside a b:
    case True{} True{} True{}: ({==},{==},{==},ok)
    case False{} _ _: Empty.absurd({False{} == True{} : Bool} & {a == True{} : Bool} & {b == True{} : Bool} & {c == True{} : Bool},E.conflict(ok))
    case True{} False{} _: Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool} & {b == True{} : Bool} & {c == True{} : Bool},E.conflict(ok))
    case True{} True{} False{}: Empty.absurd({True{} == True{} : Bool} & {True{} == True{} : Bool} & {False{} == True{} : Bool} & {c == True{} : Bool},E.conflict(ok))

def visited(+past: Bool, +n: Nat, +rows: List<&2,List<&2,Nat>>, +at: Nat, active: {past == False{} : Bool},
            ok: {Bool.or(past,Bool.and(Nat.is_lt(at,S.rows(rows)),rest(n,rows,at))) == True{} : Bool}) -> Visit(n,rows,at):
  match past:
    case True{}: Empty.absurd(Visit(n,rows,at),E.conflict(Equal.sym(Bool,True{},False{},active)))
    case False{}: parted(Nat.is_lt(at,S.rows(rows)),K.fit(C.column(rows,at,1n)),K.fit(C.column(rows,at,2n)),good(n,rows,C.column(rows,at,3n)),ok)

def columns(+n: Nat, +rows: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, +at: Nat, +inside: {Nat.is_lt(at,S.rows(rows)) == True{} : Bool},
            one: {K.fit(C.column(rows,at,1n)) == True{} : Bool}, two: {K.fit(C.column(rows,at,2n)) == True{} : Bool},
            three: {good(n,S.extend_cells(rows,cells),C.column(rows,at,3n)) == True{} : Bool}) ->
  {Bool.and(Nat.is_lt(at,S.rows(S.extend_cells(rows,cells))),rest(n,S.extend_cells(rows,cells),at)) == True{} : Bool}:
  +zs = S.extend_cells(rows,cells)
  %Equal.sym(Nat,S.rows(zs),1n+S.rows(rows),L.length(rows,cells)) : {Bool.and(Nat.is_lt(at,_),rest(n,zs,at)) == True{} : Bool}
  %Equal.sym(List<&2,Nat>,S.row_at(zs,at),S.row_at(rows,at),older(rows,cells,at,inside)) :
    {Bool.and(Nat.is_lt(at,1n+S.rows(rows)),Bool.and(K.fit(B.extend(31n,32n,S.cell(_,1n))),Bool.and(K.fit(B.extend(31n,32n,S.cell(_,2n))),
      good(n,zs,B.extend(31n,32n,S.cell(_,3n)))))) == True{} : Bool}
    join(Nat.is_lt(at,1n+S.rows(rows)),Bool.and(K.fit(C.column(rows,at,1n)),Bool.and(K.fit(C.column(rows,at,2n)),good(n,zs,C.column(rows,at,3n)))),
      T.wider(S.rows(rows),at,inside),join(K.fit(C.column(rows,at,1n)),Bool.and(K.fit(C.column(rows,at,2n)),good(n,zs,C.column(rows,at,3n))),one,
        join(K.fit(C.column(rows,at,2n)),good(n,zs,C.column(rows,at,3n)),two,three)))

def following(+n: Nat, +rows: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, +at: Nat, visit: Visit(n,rows,at),
              more: {good(n,rows,C.column(rows,at,3n)) == True{} : Bool} -> {good(n,S.extend_cells(rows,cells),C.column(rows,at,3n)) == True{} : Bool}) ->
  {Bool.and(Nat.is_lt(at,S.rows(S.extend_cells(rows,cells))),rest(n,S.extend_cells(rows,cells),at)) == True{} : Bool}:
  (inside,one,two,three) = visit
  columns(n,rows,cells,at,inside,one,two,more(three))

def continued(+past: Bool, +n: Nat, +rows: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, +at: Nat,
              ok: {Bool.or(past,Bool.and(Nat.is_lt(at,S.rows(rows)),rest(n,rows,at))) == True{} : Bool},
              more: {good(n,rows,C.column(rows,at,3n)) == True{} : Bool} -> {good(n,S.extend_cells(rows,cells),C.column(rows,at,3n)) == True{} : Bool}) ->
  {Bool.or(past,Bool.and(Nat.is_lt(at,S.rows(S.extend_cells(rows,cells))),rest(n,S.extend_cells(rows,cells),at))) == True{} : Bool}:
  match past:
    case True{}: {==}
    case False{}:
      following(n,rows,cells,at,visited(False{},n,rows,at,{==},ok),more)

def kept(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, +at: Nat, ok: {good(fuel,rows,at) == True{} : Bool}) ->
  {good(fuel,S.extend_cells(rows,cells),at) == True{} : Bool}:
  match fuel:
    case 0n: Empty.absurd({False{} == True{} : Bool},E.conflict(ok))
    case 1n+ +n: continued(Cmp.is_lt(Z.compare(at,0n)),n,rows,cells,at,ok,more => kept(n,rows,cells,C.column(rows,at,3n),more))

# A table whose lists end has a good list at every head.
def short_at(xs: List<&2,List<&2,Nat>>, +key: Nat, at: Nat, ok: {S.short_column(xs,key) == True{} : Bool}, inside: {Nat.is_lt(at,S.rows(xs)) == True{} : Bool}) ->
  {K.fit(B.extend(31n,32n,S.cell(S.row_at(xs,at),key))) == True{} : Bool}:
  match xs at:
    case Nil{} 0n: Empty.absurd({K.fit(B.extend(31n,32n,S.cell(S.row_at(Nil{},0n),key))) == True{} : Bool},E.conflict(inside))
    case Nil{} 1n+ +n: Empty.absurd({K.fit(B.extend(31n,32n,S.cell(S.row_at(Nil{},1n+n),key))) == True{} : Bool},E.conflict(inside))
    case +h <> +t 0n:
      front(K.fit(B.extend(31n,32n,S.cell(h,key))),S.short_column(t,key),ok)
    case +h <> +t 1n+n:
      short_at(t,key,n,back(K.fit(B.extend(31n,32n,S.cell(h,key))),S.short_column(t,key),ok),inside)

def ended(+past: Bool, +more: Bool, ok: {past == True{} : Bool}) -> {Bool.or(past,more) == True{} : Bool}:
  %Equal.sym(Bool,past,True{},ok) : {Bool.or(_,more) == True{} : Bool}
    {==}

def follow(ids: List<&2,Nat>, fuel: Nat, +rows: List<&2,List<&2,Nat>>, +at: Nat, path: P.Path(ids,rows,3n,True{},at), room: Z.Below(S.count(ids),fuel),
           +one: {S.short_column(rows,1n) == True{} : Bool}, +two: {S.short_column(rows,2n) == True{} : Bool}) -> {good(fuel,rows,at) == True{} : Bool}:
  match ids fuel:
    case Nil{} 0n: match room:
    case _ <> _ 0n: match room:
    case Nil{} 1n+n: ended(Cmp.is_lt(Z.compare(at,0n)),Bool.and(Nat.is_lt(at,S.rows(rows)),rest(n,rows,at)),path)
    case x <> tail 1n+ +n:
      (same,active,+inside,more) = path
      +a = K.fit(C.column(rows,at,1n))
      +b = K.fit(C.column(rows,at,2n))
      +c = good(n,rows,C.column(rows,at,3n))
      right(Cmp.is_lt(Z.compare(at,0n)),Bool.and(Nat.is_lt(at,S.rows(rows)),rest(n,rows,at)),
        join(Nat.is_lt(at,S.rows(rows)),Bool.and(a,Bool.and(b,c)),inside,join(a,Bool.and(b,c),short_at(rows,1n,at,one,inside),
          join(b,c,short_at(rows,2n,at,two,inside),follow(tail,n,rows,C.column(rows,at,3n),more,room,one,two)))))

def routed(+rows: List<&2,List<&2,Nat>>, +at: Nat, route: P.Route(S.rows(rows),rows,3n,True{},at),
           +one: {S.short_column(rows,1n) == True{} : Bool}, +two: {S.short_column(rows,2n) == True{} : Bool}) -> {good(1n+S.rows(rows),rows,at) == True{} : Bool}:
  (+ids,path,room) = route
  follow(ids,1n+S.rows(rows),rows,at,path,room,one,two)

def started(+rows: List<&2,List<&2,Nat>>, +at: Nat, sorted: R.Prefix(rows), inside: {S.prior(at,S.rows(rows)) == True{} : Bool},
            +one: {S.short_column(rows,1n) == True{} : Bool}, +two: {S.short_column(rows,2n) == True{} : Bool}) -> {good(1n+S.rows(rows),rows,at) == True{} : Bool}:
  routed(rows,at,P.start(rows,3n,True{},at,(R.true(S.descending(rows,0n,3n,True{}),sorted),R.true(S.prior(at,S.rows(rows)),inside))),one,two)

# The stored -1 is negative after widening. The two masks stay symbolic.
def least(m: Nat, +c: Nat) -> {Cmp.is_ge(Nat.cmp(Nat.add(Z.twice(m),c),m)) == True{} : Bool}:
  match m:
    case 0n: K.nonnegative(c)
    case 1n+ +k:
      %A.right_succ(Z.twice(k),c) : {Cmp.is_ge(Nat.cmp(_,k)) == True{} : Bool}
        least(k,1n+c)

def signed(+k: Nat) -> {Z.high(k,Z.mask(1n+k)) == True{} : Bool}:
  +m = Z.mask(k)
  %Equal.sym(Bool,Z.high(k,Z.mask(1n+k)),Nat.is_ge(Z.mask(1n+k),Z.weight(k)),Z.sign_threshold(k,Z.mask(1n+k))) : {_ == True{} : Bool}
  %A.right_zero(Z.twice(m)) : {Cmp.is_ge(Nat.cmp(_,m)) == True{} : Bool}
    least(m,0n)

def less(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: k

def previous(+a: Nat, +b: Nat, same: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  %same : {a == less(_) : Nat}
    {==}

def masks(+n: Nat, +k: Nat) -> {Nat.add(B.shift(n,Z.mask(k)),Z.mask(n)) == Z.mask(Nat.add(n,k)) : Nat}:
  %A.swap(Z.mask(n),B.shift(n,Z.mask(k))) : {_ == Z.mask(Nat.add(n,k)) : Nat}
    previous(Nat.add(Z.mask(n),B.shift(n,Z.mask(k))),Z.mask(Nat.add(n,k)),
      %B.unit_weight(n) : {Nat.add(_,B.shift(n,Z.mask(k))) == Z.weight(Nat.add(n,k)) : Nat} B.negative_power(n,k))

def widened(+top: Nat, +extra: Nat) -> {B.extend(top,extra,Z.mask(1n+top)) == Z.mask(Nat.add(1n+top,extra)) : Nat}:
  %Equal.sym(Bool,Z.high(top,Z.mask(1n+top)),True{},signed(top)) : {B.fill(_,1n+top,extra,Z.mask(1n+top)) == Z.mask(Nat.add(1n+top,extra)) : Nat}
    masks(1n+top,extra)

def before(+high: Bool, +x: Nat, on: {high == True{} : Bool}) -> {Cmp.is_lt(Z.order(high,False{},x,0n)) == True{} : Bool}:
  %Equal.sym(Bool,high,True{},on) : {Cmp.is_lt(Z.order(_,False{},x,0n)) == True{} : Bool}
    {==}

def negative(+x: Nat, +n: Nat, on: {Z.high(63n,x) == True{} : Bool}) -> {S.prior(x,n) == True{} : Bool}:
  ended(Cmp.is_lt(Z.compare(x,0n)),Nat.is_lt(x,n),before(Z.high(63n,x),x,on))

def unlinked(+top: Nat, +extra: Nat, +w: Nat, +n: Nat, total: {Nat.add(1n+top,extra) == 1n+w : Nat}, last: {w == 63n : Nat}) ->
  {S.prior(B.extend(top,extra,Z.mask(1n+top)),n) == True{} : Bool}:
  %Equal.sym(Nat,B.extend(top,extra,Z.mask(1n+top)),Z.mask(Nat.add(1n+top,extra)),widened(top,extra)) : {S.prior(_,n) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(1n+top,extra),1n+w,total) : {S.prior(Z.mask(_),n) == True{} : Bool}
    negative(Z.mask(1n+w),n,%last : {Z.high(_,Z.mask(1n+w)) == True{} : Bool} signed(w))

def filler(+a: Nat, +b: Nat, +c: Nat, +next: S.Cell, +w: Nat, same: {next == S.Ones{w} : S.Cell}) -> {S.cell(S.materialize(R.row(a,b,c,next)),3n) == Z.mask(w) : Nat}:
  %Equal.sym(S.Cell,next,S.Ones{w},same) : {S.cell(S.materialize(R.row(a,b,c,_)),3n) == Z.mask(w) : Nat}
    {==}

def value(+a: Nat, +b: Nat, +c: Nat, +next: S.Cell, +x: Nat, +n: Nat, same: {next == S.Scalar{B.low(32n,x)} : S.Cell}, fit: {K.fit(x) == True{} : Bool}, inside: {S.prior(x,n) == True{} : Bool}) ->
  {S.prior(S.link(True{},S.cell(S.materialize(R.row(a,b,c,next)),3n)),n) == True{} : Bool}:
  %Equal.sym(S.Cell,next,S.Scalar{B.low(32n,x)},same) : {S.prior(S.link(True{},S.cell(S.materialize(R.row(a,b,c,_)),3n)),n) == True{} : Bool}
  %Equal.sym(Nat,B.extend(31n,32n,B.low(32n,x)),x,K.same(B.extend(31n,32n,B.low(32n,x)),x,fit)) : {S.prior(_,n) == True{} : Bool}
    inside

def absent(+y: Nat, +w: Nat, +top: Nat, +extra: Nat, +n: Nat, +full: Nat, same: {y == Z.mask(w) : Nat}, size: {w == 1n+top : Nat},
           one: {top == 31n : Nat}, two: {extra == 32n : Nat}, total: {Nat.add(1n+top,extra) == 1n+full : Nat}, last: {full == 63n : Nat}) ->
  {S.prior(S.link(True{},y),n) == True{} : Bool}:
  %one : {S.prior(B.extend(_,32n,y),n) == True{} : Bool}
  %two : {S.prior(B.extend(top,_,y),n) == True{} : Bool}
  %Equal.sym(Nat,y,Z.mask(w),same) : {S.prior(B.extend(top,extra,_),n) == True{} : Bool}
  %Equal.sym(Nat,w,1n+top,size) : {S.prior(B.extend(top,extra,Z.mask(_)),n) == True{} : Bool}
    unlinked(top,extra,full,n,total,last)

# The new row links to an older row or to none.
def linked(+old: S.Atom, +next: S.Cell, +a: Nat, +b: Nat, +c: Nat, +n: Nat, same: {next == R.link(old) : S.Cell}, valid: R.Valid(old,n)) ->
  {S.prior(S.link(True{},S.cell(S.materialize(R.row(a,b,c,next)),3n)),n) == True{} : Bool}:
  match old:
    case S.Limit{True{},0n}: absent(S.cell(S.materialize(R.row(a,b,c,next)),3n),32n,31n,32n,n,63n,filler(a,b,c,next,32n,same),{==},{==},{==},{==},{==})
    case S.Word{x}:
      (fit,inside) = valid
      value(a,b,c,next,x,n,same,fit,inside)
    case S.Limit{False{},_}: match valid:
    case S.Limit{True{},1n+_}: match valid:
    case S.Bit{_}: match valid:
    case S.Power{_}: match valid:
    case S.Flags{_}: match valid:
    case S.Int{_,_}: match valid:
    case S.Float{_,_}: match valid:
    case S.View{_,_,_}: match valid:
    case S.Pair{_,_}: match valid:
    case S.Buffer{_,_}: match valid:
    case S.Table{_}: match valid:
    case S.Row{_}: match valid:
    case S.PendingRow{_}: match valid:
    case S.EmptyRecord{}: match valid:
    case S.Field{_,_,_}: match valid:

def lengthened(xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, +base: Nat,
               last: {S.prior(S.link(True{},S.cell(S.materialize(cells),3n)),Nat.add(S.rows(xs),base)) == True{} : Bool},
               +ok: {S.descending(xs,base,3n,True{}) == True{} : Bool}) -> {S.descending(S.extend_cells(xs,cells),base,3n,True{}) == True{} : Bool}:
  match xs:
    case Nil{}: join(S.prior(S.link(True{},S.cell(S.materialize(cells),3n)),base),True{},last,{==})
    case +h <> +t:
      +head = S.prior(S.link(True{},S.cell(h,3n)),base)
      +more = S.descending(t,1n+base,3n,True{})
      join(head,S.descending(S.extend_cells(t,cells),1n+base,3n,True{}),front(head,more,ok),
        lengthened(t,cells,1n+base,%Equal.sym(Nat,Nat.add(S.rows(t),1n+base),1n+Nat.add(S.rows(t),base),A.right_succ(S.rows(t),base)) :
          {S.prior(S.link(True{},S.cell(S.materialize(cells),3n)),_) == True{} : Bool} last,back(head,more,ok)))

def extended(+rows: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, last: {S.prior(S.link(True{},S.cell(S.materialize(cells),3n)),S.rows(rows)) == True{} : Bool},
             ok: R.Prefix(rows)) -> R.Prefix(S.extend_cells(rows,cells)):
  lengthened(rows,cells,0n,%Equal.sym(Nat,Nat.add(S.rows(rows),0n),S.rows(rows),A.right_zero(S.rows(rows))) :
    {S.prior(S.link(True{},S.cell(S.materialize(cells),3n)),_) == True{} : Bool} last,ok)

def Sorted(+rows: List<&2,List<&2,Nat>>) -> Data:
  {S.descending(rows,0n,3n,True{}) == True{} : Bool}

# Every visit adds at most one row, so the row count keeps fitting.
def Room(+w: Nat, +k: Nat, +n: Nat) -> Data:
  {Z.high(w,Nat.add(k,n)) == False{} : Bool}

def fewer(m: Nat, w: Nat, ok: {Nat.is_lt(1n+m,w) == True{} : Bool}) -> {Nat.is_lt(m,w) == True{} : Bool}:
  match m w:
    case 0n 0n: Empty.absurd({False{} == True{} : Bool},E.conflict(ok))
    case 1n+_ 0n: Empty.absurd({False{} == True{} : Bool},E.conflict(ok))
    case 0n 1n+_: {==}
    case 1n+a 1n+b: fewer(a,b,ok)

def inside(+w: Nat, +x: Nat, ok: {Z.high(w,x) == False{} : Bool}) -> {Nat.is_lt(x,Z.weight(w)) == True{} : Bool}:
  %Z.within(w,x) : {_ == True{} : Bool}
  %Equal.sym(Bool,Z.high(w,x),False{},ok) : {Bool.not(_) == True{} : Bool}
    {==}

def outside(+w: Nat, +x: Nat, ok: {Nat.is_lt(x,Z.weight(w)) == True{} : Bool}) -> {Z.high(w,x) == False{} : Bool}:
  K.opened(Z.high(w,x),Equal.trans(Bool,Bool.not(Z.high(w,x)),Nat.is_lt(x,Z.weight(w)),True{},Z.within(w,x),ok))

def less_room(+w: Nat, +m: Nat, ok: {Z.high(w,1n+m) == False{} : Bool}) -> {Z.high(w,m) == False{} : Bool}:
  outside(w,m,fewer(m,Z.weight(w),inside(w,1n+m,ok)))

def grown(+w: Nat, +k: Nat, +n: Nat, ok: Room(w,1n+k,n)) -> Room(w,k,1n+n):
  %Equal.sym(Nat,Nat.add(k,1n+n),1n+Nat.add(k,n),A.right_succ(k,n)) : {Z.high(w,_) == False{} : Bool}
    ok

def smaller(k: Nat, +w: Nat, +n: Nat, ok: Room(w,k,n)) -> {Z.high(w,n) == False{} : Bool}:
  match k:
    case 0n: ok
    case 1n+ +j: smaller(j,w,n,less_room(w,Nat.add(j,n),ok))

def pairs(n: Nat) -> {Nat.add(n,n) == Z.twice(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Nat,Nat.add(k,1n+k),1n+Nat.add(k,k),A.right_succ(k,k)) : {1n+_ == 2n+Z.twice(k) : Nat}
      %pairs(k) : {2n+Nat.add(k,k) == 2n+_ : Nat}
        {==}

def halved(n: Nat) -> {Z.quotient(1n+Z.twice(n),0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      %Equal.sym(Nat,Z.quotient(1n+Z.twice(m),1n),1n+Z.quotient(1n+Z.twice(m),0n),Z.bump(1n+Z.twice(m),0n)) : {_ == 1n+m : Nat}
      %Equal.sym(Nat,Z.quotient(1n+Z.twice(m),0n),m,halved(m)) : {1n+_ == 1n+m : Nat}
        {==}

def odd(+k: Nat, +n: Nat, low: {Z.high(k,n) == False{} : Bool}) -> {Z.high(1n+k,1n+Z.twice(n)) == False{} : Bool}:
  %Equal.sym(Nat,Z.quotient(1n+Z.twice(n),0n),n,halved(n)) : {Z.high(k,_) == False{} : Bool}
    low

# Even a walk over every row leaves the count below 2^31.
def twofold(+k: Nat, +n: Nat, low: {Z.high(k,n) == False{} : Bool}) -> Room(1n+k,1n+n,n):
  %Equal.sym(Nat,Nat.add(n,n),Z.twice(n),pairs(n)) : {Z.high(1n+k,1n+_) == False{} : Bool}
    odd(k,n,low)

def doubled(+n: Nat, low: {Z.high(30n,n) == False{} : Bool}) -> Room(31n,1n+n,n):
  twofold(30n,n,low)

def fitting(+n: Nat, low: {Z.high(31n,n) == False{} : Bool}) -> {K.fit(n) == True{} : Bool}:
  %W.signed32(n) : {_ == True{} : Bool}
  %Equal.sym(Bool,Z.high(31n,n),False{},low) : {Bool.or(Bool.not(_),K.fit(n)) == True{} : Bool}
    {==}

def counted(+k: Nat, +n: Nat, ok: Room(31n,k,n)) -> {K.fit(n) == True{} : Bool}:
  fitting(n,smaller(k,31n,n,ok))
