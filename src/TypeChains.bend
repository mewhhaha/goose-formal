import Base
import ./Bits.bend as B
import ./ClassInvariant.bend as C
import ./Enlarge.bend as E
import ./MemoRows.bend as D
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./TypeLinkResult.bend as L
import ./TypeSync.bend as Y
import ./TypeSyncResult.bend as R

def filled(m: Maybe<&2,Nat>) -> Bool:
  match m:
    case None{}: False{}
    case Some{i}: True{}

def reaches(m: Maybe<&2,Nat>, i: Nat) -> Bool:
  match m:
    case None{}: False{}
    case Some{k}: Nat.is_lt(i,1n+k)

def under(m: Maybe<&2,Nat>, n: Nat) -> Bool:
  match m:
    case None{}: True{}
    case Some{k}: Nat.is_lt(k,n)

def wider(m: Maybe<&2,Nat>, +n: Nat, ok: {under(m,n) == True{} : Bool}) -> {under(m,1n+n) == True{} : Bool}:
  match m:
    case None{}: {==}
    case Some{+k}: R.later(k,n,ok)

def below_either(here: Bool, +m: Maybe<&2,Nat>, +n: Nat, ok: {under(m,n) == True{} : Bool}) ->
  {under(Bool.pick(Maybe<&2,Nat>,here,Some{n},m),1n+n) == True{} : Bool}:
  match here:
    case True{}: E.last(n)
    case False{}: wider(m,n,ok)

def last_under(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat) -> {under(Y.last(n,s,b,k),n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +j: below_either(Nat.is_eq(Y.home(s,b,j),k),Y.last(j,s,b,k),j,last_under(j,s,b,k))

def bound(m: Maybe<&2,Nat>, +i: Nat, +n: Nat, ok: {under(m,n) == True{} : Bool}, at: {reaches(m,i) == True{} : Bool}) ->
  {Nat.is_lt(i,1n+n) == True{} : Bool}:
  match m:
    case None{}: L.conflict({Nat.is_lt(i,1n+n) == True{} : Bool},at)
    case Some{+k}: R.less(i,1n+k,1n+n,at,ok)

def reached(m: Maybe<&2,Nat>, l: Maybe<&2,Nat>, here: Bool, inside: Bool, +i: Nat, +n: Nat, same: {filled(m) == reaches(l,i) : Bool}, 
            wide: {inside == Nat.is_lt(i,1n+n) : Bool}, ok: {under(l,n) == True{} : Bool}) ->
  {filled(Y.either(m,Bool.and(inside,here),n)) == reaches(Bool.pick(Maybe<&2,Nat>,here,Some{n},l),i) : Bool}:
  match m l here inside:
    case Some{x} +l True{} _: Equal.sym(Bool,Nat.is_lt(i,1n+n),True{},bound(l,i,n,ok,Equal.sym(Bool,True{},reaches(l,i),same)))
    case Some{x} l False{} _: same
    case None{} l False{} True{}: same
    case None{} l False{} False{}: same
    case None{} l True{} True{}: wide
    case None{} l True{} False{}: wide

# There is a row from i on exactly if i does not lie behind the last row.
def meets(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +i: Nat) -> {filled(Y.first(n,s,b,k,i)) == reaches(Y.last(n,s,b,k),i) : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +j: reached(Y.first(j,s,b,k,i),Y.last(j,s,b,k),Nat.is_eq(Y.home(s,b,j),k),Nat.is_lt(i,1n+j),i,j,meets(j,s,b,k,i),{==},last_under(j,s,b,k))

# Writing one column of a row.
def link_only(row: List<&2,Nat>, +v: Nat) -> {S.cell(S.set_cell(row,1n,v),0n) == S.cell(row,0n) : Nat}:
  match row:
    case Nil{}: {==}
    case x <> rest: {==}

def here(row: List<&2,Nat>, +v: Nat) -> {S.cell(S.set_cell(row,0n,v),0n) == v : Nat}:
  match row:
    case Nil{}: {==}
    case x <> rest: {==}

def elsewhere(a: List<&2,List<&2,Nat>>, k: Nat, j: Nat, +c: Nat, +v: Nat, no: {Nat.is_eq(k,j) == False{} : Bool}) ->
  {S.row_at(S.replaced(a,k,c,v),j) == S.row_at(a,j) : List<&2,Nat>}:
  match a k j:
    case Nil{} _ _: {==}
    case row <> rest 0n 0n: L.conflict({S.row_at(S.replaced(row <> rest,0n,c,v),0n) == row : List<&2,Nat>},Equal.sym(Bool,True{},False{},no))
    case row <> rest 0n 1n+i: {==}
    case row <> rest 1n+n 0n: {==}
    case row <> rest 1n+n 1n+i: elsewhere(rest,n,i,c,v,no)

def written(a: List<&2,List<&2,Nat>>, k: Nat, +c: Nat, +v: Nat, inside: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}) ->
  {S.row_at(S.replaced(a,k,c,v),k) == S.set_cell(S.row_at(a,k),c,v) : List<&2,Nat>}:
  match a k:
    case Nil{} +n: L.conflict({S.row_at(S.replaced([],n,c,v),n) == S.set_cell(S.row_at([],n),c,v) : List<&2,Nat>},R.nothing(n,inside))
    case row <> rest 0n: {==}
    case row <> rest 1n+n: written(rest,n,c,v,inside)

def hash_kept(b: List<&2,List<&2,Nat>>, x: Nat, j: Nat, +v: Nat) -> {S.cell(S.row_at(S.replaced(b,x,0n,v),j),1n) == S.cell(S.row_at(b,j),1n) : Nat}:
  match b x j:
    case Nil{} _ _: {==}
    case row <> rest 0n 0n: R.beside(row,v)
    case row <> rest 0n 1n+i: {==}
    case row <> rest 1n+n 0n: {==}
    case row <> rest 1n+n 1n+i: hash_kept(rest,n,i,v)

def home_kept(+s: Nat, +b: List<&2,List<&2,Nat>>, +x: Nat, +j: Nat, +v: Nat) -> {Y.home(s,S.replaced(b,x,0n,v),j) == Y.home(s,b,j) : Nat}:
  %Equal.sym(Nat,S.cell(S.row_at(S.replaced(b,x,0n,v),j),1n),S.cell(S.row_at(b,j),1n),hash_kept(b,x,j,v)) :
    {B.masked(64n,_,S.difference(64n,s,1n)) == Y.home(s,b,j) : Nat}
  {==}

def first_kept(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +i: Nat, +x: Nat, +v: Nat) ->
  {Y.first(n,s,S.replaced(b,x,0n,v),k,i) == Y.first(n,s,b,k,i) : Maybe<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Nat,Y.home(s,S.replaced(b,x,0n,v),j),Y.home(s,b,j),home_kept(s,b,x,j,v)) :
        {Y.either(Y.first(j,s,S.replaced(b,x,0n,v),k,i),Bool.and(Nat.is_lt(i,1n+j),Nat.is_eq(_,k)),j) == Y.first(1n+j,s,b,k,i) : Maybe<&2,Nat>}
      %Equal.sym(Maybe<&2,Nat>,Y.first(j,s,S.replaced(b,x,0n,v),k,i),Y.first(j,s,b,k,i),first_kept(j,s,b,k,i,x,v)) :
        {Y.either(_,Bool.and(Nat.is_lt(i,1n+j),Nat.is_eq(Y.home(s,b,j),k)),j) == Y.first(1n+j,s,b,k,i) : Maybe<&2,Nat>}
      {==}

def last_kept(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +x: Nat, +v: Nat) ->
  {Y.last(n,s,S.replaced(b,x,0n,v),k) == Y.last(n,s,b,k) : Maybe<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Nat,Y.home(s,S.replaced(b,x,0n,v),j),Y.home(s,b,j),home_kept(s,b,x,j,v)) :
        {Bool.pick(Maybe<&2,Nat>,Nat.is_eq(_,k),Some{j},Y.last(j,s,S.replaced(b,x,0n,v),k)) == Y.last(1n+j,s,b,k) : Maybe<&2,Nat>}
      %Equal.sym(Maybe<&2,Nat>,Y.last(j,s,S.replaced(b,x,0n,v),k),Y.last(j,s,b,k),last_kept(j,s,b,k,x,v)) :
        {Bool.pick(Maybe<&2,Nat>,Nat.is_eq(Y.home(s,b,j),k),Some{j},_) == Y.last(1n+j,s,b,k) : Maybe<&2,Nat>}
      {==}


def Ends(+k: Nat, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>) -> Bool:
  Bool.and(Y.names(S.cell(S.row_at(a,k),0n),Y.first(n,S.rows(a),b,k,0n)),Y.names(S.cell(S.row_at(a,k),1n),Y.last(n,S.rows(a),b,k)))

def Next(+i: Nat, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>) -> Bool:
  Y.names(S.cell(S.row_at(b,i),0n),Y.first(n,s,b,Y.home(s,b,i),1n+i))

def end_or(same: Bool, +j: Nat, +k: Nat, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, is_same: {Nat.is_eq(k,j) == same : Bool}, inside: {Nat.is_lt(k,1n+j) == True{} : Bool},
           at: {Ends(j,n,a,b) == True{} : Bool}, more: @+less:{Nat.is_lt(k,j) == True{} : Bool} -> {Ends(k,n,a,b) == True{} : Bool}) -> {Ends(k,n,a,b) == True{} : Bool}:
  match same:
    case True{}: %Equal.sym(Nat,k,j,C.index(k,j,is_same)) : {Ends(_,n,a,b) == True{} : Bool} at
    case False{}: more(C.lt(k,j,inside,is_same))

def next_or(same: Bool, +j: Nat, +k: Nat, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, is_same: {Nat.is_eq(k,j) == same : Bool}, inside: {Nat.is_lt(k,1n+j) == True{} : Bool},
            at: {Next(j,n,s,b) == True{} : Bool}, more: @+less:{Nat.is_lt(k,j) == True{} : Bool} -> {Next(k,n,s,b) == True{} : Bool}) -> {Next(k,n,s,b) == True{} : Bool}:
  match same:
    case True{}: %Equal.sym(Nat,k,j,C.index(k,j,is_same)) : {Next(_,n,s,b) == True{} : Bool} at
    case False{}: more(C.lt(k,j,inside,is_same))

# Read the check of one row out of the checks of all rows below m.
def end_in(m: Nat, +k: Nat, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +ok: {Y.ends(m,n,a,b) == True{} : Bool}, +inside: {Nat.is_lt(k,m) == True{} : Bool}) ->
  {Ends(k,n,a,b) == True{} : Bool}:
  match m:
    case 0n: L.conflict({Ends(k,n,a,b) == True{} : Bool},R.nothing(k,inside))
    case 1n+ +j: end_or(Nat.is_eq(k,j),j,k,n,a,b,{==},inside,R.left(Ends(j,n,a,b),Y.ends(j,n,a,b),ok),
      +less => end_in(j,k,n,a,b,R.right(Ends(j,n,a,b),Y.ends(j,n,a,b),ok),less))

def next_in(m: Nat, +k: Nat, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +ok: {Y.nexts(m,n,s,b) == True{} : Bool}, +inside: {Nat.is_lt(k,m) == True{} : Bool}) ->
  {Next(k,n,s,b) == True{} : Bool}:
  match m:
    case 0n: L.conflict({Next(k,n,s,b) == True{} : Bool},R.nothing(k,inside))
    case 1n+ +j: next_or(Nat.is_eq(k,j),j,k,n,s,b,{==},inside,R.left(Next(j,n,s,b),Y.nexts(j,n,s,b),ok),
      +less => next_in(j,k,n,s,b,R.right(Next(j,n,s,b),Y.nexts(j,n,s,b),ok),less))

def nobody(m: Maybe<&2,Nat>, no: {filled(m) == False{} : Bool}) -> {m == None{} : Maybe<&2,Nat>}:
  match m:
    case None{}: {==}
    case Some{i}: L.conflict({Some{i} == None{} : Maybe<&2,Nat>},Equal.sym(Bool,True{},False{},no))

def idle(m: Maybe<&2,Nat>, n: Nat) -> {Y.either(m,False{},n) == m : Maybe<&2,Nat>}:
  match m:
    case None{}: {==}
    case Some{i}: {==}

def taken(m: Maybe<&2,Nat>, here: Bool, n: Nat, some: {filled(m) == True{} : Bool}) -> {Y.either(m,here,n) == m : Maybe<&2,Nat>}:
  match m:
    case None{}: L.conflict({Y.either(None{},here,n) == None{} : Maybe<&2,Nat>},some)
    case Some{i}: {==}

def least(v: Nat) -> {Cmp.is_lt(Nat.cmp(v,0n)) == False{} : Bool}:
  match v:
    case 0n: {==}
    case 1n+k: {==}

def low(+v: Nat, +n: Nat, less: {Nat.is_lt(v,n) == True{} : Bool}, few: {Z.high(63n,n) == False{} : Bool}) -> {Cmp.is_lt(Z.compare(v,0n)) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,v),False{},R.shrunk(63n,v,n,less,few)) : {Cmp.is_lt(Z.order(_,False{},v,0n)) == False{} : Bool}
  least(v)

# The sign of its last cell tells whether a bucket is empty.
def emptiness(+m: Maybe<&2,Nat>, +v: Nat, +n: Nat, +ok: {Y.names(v,m) == True{} : Bool}, small: {under(m,n) == True{} : Bool}, few: {Z.high(63n,n) == False{} : Bool}) ->
  {m == Bool.pick(Maybe<&2,Nat>,Cmp.is_lt(Z.compare(v,0n)),None{},Some{v}) : Maybe<&2,Nat>}:
  match m:
    case None{}:
      %Equal.sym(Bool,Z.high(63n,v),True{},ok) : {None{} == Bool.pick(Maybe<&2,Nat>,Cmp.is_lt(Z.order(_,False{},v,0n)),None{},Some{v}) : Maybe<&2,Nat>}
      {==}
    case Some{+i}:
      %C.index(v,i,ok) : {Some{_} == Bool.pick(Maybe<&2,Nat>,Cmp.is_lt(Z.compare(v,0n)),None{},Some{v}) : Maybe<&2,Nat>}
      %Equal.sym(Bool,Cmp.is_lt(Z.compare(v,0n)),False{},low(v,n,%Equal.sym(Nat,v,i,C.index(v,i,ok)) : {Nat.is_lt(_,n) == True{} : Bool} small,few)) :
        {Some{v} == Bool.pick(Maybe<&2,Nat>,_,None{},Some{v}) : Maybe<&2,Nat>}
      {==}

def itself(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: itself(k)

# The cells of a bucket after row n went into bucket k, where q tells
# whether it is this bucket and e whether bucket k was empty.
def ends_cells(q: Bool, e: Bool, +n: Nat, +h: Nat, +l: Nat, +m: Maybe<&2,Nat>, +o: Maybe<&2,Nat>, +ok: {Bool.and(Y.names(h,m),Y.names(l,o)) == True{} : Bool},
               +some: {Bool.or(Bool.not(q),Bool.not(e)) == Bool.or(Bool.not(q),filled(m)) : Bool}) ->
  {Bool.and(Y.names(Bool.pick(Nat,Bool.and(q,e),n,h),Y.either(m,q,n)),Y.names(Bool.pick(Nat,q,n,l),Bool.pick(Maybe<&2,Nat>,q,Some{n},o))) == True{} : Bool}:
  match q e:
    case False{} _:
      %Equal.sym(Maybe<&2,Nat>,Y.either(m,False{},n),m,idle(m,n)) : {Bool.and(Y.names(h,_),Y.names(l,o)) == True{} : Bool}
      ok
    case True{} True{}:
      %Equal.sym(Maybe<&2,Nat>,m,None{},nobody(m,Equal.sym(Bool,False{},filled(m),some))) : {Bool.and(Y.names(n,Y.either(_,True{},n)),Nat.is_eq(n,n)) == True{} : Bool}
      R.both(Nat.is_eq(n,n),Nat.is_eq(n,n),itself(n),itself(n))
    case True{} False{}:
      %Equal.sym(Maybe<&2,Nat>,Y.either(m,True{},n),m,taken(m,True{},n,Equal.sym(Bool,True{},filled(m),some))) : {Bool.and(Y.names(h,_),Nat.is_eq(n,n)) == True{} : Bool}
      R.both(Y.names(h,m),Nat.is_eq(n,n),R.left(Y.names(h,m),Y.names(l,o),ok),itself(n))

def buckets(e: Bool, +a: List<&2,List<&2,Nat>>, +k: Nat, +n: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,e,S.replaced(S.replaced(a,k,0n,n),k,1n,n),S.replaced(a,k,1n,n))

def links(e: Bool, +b: List<&2,List<&2,Nat>>, +n: Nat, +v: Nat, +minus: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,e,S.replaced(b,n,0n,minus),S.replaced(S.replaced(b,n,0n,minus),v,0n,n))

def bucket_row(e: Bool, +a: List<&2,List<&2,Nat>>, +k: Nat, +n: Nat, +j: Nat, +no: {Nat.is_eq(k,j) == False{} : Bool}) ->
  {S.row_at(buckets(e,a,k,n),j) == S.row_at(a,j) : List<&2,Nat>}:
  match e:
    case True{}: Equal.trans(List<&2,Nat>,S.row_at(S.replaced(S.replaced(a,k,0n,n),k,1n,n),j),S.row_at(S.replaced(a,k,0n,n),j),S.row_at(a,j),
      elsewhere(S.replaced(a,k,0n,n),k,j,1n,n,no),elsewhere(a,k,j,0n,n,no))
    case False{}: elsewhere(a,k,j,1n,n,no)

def own_row(e: Bool, +a: List<&2,List<&2,Nat>>, +k: Nat, +n: Nat, +inside: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}) ->
  {S.row_at(buckets(e,a,k,n),k) == S.set_cell(Bool.pick(List<&2,Nat>,e,S.set_cell(S.row_at(a,k),0n,n),S.row_at(a,k)),1n,n) : List<&2,Nat>}:
  match e:
    case True{}:
      %written(a,k,0n,n,inside) : {S.row_at(S.replaced(S.replaced(a,k,0n,n),k,1n,n),k) == S.set_cell(_,1n,n) : List<&2,Nat>}
      written(S.replaced(a,k,0n,n),k,1n,n,%Equal.sym(Nat,S.rows(S.replaced(a,k,0n,n)),S.rows(a),D.length(a,k,0n,n)) : {Nat.is_lt(k,_) == True{} : Bool} inside)
    case False{}: written(a,k,1n,n,inside)

def head_cell(e: Bool, +row: List<&2,Nat>, +n: Nat) ->
  {S.cell(S.set_cell(Bool.pick(List<&2,Nat>,e,S.set_cell(row,0n,n),row),1n,n),0n) == Bool.pick(Nat,e,n,S.cell(row,0n)) : Nat}:
  match e:
    case True{}: Equal.trans(Nat,S.cell(S.set_cell(S.set_cell(row,0n,n),1n,n),0n),S.cell(S.set_cell(row,0n,n),0n),n,link_only(S.set_cell(row,0n,n),n),here(row,n))
    case False{}: link_only(row,n)

def Cells(q: Bool, e: Bool, +a: List<&2,List<&2,Nat>>, +k: Nat, +j: Nat, +n: Nat) -> Data:
  +Sigma<{S.cell(S.row_at(buckets(e,a,k,n),j),0n) == Bool.pick(Nat,Bool.and(q,e),n,S.cell(S.row_at(a,j),0n)) : Nat}, _ =>
    {S.cell(S.row_at(buckets(e,a,k,n),j),1n) == Bool.pick(Nat,q,n,S.cell(S.row_at(a,j),1n)) : Nat}>

def cells(q: Bool, +e: Bool, +a: List<&2,List<&2,Nat>>, +k: Nat, +j: Nat, +n: Nat, +same: {Nat.is_eq(k,j) == q : Bool}, +inside: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}) -> Cells(q,e,a,k,j,n):
  match q:
    case False{}:
      %Equal.sym(List<&2,Nat>,S.row_at(buckets(e,a,k,n),j),S.row_at(a,j),bucket_row(e,a,k,n,j,same)) :
        +Sigma<{S.cell(_,0n) == S.cell(S.row_at(a,j),0n) : Nat}, _ => {S.cell(_,1n) == S.cell(S.row_at(a,j),1n) : Nat}>
      ({==},{==})
    case True{}:
      %C.index(k,j,same) : Cells(True{},e,a,k,_,n)
      %Equal.sym(List<&2,Nat>,S.row_at(buckets(e,a,k,n),k),S.set_cell(Bool.pick(List<&2,Nat>,e,S.set_cell(S.row_at(a,k),0n,n),S.row_at(a,k)),1n,n),own_row(e,a,k,n,inside)) :
        +Sigma<{S.cell(_,0n) == Bool.pick(Nat,e,n,S.cell(S.row_at(a,k),0n)) : Nat}, _ => {S.cell(_,1n) == n : Nat}>
      (head_cell(e,S.row_at(a,k),n),R.second(Bool.pick(List<&2,Nat>,e,S.set_cell(S.row_at(a,k),0n,n),S.row_at(a,k)),n))

def size(e: Bool, +a: List<&2,List<&2,Nat>>, +k: Nat, +n: Nat) -> {S.rows(buckets(e,a,k,n)) == S.rows(a) : Nat}:
  match e:
    case True{}: Equal.trans(Nat,S.rows(S.replaced(S.replaced(a,k,0n,n),k,1n,n)),S.rows(S.replaced(a,k,0n,n)),S.rows(a),D.length(S.replaced(a,k,0n,n),k,1n,n),D.length(a,k,0n,n))
    case False{}: D.length(a,k,1n,n)

def first_same(e: Bool, +m: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +i: Nat, +n: Nat, +v: Nat, +minus: Nat) ->
  {Y.first(m,s,links(e,b,n,v,minus),k,i) == Y.first(m,s,b,k,i) : Maybe<&2,Nat>}:
  match e:
    case True{}: first_kept(m,s,b,k,i,n,minus)
    case False{}: Equal.trans(Maybe<&2,Nat>,Y.first(m,s,S.replaced(S.replaced(b,n,0n,minus),v,0n,n),k,i),Y.first(m,s,S.replaced(b,n,0n,minus),k,i),Y.first(m,s,b,k,i),
      first_kept(m,s,S.replaced(b,n,0n,minus),k,i,v,n),first_kept(m,s,b,k,i,n,minus))

def last_same(e: Bool, +m: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +n: Nat, +v: Nat, +minus: Nat) ->
  {Y.last(m,s,links(e,b,n,v,minus),k) == Y.last(m,s,b,k) : Maybe<&2,Nat>}:
  match e:
    case True{}: last_kept(m,s,b,k,n,minus)
    case False{}: Equal.trans(Maybe<&2,Nat>,Y.last(m,s,S.replaced(S.replaced(b,n,0n,minus),v,0n,n),k),Y.last(m,s,S.replaced(b,n,0n,minus),k),Y.last(m,s,b,k),
      last_kept(m,s,S.replaced(b,n,0n,minus),k,v,n),last_kept(m,s,b,k,n,minus))

def home_same(e: Bool, +s: Nat, +b: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +v: Nat, +minus: Nat) -> {Y.home(s,links(e,b,n,v,minus),i) == Y.home(s,b,i) : Nat}:
  match e:
    case True{}: home_kept(s,b,n,i,minus)
    case False{}: Equal.trans(Nat,Y.home(s,S.replaced(S.replaced(b,n,0n,minus),v,0n,n),i),Y.home(s,S.replaced(b,n,0n,minus),i),Y.home(s,b,i),
      home_kept(s,S.replaced(b,n,0n,minus),v,i,n),home_kept(s,b,n,i,minus))

def started(e: Bool, v: Nat) -> {reaches(Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}),0n) == Bool.not(e) : Bool}:
  match e:
    case True{}: {==}
    case False{}: {==}

def begun(q: Bool, +e: Bool, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +j: Nat, +v: Nat, same: {Nat.is_eq(k,j) == q : Bool},
          tail: {Y.last(n,s,b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>}) ->
  {Bool.or(Bool.not(q),Bool.not(e)) == Bool.or(Bool.not(q),filled(Y.first(n,s,b,j,0n))) : Bool}:
  match q:
    case False{}: {==}
    case True{}:
      %C.index(k,j,same) : {Bool.not(e) == filled(Y.first(n,s,b,_,0n)) : Bool}
      %Equal.sym(Bool,filled(Y.first(n,s,b,k,0n)),reaches(Y.last(n,s,b,k),0n),meets(n,s,b,k,0n)) : {Bool.not(e) == _ : Bool}
      %Equal.sym(Maybe<&2,Nat>,Y.last(n,s,b,k),Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}),tail) : {Bool.not(e) == reaches(_,0n) : Bool}
      Equal.sym(Bool,reaches(Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}),0n),Bool.not(e),started(e,v))

def celled(+q: Bool, +e: Bool, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +k: Nat, +j: Nat, +n: Nat, +s: Nat, both: Cells(q,e,a,k,j,n),
           ok: {Bool.and(Y.names(Bool.pick(Nat,Bool.and(q,e),n,S.cell(S.row_at(a,j),0n)),Y.either(Y.first(n,s,b,j,0n),q,n)),
                  Y.names(Bool.pick(Nat,q,n,S.cell(S.row_at(a,j),1n)),Bool.pick(Maybe<&2,Nat>,q,Some{n},Y.last(n,s,b,j)))) == True{} : Bool}) ->
  {Bool.and(Y.names(S.cell(S.row_at(buckets(e,a,k,n),j),0n),Y.either(Y.first(n,s,b,j,0n),q,n)),
     Y.names(S.cell(S.row_at(buckets(e,a,k,n),j),1n),Bool.pick(Maybe<&2,Nat>,q,Some{n},Y.last(n,s,b,j)))) == True{} : Bool}:
  (head,tail) = both
  +row = S.row_at(buckets(e,a,k,n),j)
  %Equal.sym(Nat,S.cell(row,0n),Bool.pick(Nat,Bool.and(q,e),n,S.cell(S.row_at(a,j),0n)),head) :
    {Bool.and(Y.names(_,Y.either(Y.first(n,s,b,j,0n),q,n)),Y.names(S.cell(row,1n),Bool.pick(Maybe<&2,Nat>,q,Some{n},Y.last(n,s,b,j)))) == True{} : Bool}
  %Equal.sym(Nat,S.cell(row,1n),Bool.pick(Nat,q,n,S.cell(S.row_at(a,j),1n)),tail) :
    {Bool.and(Y.names(Bool.pick(Nat,Bool.and(q,e),n,S.cell(S.row_at(a,j),0n)),Y.either(Y.first(n,s,b,j,0n),q,n)),
       Y.names(_,Bool.pick(Maybe<&2,Nat>,q,Some{n},Y.last(n,s,b,j)))) == True{} : Bool}
  ok

# Every bucket still names its first and last row after row n went into
# its bucket k.
def end_step(+e: Bool, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +j: Nat, +v: Nat, +minus: Nat, +slot: {Y.home(S.rows(a),b,n) == k : Nat},
             +inside: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}, +tail: {Y.last(n,S.rows(a),b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>}, +ok: {Ends(j,n,a,b) == True{} : Bool}) ->
  {Ends(j,1n+n,buckets(e,a,k,n),links(e,b,n,v,minus)) == True{} : Bool}:
  +s = S.rows(a)
  +q = Nat.is_eq(k,j)
  +x = S.cell(S.row_at(buckets(e,a,k,n),j),0n)
  +y = S.cell(S.row_at(buckets(e,a,k,n),j),1n)
  +z = links(e,b,n,v,minus)
  %Equal.sym(Nat,S.rows(buckets(e,a,k,n)),s,size(e,a,k,n)) : {Bool.and(Y.names(x,Y.first(1n+n,_,z,j,0n)),Y.names(y,Y.last(1n+n,_,z,j))) == True{} : Bool}
  %Equal.sym(Maybe<&2,Nat>,Y.first(1n+n,s,z,j,0n),Y.first(1n+n,s,b,j,0n),first_same(e,1n+n,s,b,j,0n,n,v,minus)) :
    {Bool.and(Y.names(x,_),Y.names(y,Y.last(1n+n,s,z,j))) == True{} : Bool}
  %Equal.sym(Maybe<&2,Nat>,Y.last(1n+n,s,z,j),Y.last(1n+n,s,b,j),last_same(e,1n+n,s,b,j,n,v,minus)) :
    {Bool.and(Y.names(x,Y.first(1n+n,s,b,j,0n)),Y.names(y,_)) == True{} : Bool}
  %Equal.sym(Nat,Y.home(s,b,n),k,slot) :
    {Bool.and(Y.names(x,Y.either(Y.first(n,s,b,j,0n),Nat.is_eq(_,j),n)),Y.names(y,Bool.pick(Maybe<&2,Nat>,Nat.is_eq(_,j),Some{n},Y.last(n,s,b,j)))) == True{} : Bool}
  celled(q,e,a,b,k,j,n,s,cells(q,e,a,k,j,n,{==},inside),ends_cells(q,e,n,S.cell(S.row_at(a,j),0n),S.cell(S.row_at(a,j),1n),Y.first(n,s,b,j,0n),Y.last(n,s,b,j),ok,
    begun(q,e,n,s,b,k,j,v,{==},tail)))

def next_cells(q: Bool, r: Bool, +n: Nat, +w: Nat, +m: Maybe<&2,Nat>, ok: {Y.names(w,m) == True{} : Bool},
               some: {Bool.pick(Bool,q,filled(m),False{}) == Bool.pick(Bool,q,Bool.not(r),r) : Bool}) ->
  {Y.names(Bool.pick(Nat,r,n,w),Y.either(m,q,n)) == True{} : Bool}:
  match q r:
    case True{} True{}:
      %Equal.sym(Maybe<&2,Nat>,m,None{},nobody(m,some)) : {Y.names(n,Y.either(_,True{},n)) == True{} : Bool}
      itself(n)
    case True{} False{}:
      %Equal.sym(Maybe<&2,Nat>,Y.either(m,True{},n),m,taken(m,True{},n,some)) : {Y.names(w,_) == True{} : Bool}
      ok
    case False{} True{}: L.conflict({Y.names(n,Y.either(m,False{},n)) == True{} : Bool},some)
    case False{} False{}:
      %Equal.sym(Maybe<&2,Nat>,Y.either(m,False{},n),m,idle(m,n)) : {Y.names(w,_) == True{} : Bool}
      ok

def between(i: Nat, v: Nat, ok: {Nat.is_lt(i,1n+v) == True{} : Bool}) -> {Nat.is_lt(i,v) == Bool.not(Nat.is_eq(v,i)) : Bool}:
  match i v:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+j 0n: L.conflict({Nat.is_lt(1n+j,0n) == Bool.not(Nat.is_eq(0n,1n+j)) : Bool},R.nothing(j,ok))
    case 1n+j 1n+k: between(j,k,ok)

def last_reached(same: Bool, +j: Nat, +i: Nat, here: Bool, +l: Maybe<&2,Nat>, is_same: {Nat.is_eq(i,j) == same : Bool}, inside: {Nat.is_lt(i,1n+j) == True{} : Bool},
                 own: {Bool.or(Bool.not(same),here) == True{} : Bool}, more: @+less:{Nat.is_lt(i,j) == True{} : Bool} -> {reaches(l,i) == True{} : Bool}) ->
  {reaches(Bool.pick(Maybe<&2,Nat>,here,Some{j},l),i) == True{} : Bool}:
  match same here:
    case _ True{}: inside
    case True{} False{}: L.conflict({reaches(l,i) == True{} : Bool},own)
    case False{} False{}: more(C.lt(i,j,inside,is_same))

def owned(same: Bool, +j: Nat, +i: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, is_same: {Nat.is_eq(i,j) == same : Bool}, slot: {Y.home(s,b,i) == k : Nat}) ->
  {Bool.or(Bool.not(same),Nat.is_eq(Y.home(s,b,j),k)) == True{} : Bool}:
  match same:
    case False{}: {==}
    case True{}:
      %C.index(i,j,is_same) : {Nat.is_eq(Y.home(s,b,_),k) == True{} : Bool}
      %Equal.sym(Nat,Y.home(s,b,i),k,slot) : {Nat.is_eq(_,k) == True{} : Bool}
      itself(k)

# No row of a bucket lies behind its last one.
def member(n: Nat, +i: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +inside: {Nat.is_lt(i,n) == True{} : Bool}, +slot: {Y.home(s,b,i) == k : Nat}) ->
  {reaches(Y.last(n,s,b,k),i) == True{} : Bool}:
  match n:
    case 0n: L.conflict({reaches(None{},i) == True{} : Bool},R.nothing(i,inside))
    case 1n+ +j: last_reached(Nat.is_eq(i,j),j,i,Nat.is_eq(Y.home(s,b,j),k),Y.last(j,s,b,k),{==},inside,owned(Nat.is_eq(i,j),j,i,s,b,k,{==},slot),
      +less => member(j,i,s,b,k,less,slot))

def InBucket(m: Maybe<&2,Nat>, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat) -> Bool:
  match m:
    case None{}: True{}
    case Some{i}: Nat.is_eq(Y.home(s,b,i),k)

def last_in(here: Bool, +j: Nat, +m: Maybe<&2,Nat>, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, is_here: {Nat.is_eq(Y.home(s,b,j),k) == here : Bool}, ok: {InBucket(m,s,b,k) == True{} : Bool}) ->
  {InBucket(Bool.pick(Maybe<&2,Nat>,here,Some{j},m),s,b,k) == True{} : Bool}:
  match here:
    case True{}: is_here
    case False{}: ok

def last_home(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat) -> {InBucket(Y.last(n,s,b,k),s,b,k) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +j: last_in(Nat.is_eq(Y.home(s,b,j),k),j,Y.last(j,s,b,k),s,b,k,{==},last_home(j,s,b,k))

def another(e: Bool, r: Bool, +v: Nat, +i: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, same: {Nat.is_eq(v,i) == r : Bool},
            slot: {InBucket(Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}),s,b,k) == True{} : Bool}, +no: {Nat.is_eq(k,Y.home(s,b,i)) == False{} : Bool}) ->
  {False{} == Bool.and(Bool.not(e),r) : Bool}:
  match e r:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}:
      L.conflict({False{} == True{} : Bool},%itself(k) : {False{} == _ : Bool} Equal.sym(Bool,Nat.is_eq(k,k),False{},
        %C.index(Y.home(s,b,v),k,slot) : {Nat.is_eq(k,_) == False{} : Bool} %Equal.sym(Nat,v,i,C.index(v,i,same)) : {Nat.is_eq(k,Y.home(s,b,_)) == False{} : Bool} no))

def behind(e: Bool, +i: Nat, +v: Nat, ok: {reaches(Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}),i) == True{} : Bool}) ->
  {reaches(Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}),1n+i) == Bool.not(Bool.and(Bool.not(e),Nat.is_eq(v,i))) : Bool}:
  match e:
    case True{}: ok
    case False{}: between(i,v,ok)

# Where the link of an earlier row changes: at the last row of the bucket.
def link_cell(e: Bool, r: Bool, +b: List<&2,List<&2,Nat>>, +n: Nat, +v: Nat, +i: Nat, +minus: Nat, +same: {Nat.is_eq(v,i) == r : Bool},
              +no: {Nat.is_eq(n,i) == False{} : Bool}, inside: {Nat.is_lt(i,S.rows(b)) == True{} : Bool}) ->
  {S.cell(S.row_at(links(e,b,n,v,minus),i),0n) == Bool.pick(Nat,Bool.and(Bool.not(e),r),n,S.cell(S.row_at(b,i),0n)) : Nat}:
  match e r:
    case True{} _:
      %Equal.sym(List<&2,Nat>,S.row_at(S.replaced(b,n,0n,minus),i),S.row_at(b,i),elsewhere(b,n,i,0n,minus,no)) : {S.cell(_,0n) == S.cell(S.row_at(b,i),0n) : Nat}
      {==}
    case False{} False{}:
      %Equal.sym(List<&2,Nat>,S.row_at(S.replaced(S.replaced(b,n,0n,minus),v,0n,n),i),S.row_at(S.replaced(b,n,0n,minus),i),elsewhere(S.replaced(b,n,0n,minus),v,i,0n,n,same)) :
        {S.cell(_,0n) == S.cell(S.row_at(b,i),0n) : Nat}
      %Equal.sym(List<&2,Nat>,S.row_at(S.replaced(b,n,0n,minus),i),S.row_at(b,i),elsewhere(b,n,i,0n,minus,no)) : {S.cell(_,0n) == S.cell(S.row_at(b,i),0n) : Nat}
      {==}
    case False{} True{}:
      +zs = S.replaced(b,n,0n,minus)
      %Equal.sym(Nat,v,i,C.index(v,i,same)) : {S.cell(S.row_at(S.replaced(zs,_,0n,n),i),0n) == n : Nat}
      %Equal.sym(List<&2,Nat>,S.row_at(S.replaced(zs,i,0n,n),i),S.set_cell(S.row_at(zs,i),0n,n),
          written(zs,i,0n,n,%Equal.sym(Nat,S.rows(zs),S.rows(b),D.length(b,n,0n,minus)) : {Nat.is_lt(i,_) == True{} : Bool} inside)) :
        {S.cell(_,0n) == n : Nat}
      here(S.row_at(zs,i),n)

def lower(+v: Nat, +n: Nat, less: {Nat.is_lt(v,n) == True{} : Bool}) -> {Nat.is_eq(v,n) == False{} : Bool}:
  match v n:
    case +i 0n: L.conflict({Nat.is_eq(i,0n) == False{} : Bool},R.nothing(i,less))
    case 0n 1n+k: {==}
    case 1n+j 1n+k: lower(j,k,less)

def new_cell(e: Bool, +b: List<&2,List<&2,Nat>>, +n: Nat, +v: Nat, +minus: Nat, +inside: {Nat.is_lt(n,S.rows(b)) == True{} : Bool},
             less: {under(Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}),n) == True{} : Bool}) ->
  {S.cell(S.row_at(links(e,b,n,v,minus),n),0n) == minus : Nat}:
  match e:
    case True{}:
      +zs = S.replaced(b,n,0n,minus)
      %Equal.sym(List<&2,Nat>,S.row_at(zs,n),S.set_cell(S.row_at(b,n),0n,minus),written(b,n,0n,minus,inside)) : {S.cell(_,0n) == minus : Nat}
      here(S.row_at(b,n),minus)
    case False{}:
      +zs = S.replaced(b,n,0n,minus)
      %Equal.sym(List<&2,Nat>,S.row_at(S.replaced(zs,v,0n,n),n),S.row_at(zs,n),elsewhere(zs,v,n,0n,n,lower(v,n,less))) : {S.cell(_,0n) == minus : Nat}
      %Equal.sym(List<&2,Nat>,S.row_at(zs,n),S.set_cell(S.row_at(b,n),0n,minus),written(b,n,0n,minus,inside)) : {S.cell(_,0n) == minus : Nat}
      here(S.row_at(b,n),minus)

def stopped(n: Nat) -> {Nat.is_lt(n,n) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: stopped(k)

def over(k: Nat, n: Nat, ok: {Nat.is_lt(k,n) == True{} : Bool}) -> {Nat.is_lt(n,k) == False{} : Bool}:
  match k n:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: L.conflict({Nat.is_lt(0n,1n+i) == False{} : Bool},ok)
    case 1n+i 1n+j: over(i,j,ok)

def beyond(m: Maybe<&2,Nat>, n: Nat, ok: {under(m,n) == True{} : Bool}) -> {reaches(m,1n+n) == False{} : Bool}:
  match m:
    case None{}: {==}
    case Some{k}: over(k,n,ok)

# The new row is the last one of its bucket.
def next_new(+n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +g: Nat, +minus: Nat, +none: {Z.high(63n,minus) == True{} : Bool}) ->
  {Y.names(minus,Y.first(1n+n,s,b,g,1n+n)) == True{} : Bool}:
  %Equal.sym(Maybe<&2,Nat>,Y.first(n,s,b,g,1n+n),None{},nobody(Y.first(n,s,b,g,1n+n),
      Equal.trans(Bool,filled(Y.first(n,s,b,g,1n+n)),reaches(Y.last(n,s,b,g),1n+n),False{},meets(n,s,b,g,1n+n),beyond(Y.last(n,s,b,g),n,last_under(n,s,b,g))))) :
    {Y.names(minus,Y.either(_,Bool.and(Nat.is_lt(n,n),Nat.is_eq(Y.home(s,b,n),g)),n)) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_lt(n,n),False{},stopped(n)) : {Y.names(minus,Y.either(None{},Bool.and(_,Nat.is_eq(Y.home(s,b,n),g)),n)) == True{} : Bool}
  none

def changed(q: Bool, +e: Bool, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +v: Nat, +i: Nat, +same: {Nat.is_eq(k,Y.home(s,b,i)) == q : Bool},
            +tail: {Y.last(n,s,b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>}, inside: {Nat.is_lt(i,n) == True{} : Bool}) ->
  {Bool.pick(Bool,q,filled(Y.first(n,s,b,Y.home(s,b,i),1n+i)),False{}) == Bool.pick(Bool,q,Bool.not(Bool.and(Bool.not(e),Nat.is_eq(v,i))),Bool.and(Bool.not(e),Nat.is_eq(v,i))) : Bool}:
  match q:
    case False{}: another(e,Nat.is_eq(v,i),v,i,s,b,k,{==},%tail : {InBucket(_,s,b,k) == True{} : Bool} last_home(n,s,b,k),same)
    case True{}:
      +g = C.index(k,Y.home(s,b,i),same)
      %g : {filled(Y.first(n,s,b,_,1n+i)) == Bool.not(Bool.and(Bool.not(e),Nat.is_eq(v,i))) : Bool}
      %Equal.sym(Bool,filled(Y.first(n,s,b,k,1n+i)),reaches(Y.last(n,s,b,k),1n+i),meets(n,s,b,k,1n+i)) : {_ == Bool.not(Bool.and(Bool.not(e),Nat.is_eq(v,i))) : Bool}
      %Equal.sym(Maybe<&2,Nat>,Y.last(n,s,b,k),Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}),tail) : {reaches(_,1n+i) == Bool.not(Bool.and(Bool.not(e),Nat.is_eq(v,i))) : Bool}
      behind(e,i,v,%tail : {reaches(_,i) == True{} : Bool} member(n,i,s,b,k,inside,Equal.sym(Nat,k,Y.home(s,b,i),g)))

def next_old(+e: Bool, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +v: Nat, +i: Nat, +minus: Nat, slot: {Y.home(s,b,n) == k : Nat},
             +tail: {Y.last(n,s,b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>}, +inside: {Nat.is_lt(i,n) == True{} : Bool}, +row: {Nat.is_lt(n,S.rows(b)) == True{} : Bool},
             +no: {Nat.is_eq(n,i) == False{} : Bool}, ok: {Next(i,n,s,b) == True{} : Bool}) ->
  {Y.names(S.cell(S.row_at(links(e,b,n,v,minus),i),0n),Y.first(1n+n,s,b,Y.home(s,b,i),1n+i)) == True{} : Bool}:
  +g = Y.home(s,b,i)
  +r = Bool.and(Bool.not(e),Nat.is_eq(v,i))
  %Equal.sym(Nat,S.cell(S.row_at(links(e,b,n,v,minus),i),0n),Bool.pick(Nat,r,n,S.cell(S.row_at(b,i),0n)),link_cell(e,Nat.is_eq(v,i),b,n,v,i,minus,{==},no,R.less(i,n,S.rows(b),inside,row))) :
    {Y.names(_,Y.either(Y.first(n,s,b,g,1n+i),Bool.and(Nat.is_lt(i,n),Nat.is_eq(Y.home(s,b,n),g)),n)) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_lt(i,n),True{},inside) :
    {Y.names(Bool.pick(Nat,r,n,S.cell(S.row_at(b,i),0n)),Y.either(Y.first(n,s,b,g,1n+i),Bool.and(_,Nat.is_eq(Y.home(s,b,n),g)),n)) == True{} : Bool}
  %Equal.sym(Nat,Y.home(s,b,n),k,slot) :
    {Y.names(Bool.pick(Nat,r,n,S.cell(S.row_at(b,i),0n)),Y.either(Y.first(n,s,b,g,1n+i),Nat.is_eq(_,g),n)) == True{} : Bool}
  next_cells(Nat.is_eq(k,g),r,n,S.cell(S.row_at(b,i),0n),Y.first(n,s,b,g,1n+i),ok,changed(Nat.is_eq(k,g),e,n,s,b,k,v,i,{==},tail,inside))

def flipped(n: Nat, i: Nat, no: {Nat.is_eq(n,i) == False{} : Bool}) -> {Nat.is_eq(i,n) == False{} : Bool}:
  match n i:
    case 0n 0n: no
    case 0n 1n+k: {==}
    case 1n+j 0n: {==}
    case 1n+j 1n+k: flipped(j,k,no)

def next_row(same: Bool, +e: Bool, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +v: Nat, +i: Nat, +minus: Nat, +is_same: {Nat.is_eq(n,i) == same : Bool}, +slot: {Y.home(s,b,n) == k : Nat},
              +tail: {Y.last(n,s,b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>}, +inside: {Nat.is_lt(i,1n+n) == True{} : Bool}, +row: {Nat.is_lt(n,S.rows(b)) == True{} : Bool},
              +none: {Z.high(63n,minus) == True{} : Bool}, +ok: {Y.nexts(n,n,s,b) == True{} : Bool}) ->
  {Y.names(S.cell(S.row_at(links(e,b,n,v,minus),i),0n),Y.first(1n+n,s,b,Y.home(s,b,i),1n+i)) == True{} : Bool}:
  match same:
    case True{}:
      %C.index(n,i,is_same) : {Y.names(S.cell(S.row_at(links(e,b,n,v,minus),_),0n),Y.first(1n+n,s,b,Y.home(s,b,_),1n+_)) == True{} : Bool}
      %Equal.sym(Nat,S.cell(S.row_at(links(e,b,n,v,minus),n),0n),minus,new_cell(e,b,n,v,minus,row,%tail : {under(_,n) == True{} : Bool} last_under(n,s,b,k))) :
        {Y.names(_,Y.first(1n+n,s,b,Y.home(s,b,n),1n+n)) == True{} : Bool}
      next_new(n,s,b,Y.home(s,b,n),minus,none)
    case False{}:
      +less = C.lt(i,n,inside,flipped(n,i,is_same))
      next_old(e,n,s,b,k,v,i,minus,slot,tail,less,row,is_same,next_in(n,i,n,s,b,ok,less))

def next_step(+e: Bool, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +v: Nat, +i: Nat, +minus: Nat, +slot: {Y.home(s,b,n) == k : Nat},
              +tail: {Y.last(n,s,b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>}, +inside: {Nat.is_lt(i,1n+n) == True{} : Bool}, +row: {Nat.is_lt(n,S.rows(b)) == True{} : Bool},
              +none: {Z.high(63n,minus) == True{} : Bool}, +ok: {Y.nexts(n,n,s,b) == True{} : Bool}) ->
  {Next(i,1n+n,s,links(e,b,n,v,minus)) == True{} : Bool}:
  +z = links(e,b,n,v,minus)
  %Equal.sym(Nat,Y.home(s,z,i),Y.home(s,b,i),home_same(e,s,b,i,n,v,minus)) : {Y.names(S.cell(S.row_at(z,i),0n),Y.first(1n+n,s,z,_,1n+i)) == True{} : Bool}
  %Equal.sym(Maybe<&2,Nat>,Y.first(1n+n,s,z,Y.home(s,b,i),1n+i),Y.first(1n+n,s,b,Y.home(s,b,i),1n+i),first_same(e,1n+n,s,b,Y.home(s,b,i),1n+i,n,v,minus)) :
    {Y.names(S.cell(S.row_at(z,i),0n),_) == True{} : Bool}
  next_row(Nat.is_eq(n,i),e,n,s,b,k,v,i,minus,{==},slot,tail,inside,row,none,ok)

def nexts_step(m: Nat, +e: Bool, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +v: Nat, +minus: Nat, +slot: {Y.home(s,b,n) == k : Nat},
               +tail: {Y.last(n,s,b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>}, +fits: {Nat.is_lt(m,2n+n) == True{} : Bool}, +row: {Nat.is_lt(n,S.rows(b)) == True{} : Bool},
               +none: {Z.high(63n,minus) == True{} : Bool}, +ok: {Y.nexts(n,n,s,b) == True{} : Bool}) ->
  {Y.nexts(m,1n+n,s,links(e,b,n,v,minus)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+ +i: R.both(Next(i,1n+n,s,links(e,b,n,v,minus)),Y.nexts(i,1n+n,s,links(e,b,n,v,minus)),
      next_step(e,n,s,b,k,v,i,minus,slot,tail,fits,row,none,ok),nexts_step(i,e,n,s,b,k,v,minus,slot,tail,R.later(i,1n+n,fits),row,none,ok))

def ends_step(m: Nat, +e: Bool, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +v: Nat, +minus: Nat, +slot: {Y.home(S.rows(a),b,n) == k : Nat},
              +inside: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}, +tail: {Y.last(n,S.rows(a),b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>},
              +fits: {Nat.is_lt(m,1n+S.rows(a)) == True{} : Bool}, +ok: {Y.ends(S.rows(a),n,a,b) == True{} : Bool}) ->
  {Y.ends(m,1n+n,buckets(e,a,k,n),links(e,b,n,v,minus)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+ +j: R.both(Ends(j,1n+n,buckets(e,a,k,n),links(e,b,n,v,minus)),Y.ends(j,1n+n,buckets(e,a,k,n),links(e,b,n,v,minus)),
      end_step(e,a,b,n,k,j,v,minus,slot,inside,tail,end_in(S.rows(a),j,n,a,b,ok,fits)),ends_step(j,e,a,b,n,k,v,minus,slot,inside,tail,R.later(j,S.rows(a),fits),ok))

def split(e: Bool, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +k: Nat, +n: Nat, +v: Nat, +minus: Nat) ->
  {Y.Index{buckets(e,a,k,n),links(e,b,n,v,minus)} == Bool.pick(Y.Index,e,
     Y.Index{S.replaced(S.replaced(a,k,0n,n),k,1n,n),S.replaced(b,n,0n,minus)},
     Y.Index{S.replaced(a,k,1n,n),S.replaced(S.replaced(b,n,0n,minus),v,0n,n)}) : Y.Index}:
  match e:
    case True{}: {==}
    case False{}: {==}

# The width stays a name, so that no proof computes with the numeral.
def ones(b: List<&2,List<&2,Nat>>, +w: Nat, +n: Nat, inside: {Nat.is_lt(n,S.rows(b)) == True{} : Bool}, high: {Z.high(63n,Z.mask(w)) == True{} : Bool}) ->
  {Z.high(63n,S.ones_in(b,w)) == True{} : Bool}:
  match b:
    case Nil{}: L.conflict({Z.high(63n,S.ones_in([],w)) == True{} : Bool},R.nothing(n,inside))
    case row <> rest: high

def missing(+b: List<&2,List<&2,Nat>>, +n: Nat, inside: {Nat.is_lt(n,S.rows(b)) == True{} : Bool}) -> {Z.high(63n,S.all_ones(b)) == True{} : Bool}:
  ones(b,64n,n,inside,G.highest(63n))

# Putting row n into its bucket extends the chains from n to n+1 rows.
def put(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +ok: {Y.chained(a,b,n) == True{} : Bool}, +inside: {Nat.is_lt(O.bucket(a,b,n),S.rows(a)) == True{} : Bool},
        +row: {Nat.is_lt(n,S.rows(b)) == True{} : Bool}, +few: {Z.high(63n,n) == False{} : Bool}) ->
  {Y.chained_in(Y.put(a,b,n),1n+n) == True{} : Bool}:
  +s = S.rows(a)
  +k = O.bucket(a,b,n)
  +v = S.cell(S.row_at(a,k),1n)
  +e = Cmp.is_lt(Z.compare(v,0n))
  +minus = S.all_ones(b)
  +heads = R.left(Y.ends(s,n,a,b),Y.nexts(n,n,s,b),ok)
  +more = R.right(Y.ends(s,n,a,b),Y.nexts(n,n,s,b),ok)
  +tail : {Y.last(n,s,b,k) == Bool.pick(Maybe<&2,Nat>,e,None{},Some{v}) : Maybe<&2,Nat>} =
    emptiness(Y.last(n,s,b,k),v,n,R.right(Y.names(S.cell(S.row_at(a,k),0n),Y.first(n,s,b,k,0n)),Y.names(v,Y.last(n,s,b,k)),end_in(s,k,n,a,b,heads,inside)),last_under(n,s,b,k),few)
  %split(e,a,b,k,n,v,minus) : {Y.chained_in(_,1n+n) == True{} : Bool}
  %Equal.sym(Nat,S.rows(buckets(e,a,k,n)),s,size(e,a,k,n)) :
    {Bool.and(Y.ends(_,1n+n,buckets(e,a,k,n),links(e,b,n,v,minus)),Y.nexts(1n+n,1n+n,_,links(e,b,n,v,minus))) == True{} : Bool}
  R.both(Y.ends(s,1n+n,buckets(e,a,k,n),links(e,b,n,v,minus)),Y.nexts(1n+n,1n+n,s,links(e,b,n,v,minus)),
    ends_step(s,e,a,b,n,k,v,minus,{==},inside,tail,E.last(s),heads),nexts_step(1n+n,e,n,s,b,k,v,minus,{==},tail,E.last(1n+n),row,missing(b,n,row),more))

# A new link at the end changes none of the chains.
def row_long(b: List<&2,List<&2,Nat>>, i: Nat, +cells: List<&2,S.Cell>, inside: {Nat.is_lt(i,S.rows(b)) == True{} : Bool}) ->
  {S.row_at(S.extend_cells(b,cells),i) == S.row_at(b,i) : List<&2,Nat>}:
  match b i:
    case Nil{} +n: L.conflict({S.row_at(S.extend_cells([],cells),n) == [] : List<&2,Nat>},R.nothing(n,inside))
    case row <> rest 0n: {==}
    case row <> rest 1n+n: row_long(rest,n,cells,inside)

def home_long(+s: Nat, +b: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat, inside: {Nat.is_lt(i,S.rows(b)) == True{} : Bool}) -> {Y.home(s,Y.linked(b,h),i) == Y.home(s,b,i) : Nat}:
  %Equal.sym(List<&2,Nat>,S.row_at(Y.linked(b,h),i),S.row_at(b,i),row_long(b,i,[S.Ones{64n},S.Scalar{h}],inside)) :
    {B.masked(64n,S.cell(_,1n),S.difference(64n,s,1n)) == Y.home(s,b,i) : Nat}
  {==}

def first_long(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +i: Nat, +h: Nat, +fits: {Nat.is_lt(n,1n+S.rows(b)) == True{} : Bool}) ->
  {Y.first(n,s,Y.linked(b,h),k,i) == Y.first(n,s,b,k,i) : Maybe<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Nat,Y.home(s,Y.linked(b,h),j),Y.home(s,b,j),home_long(s,b,j,h,fits)) :
        {Y.either(Y.first(j,s,Y.linked(b,h),k,i),Bool.and(Nat.is_lt(i,1n+j),Nat.is_eq(_,k)),j) == Y.first(1n+j,s,b,k,i) : Maybe<&2,Nat>}
      %Equal.sym(Maybe<&2,Nat>,Y.first(j,s,Y.linked(b,h),k,i),Y.first(j,s,b,k,i),first_long(j,s,b,k,i,h,R.later(j,S.rows(b),fits))) :
        {Y.either(_,Bool.and(Nat.is_lt(i,1n+j),Nat.is_eq(Y.home(s,b,j),k)),j) == Y.first(1n+j,s,b,k,i) : Maybe<&2,Nat>}
      {==}

def last_long(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +h: Nat, +fits: {Nat.is_lt(n,1n+S.rows(b)) == True{} : Bool}) ->
  {Y.last(n,s,Y.linked(b,h),k) == Y.last(n,s,b,k) : Maybe<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Nat,Y.home(s,Y.linked(b,h),j),Y.home(s,b,j),home_long(s,b,j,h,fits)) :
        {Bool.pick(Maybe<&2,Nat>,Nat.is_eq(_,k),Some{j},Y.last(j,s,Y.linked(b,h),k)) == Y.last(1n+j,s,b,k) : Maybe<&2,Nat>}
      %Equal.sym(Maybe<&2,Nat>,Y.last(j,s,Y.linked(b,h),k),Y.last(j,s,b,k),last_long(j,s,b,k,h,R.later(j,S.rows(b),fits))) :
        {Bool.pick(Maybe<&2,Nat>,Nat.is_eq(Y.home(s,b,j),k),Some{j},_) == Y.last(1n+j,s,b,k) : Maybe<&2,Nat>}
      {==}

def ends_long(m: Nat, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +h: Nat, +fits: {Nat.is_lt(n,1n+S.rows(b)) == True{} : Bool}) ->
  {Y.ends(m,n,a,Y.linked(b,h)) == Y.ends(m,n,a,b) : Bool}:
  match m:
    case 0n: {==}
    case 1n+ +k:
      +z = Y.linked(b,h)
      %Equal.sym(Bool,Y.ends(k,n,a,z),Y.ends(k,n,a,b),ends_long(k,n,a,b,h,fits)) : {Bool.and(Ends(k,n,a,z),_) == Y.ends(1n+k,n,a,b) : Bool}
      %Equal.sym(Maybe<&2,Nat>,Y.first(n,S.rows(a),z,k,0n),Y.first(n,S.rows(a),b,k,0n),first_long(n,S.rows(a),b,k,0n,h,fits)) :
        {Bool.and(Bool.and(Y.names(S.cell(S.row_at(a,k),0n),_),Y.names(S.cell(S.row_at(a,k),1n),Y.last(n,S.rows(a),z,k))),Y.ends(k,n,a,b)) == Y.ends(1n+k,n,a,b) : Bool}
      %Equal.sym(Maybe<&2,Nat>,Y.last(n,S.rows(a),z,k),Y.last(n,S.rows(a),b,k),last_long(n,S.rows(a),b,k,h,fits)) :
        {Bool.and(Bool.and(Y.names(S.cell(S.row_at(a,k),0n),Y.first(n,S.rows(a),b,k,0n)),Y.names(S.cell(S.row_at(a,k),1n),_)),Y.ends(k,n,a,b)) == Y.ends(1n+k,n,a,b) : Bool}
      {==}

def nexts_long(m: Nat, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +h: Nat, +fits: {Nat.is_lt(n,1n+S.rows(b)) == True{} : Bool}, +inside: {Nat.is_lt(m,1n+S.rows(b)) == True{} : Bool}) ->
  {Y.nexts(m,n,s,Y.linked(b,h)) == Y.nexts(m,n,s,b) : Bool}:
  match m:
    case 0n: {==}
    case 1n+ +i:
      +z = Y.linked(b,h)
      %Equal.sym(Bool,Y.nexts(i,n,s,z),Y.nexts(i,n,s,b),nexts_long(i,n,s,b,h,fits,R.later(i,S.rows(b),inside))) : {Bool.and(Next(i,n,s,z),_) == Y.nexts(1n+i,n,s,b) : Bool}
      %Equal.sym(List<&2,Nat>,S.row_at(z,i),S.row_at(b,i),row_long(b,i,[S.Ones{64n},S.Scalar{h}],inside)) :
        {Bool.and(Y.names(S.cell(_,0n),Y.first(n,s,z,Y.home(s,z,i),1n+i)),Y.nexts(i,n,s,b)) == Y.nexts(1n+i,n,s,b) : Bool}
      %Equal.sym(Nat,Y.home(s,z,i),Y.home(s,b,i),home_long(s,b,i,h,inside)) :
        {Bool.and(Y.names(S.cell(S.row_at(b,i),0n),Y.first(n,s,z,_,1n+i)),Y.nexts(i,n,s,b)) == Y.nexts(1n+i,n,s,b) : Bool}
      %Equal.sym(Maybe<&2,Nat>,Y.first(n,s,z,Y.home(s,b,i),1n+i),Y.first(n,s,b,Y.home(s,b,i),1n+i),first_long(n,s,b,Y.home(s,b,i),1n+i,h,fits)) :
        {Bool.and(Y.names(S.cell(S.row_at(b,i),0n),_),Y.nexts(i,n,s,b)) == Y.nexts(1n+i,n,s,b) : Bool}
      {==}

def long(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +h: Nat, +fits: {Nat.is_lt(n,1n+S.rows(b)) == True{} : Bool}) ->
  {Y.chained(a,Y.linked(b,h),n) == Y.chained(a,b,n) : Bool}:
  %Equal.sym(Bool,Y.ends(S.rows(a),n,a,Y.linked(b,h)),Y.ends(S.rows(a),n,a,b),ends_long(S.rows(a),n,a,b,h,fits)) :
    {Bool.and(_,Y.nexts(n,n,S.rows(a),Y.linked(b,h))) == Y.chained(a,b,n) : Bool}
  %Equal.sym(Bool,Y.nexts(n,n,S.rows(a),Y.linked(b,h)),Y.nexts(n,n,S.rows(a),b),nexts_long(n,n,S.rows(a),b,h,fits,fits)) :
    {Bool.and(Y.ends(S.rows(a),n,a,b),_) == Y.chained(a,b,n) : Bool}
  {==}
