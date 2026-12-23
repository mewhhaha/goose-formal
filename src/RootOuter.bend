import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Model.bend as Model
import ./RootKeys.bend as K
import ./RootLists.bend as L
import ./RootStore.bend as R
import ./RootTree.bend as T
import ./RootCopy.bend as Copy
import ./RootPath.bend as P
import ./RootShare.bend as Share
import ./RootRules.bend as Rules
import ./RootPlain.bend as Plain
import ./RootGuard.bend as Guard

def scope(+owner: S.Value, +a: S.Value, +b: S.Value, +from: S.Value, +own: S.Value) -> G.Env:
  G.Bind{12n,from,G.Bind{7n,own,G.Bind{6n,from,G.Bind{2n,b,G.Bind{1n,a,G.Bind{0n,owner,G.EmptyEnv{}}}}}}}

# The conditional index update and the walk, as the function has them or
# with the conditions of their calls in place.
def call(checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +from: S.Value) -> S.Value:
  match checked:
    case False{}: Model.fn64921(L.receiver(rows,xs,ys),S.word(i),from)
    case True{}: S.seq(from,Rules.guarded(Rules.index_rule(L.receiver(rows,xs,ys),i,from),Rules.body(L.receiver(rows,xs,ys),i,S.cast32(S.Exact{},from))))

def walk(checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: S.Value, +from: S.Value, +own: S.Value) -> S.Value:
  match checked:
    case False{}: Model.relay1959_6(1n+S.rows(rows),L.receiver(rows,xs,ys),S.word(i),b,from,own,from)
    case True{}: G.execute(Guard.rounds(1n+S.rows(rows)),scope(L.receiver(rows,xs,ys),S.word(i),b,from,own),S.Exact{})

# The function for heads that have been read.
def around(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: S.Value, +from: S.Value, +own: S.Value) -> S.Value:
  T.frame(L.receiver(rows,xs,ys),S.word(i),b,from,own,S.choose(S.binary(S.SignedLt{},S.Exact{},own,S.word(0n)),call(checked,rows,xs,ys,i,from),
    S.seq(from,walk(checked,rows,xs,ys,i,b,from,own))))

def opened(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) ->
  {Model.run(rows,xs,ys,p,q) == around(False{},rows,xs,ys,B.low(64n,p),S.word(B.low(64n,q)),R.reads(xs,ys,B.low(64n,q)),R.reads(xs,ys,B.low(64n,p))) : S.Value}:
  {==}

def fresh(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {Model.fn64921(L.receiver(rows,xs,ys),S.word(i),S.word(x)) == R.index(L.receiver(rows,xs,ys),i,S.cast32(S.Exact{},S.word(x))) : S.Value}:
  {==}

# An empty destination.
def unlisted(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: S.Value, +x: Nat) ->
  {around(checked,rows,xs,ys,i,b,S.word(x),S.boundary(True{},0n)) == S.choose(S.bit(Cmp.is_lt(Z.compare(x,0n))),L.receiver(rows,xs,ys),
     S.choose(S.bit(S.negative_equal(0n,x)),L.receiver(rows,xs,ys),call(checked,rows,xs,ys,i,S.word(x)))) : S.Value}:
  {==}

def words(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: S.Value, +x: Nat, +y: Nat) ->
  {around(checked,rows,xs,ys,i,b,S.word(x),S.word(y)) == S.choose(S.bit(Cmp.is_lt(Z.compare(x,0n))),L.receiver(rows,xs,ys),S.choose(S.bit(Nat.is_eq(y,x)),L.receiver(rows,xs,ys),
     S.choose(S.bit(Cmp.is_lt(Z.compare(y,0n))),call(checked,rows,xs,ys,i,S.word(x)),walk(checked,rows,xs,ys,i,b,S.word(x),S.word(y))))) : S.Value}:
  {==}

def silent(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: S.Value, +own: S.Value) -> {around(checked,rows,xs,ys,i,b,S.boundary(True{},0n),own) == L.receiver(rows,xs,ys) : S.Value}:
  {==}

# A head that names a row is not the word -1.
def followed(+k: Nat, +x: Nat, low: {Z.high(k,x) == False{} : Bool}) -> {Z.high(1n+k,1n+x) == False{} : Bool}:
  P.smaller(x,1n+k,1n+x,%Equal.sym(Nat,Nat.add(x,1n+x),1n+Nat.add(x,x),A.right_succ(x,x)) : {Z.high(1n+k,_) == False{} : Bool} P.twofold(k,x,low))

def unmarked(+x: Nat, low: {Z.high(63n,x) == False{} : Bool}) -> {S.negative_equal(0n,x) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(64n,1n+x),False{},followed(63n,x,low)) : {Bool.and(_,Bool.not(Z.high(64n,x))) == False{} : Bool}
    {==}

def upward(+high: Bool, +x: Nat, on: {Cmp.is_lt(Z.order(high,False{},x,0n)) == False{} : Bool}) -> {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},on)))

# A shared head is stored without a new row.
def stored(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +same: R.Index(i,j), +lo: R.Low(i,j), fit: {K.fit(x) == True{} : Bool},
          side: R.Selection(xs,ys,i,S.rows(rows))) ->
  {Model.fn64921(L.receiver(rows,xs,ys),S.word(i),S.word(x)) == R.prepended(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,x)) : S.Value}:
  Equal.trans(S.Value,Model.fn64921(L.receiver(rows,xs,ys),S.word(i),S.word(x)),R.index(L.receiver(rows,xs,ys),i,S.cast32(S.Exact{},S.word(x))),
    R.prepended(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,x)),fresh(rows,xs,ys,i,x),
    R.stored(Z.high(63n,i),rows,xs,ys,i,j,S.rows(rows),B.low(32n,x),x,{==},on => R.lower(Z.high(63n,i),Z.high(63n,j),lo,on),
      R.recall(xs,ys,i,j,S.rows(rows),same,lo,side),fit,{==}))

def taken(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +same: R.Index(i,j), +lo: R.Low(i,j), +fit: {K.fit(x) == True{} : Bool},
          +side: R.Selection(xs,ys,i,S.rows(rows))) ->
  {call(checked,rows,xs,ys,i,S.word(x)) == R.prepended(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,x)) : S.Value}:
  match checked:
    case False{}: stored(rows,xs,ys,i,j,x,same,lo,fit,side)
    case True{}:
      +plain = Rules.body(L.receiver(rows,xs,ys),i,S.cast32(S.Exact{},S.word(x)))
      +rule = Rules.index_rule(L.receiver(rows,xs,ys),i,S.word(x))
      Equal.trans(S.Value,Rules.guarded(rule,plain),plain,R.prepended(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,x)),
        Rules.allowed(rule,plain,Rules.fresh_rule(K.fit(x),K.entry(xs,ys,i),fit,Rules.index_side(Cmp.is_ge(Z.compare(i,0n)),xs,ys,i,S.rows(rows),side))),
        stored(rows,xs,ys,i,j,x,same,lo,fit,side))

def picked(+low: Bool, +one: S.Value, +two: S.Value, +three: S.Value, rest: {low == False{} : Bool} -> {two == three : S.Value}) ->
  {S.choose(S.bit(low),one,two) == Bool.pick(S.Value,low,one,three) : S.Value}:
  match low:
    case True{}: {==}
    case False{}: rest({==})

def split(+low: Bool, +one: S.Value, +two: S.Value, +yes: S.Value, +no: S.Value, a: {one == yes : S.Value}, b: {two == no : S.Value}) ->
  {S.choose(S.bit(low),one,two) == Bool.pick(S.Value,low,yes,no) : S.Value}:
  match low:
    case True{}: a
    case False{}: b

def skipped(+marked: Bool, +one: S.Value, +two: S.Value, +goal: S.Value, off: {marked == False{} : Bool}, rest: {two == goal : S.Value}) ->
  {S.choose(S.bit(marked),one,two) == goal : S.Value}:
  %Equal.sym(Bool,marked,False{},off) : {S.choose(S.bit(_),one,two) == goal : S.Value}
    rest

def reached(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: S.Value, +x: Nat, own: S.Atom, +same: R.Index(i,j), +lo: R.Low(i,j),
            +fit: {K.fit(x) == True{} : Bool}, +side: R.Selection(xs,ys,i,S.rows(rows)), valid: R.Valid(own,S.rows(rows)),
            walked: @+y:Nat -> {walk(checked,rows,xs,ys,i,b,S.word(x),S.word(y)) == Share.copies(1n+S.rows(rows),Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),x,y) : S.Value}) ->
  {around(checked,rows,xs,ys,i,b,S.word(x),S.Good{own}) ==
   Bool.pick(S.Value,Cmp.is_lt(Z.compare(x,0n)),L.receiver(rows,xs,ys),Share.over(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),x,own)) : S.Value}:
  match own:
    case S.Limit{True{},0n}:
      +owner = L.receiver(rows,xs,ys)
      +low = Cmp.is_lt(Z.compare(x,0n))
      +put = R.prepended(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,x))
      +step = call(checked,rows,xs,ys,i,S.word(x))
      Equal.trans(S.Value,around(checked,rows,xs,ys,i,b,S.word(x),S.boundary(True{},0n)),S.choose(S.bit(low),owner,S.choose(S.bit(S.negative_equal(0n,x)),owner,step)),
        Bool.pick(S.Value,low,owner,put),unlisted(checked,rows,xs,ys,i,b,x),
        picked(low,owner,S.choose(S.bit(S.negative_equal(0n,x)),owner,step),put,on => skipped(S.negative_equal(0n,x),owner,step,put,
          unmarked(x,upward(Z.high(63n,x),x,on)),taken(checked,rows,xs,ys,i,j,x,same,lo,fit,side))))
    case S.Word{+y}:
      +owner = L.receiver(rows,xs,ys)
      +low = Cmp.is_lt(Z.compare(x,0n))
      +put = R.prepended(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,x))
      +step = call(checked,rows,xs,ys,i,S.word(x))
      +run = walk(checked,rows,xs,ys,i,b,S.word(x),S.word(y))
      +copy = Share.copies(1n+S.rows(rows),Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),x,y)
      +rest = S.choose(S.bit(Cmp.is_lt(Z.compare(y,0n))),step,run)
      Equal.trans(S.Value,around(checked,rows,xs,ys,i,b,S.word(x),S.word(y)),S.choose(S.bit(low),owner,S.choose(S.bit(Nat.is_eq(y,x)),owner,rest)),
        Bool.pick(S.Value,low,owner,Share.over(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),x,S.Word{y})),words(checked,rows,xs,ys,i,b,x,y),
        split(low,owner,S.choose(S.bit(Nat.is_eq(y,x)),owner,rest),owner,Share.over(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),x,S.Word{y}),{==},
          split(Nat.is_eq(y,x),owner,rest,owner,Bool.pick(S.Value,Cmp.is_lt(Z.compare(y,0n)),put,copy),{==},
            split(Cmp.is_lt(Z.compare(y,0n)),step,run,put,copy,taken(checked,rows,xs,ys,i,j,x,same,lo,fit,side),walked(y)))))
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

# Every head pair.
def held(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +inside: {S.prior(x,S.rows(rows)) == True{} : Bool}, +low: {Z.high(30n,S.rows(rows)) == False{} : Bool},
         +sorted: P.Sorted(rows), one: {S.short_column(rows,1n) == True{} : Bool}, two: {S.short_column(rows,2n) == True{} : Bool},
         side: R.Selection(xs,ys,i,S.rows(rows))) -> Share.Held(1n+S.rows(rows),rows,xs,ys,i,x):
  (P.started(rows,x,sorted,inside,one,two),P.doubled(S.rows(rows),low),sorted,side)

def walks(checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: S.Value, +x: Nat, +y: Nat, same: R.Index(i,j), lo: R.Low(i,j), fit: {K.fit(i) == True{} : Bool},
          held: Share.Held(1n+S.rows(rows),rows,xs,ys,i,x)) ->
  {walk(checked,rows,xs,ys,i,b,S.word(x),S.word(y)) == Share.copies(1n+S.rows(rows),Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),x,y) : S.Value}:
  match checked:
    case False{}: Plain.walk(1n+S.rows(rows),rows,xs,ys,i,j,b,S.word(x),y,x,same,lo,fit,held)
    case True{}: Guard.walk(1n+S.rows(rows),scope(L.receiver(rows,xs,ys),S.word(i),b,S.word(x),S.word(y)),rows,xs,ys,i,j,y,x,{==},same,lo,fit,held)

def copied(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: S.Value, from: S.Atom, +own: S.Atom, +same: R.Index(i,j), +lo: R.Low(i,j), +fit: {K.fit(i) == True{} : Bool},
           +low: {Z.high(30n,S.rows(rows)) == False{} : Bool}, +sorted: P.Sorted(rows),
           +one: {S.short_column(rows,1n) == True{} : Bool}, +two: {S.short_column(rows,2n) == True{} : Bool},
           +side: R.Selection(xs,ys,i,S.rows(rows)), valid: R.Valid(from,S.rows(rows)), other: R.Valid(own,S.rows(rows))) ->
  {around(checked,rows,xs,ys,i,b,S.Good{from},S.Good{own}) == Share.result(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),from,own) : S.Value}:
  match from:
    case S.Limit{True{},0n}: silent(checked,rows,xs,ys,i,b,S.Good{own})
    case S.Word{+x}:
      (fits,+inside) = valid
      reached(checked,rows,xs,ys,i,j,b,x,own,same,lo,fits,side,other,
        +y => walks(checked,rows,xs,ys,i,j,b,x,y,same,lo,fit,held(rows,xs,ys,i,x,inside,low,sorted,one,two,side)))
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

# The two halves of the entry condition are truth values or faults, so
# an accepted conjunction accepts both.
def Settled(+v: S.Value) -> Data:
  {S.choose(v,S.bit(True{}),S.bit(False{})) == v : S.Value}

def certain(+a: Bool, +b: Bool) -> Settled(R.and(S.bit(a),S.bit(b))):
  match a b:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def faulty(+a: Bool) -> Settled(R.and(S.bit(a),S.Fault{})):
  match a:
    case True{}: {==}
    case False{}: {==}

def tested(+a: Bool, +fit: Bool, +less: Bool, +small: Bool) -> Settled(R.and(S.bit(a),R.and(S.bit(fit),R.or(S.bit(less),S.bit(small))))):
  match a fit less small:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} True{} _: {==}
    case True{} True{} False{} True{}: {==}
    case True{} True{} False{} False{}: {==}

def verdict(+long: Bool, +next: S.Value, +past: Bool, +x: S.Value, +n: Nat) -> S.Value:
  S.choose(S.bit(long),R.and(K.limited(next),R.or(S.bit(past),R.and(R.fits(x),R.or(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.binary(S.Lt{},S.Exact{},x,S.word(n)))))),S.bit(False{}))

def known(+long: Bool, +safe: Bool, +t: Nat, +past: Bool, +inside: Bool, +v: Nat, +n: Nat) ->
  Settled(verdict(long,S.checked(safe,t),past,S.widen32(S.within(inside,S.word(v))),n)):
  match long safe past inside:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} True{} _: certain(Bool.not(Z.high(32n,t)),True{})
    case True{} True{} False{} False{}: faulty(Bool.not(Z.high(32n,t)))
    case True{} True{} False{} True{}:
      +x = B.extend(31n,32n,v)
      tested(Bool.not(Z.high(32n,t)),K.fit(x),Cmp.is_lt(Z.compare(x,0n)),Nat.is_lt(x,n))

def nodes(+zs: List<&2,List<&2,Nat>>, +n: Nat, +i: Nat) -> Settled(R.side(zs,n,S.word(i))):
  known(Cmp.is_ge(Z.compare(S.rows(zs),0n)),K.safe(i),S.sum(64n,i,1n),Cmp.is_ge(Z.compare(i,S.rows(zs))),Nat.is_lt(i,S.rows(zs)),S.cell(S.row_at(zs,i),0n),n)

def missed(+long: Bool) -> Settled(S.choose(S.bit(long),S.Fault{},S.bit(False{}))):
  match long:
    case True{}: {==}
    case False{}: {==}

def symbol(+zs: List<&2,List<&2,Nat>>, +n: Nat, +two: Bool, +j: Nat) -> Settled(R.side(zs,n,S.checked(two,j))):
  match two:
    case False{}: missed(Cmp.is_ge(Z.compare(S.rows(zs),0n)))
    case True{}: nodes(zs,n,j)

def symbols(+zs: List<&2,List<&2,Nat>>, +n: Nat, +one: Bool, +a: Nat) -> Settled(R.side(zs,n,K.step(S.checked(one,a)))):
  match one:
    case False{}: missed(Cmp.is_ge(Z.compare(S.rows(zs),0n)))
    case True{}: symbol(zs,n,S.safe(S.Minus{},63n,a,1n),S.difference(64n,a,1n))

def chosen(+up: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat) -> Settled(S.choose(S.bit(up),R.side(xs,n,S.word(i)),R.side(ys,n,K.decoded(i)))):
  match up:
    case True{}: nodes(xs,n,i)
    case False{}: symbols(ys,n,S.safe(S.Minus{},63n,0n,i),S.difference(64n,0n,i))

def faults(v: S.Value) -> Bool:
  match v:
    case S.Fault{}: True{}
    case S.Good{_}: False{}

def one(+a: S.Value, +b: S.Value, known: Settled(a), ok: {R.and(a,b) == S.bit(True{}) : S.Value}) -> {a == S.bit(True{}) : S.Value}:
  match a:
    case S.Good{S.Bit{True{}}}: {==}
    case S.Good{S.Bit{False{}}}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},E.conflict(K.holds(False{},ok)))
    case S.Fault{}: Empty.absurd({S.Fault{} == S.bit(True{}) : S.Value},K.refuse(True{},ok))
    case S.Good{S.Word{+x}}: Empty.absurd({S.Good{S.Word{x}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Limit{+x,+y}}: Empty.absurd({S.Good{S.Limit{x,y}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Power{+x}}: Empty.absurd({S.Good{S.Power{x}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Flags{+x}}: Empty.absurd({S.Good{S.Flags{x}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Int{+x,+y}}: Empty.absurd({S.Good{S.Int{x,y}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Float{+x,+y}}: Empty.absurd({S.Good{S.Float{x,y}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.View{+x,+y,+z}}: Empty.absurd({S.Good{S.View{x,y,z}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Pair{+x,+y}}: Empty.absurd({S.Good{S.Pair{x,y}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Buffer{+x,+y}}: Empty.absurd({S.Good{S.Buffer{x,y}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Table{+x}}: Empty.absurd({S.Good{S.Table{x}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Row{+x}}: Empty.absurd({S.Good{S.Row{x}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.PendingRow{+x}}: Empty.absurd({S.Good{S.PendingRow{x}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.EmptyRecord{}}: Empty.absurd({S.Good{S.EmptyRecord{}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))
    case S.Good{S.Field{+x,+y,+z}}: Empty.absurd({S.Good{S.Field{x,y,z}} == S.bit(True{}) : S.Value},E.conflict(Equal.sym(Bool,True{},False{},%known : {True{} == faults(_) : Bool} {==})))

def whole(+b: S.Value, ok: {R.and(S.bit(True{}),b) == S.bit(True{}) : S.Value}) -> {b == S.bit(True{}) : S.Value}:
  ok

def two(+a: S.Value, +b: S.Value, yes: {a == S.bit(True{}) : S.Value}, ok: {R.and(a,b) == S.bit(True{}) : S.Value}) -> {b == S.bit(True{}) : S.Value}:
  whole(b,%yes : {R.and(_,b) == S.bit(True{}) : S.Value} ok)

def side(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),R.side(xs,n,S.word(i)),R.side(ys,n,K.decoded(i)))

def entry(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) -> S.Value:
  +n = S.rows(rows)
  R.both(K.fit(a),R.both(Bool.not(Z.high(30n,n)),R.both(S.descending(rows,0n,3n,True{}),R.both(S.short_column(rows,1n),R.both(S.short_column(rows,2n),
    R.and(side(xs,ys,a,n),side(xs,ys,b,n)))))))

def finished(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, +b: Nat, +j: Nat, +same: R.Index(a,i), +lo: R.Low(a,i), +other: R.Index(b,j), +low: R.Low(b,j),
             fit: {K.fit(a) == True{} : Bool}, few: {Bool.not(Z.high(30n,S.rows(rows))) == True{} : Bool}, +sorted: P.Sorted(rows),
             +first: {S.short_column(rows,1n) == True{} : Bool}, +second: {S.short_column(rows,2n) == True{} : Bool}, +sides: {R.and(side(xs,ys,a,S.rows(rows)),side(xs,ys,b,S.rows(rows))) == S.bit(True{}) : S.Value}) ->
  {around(checked,rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a)) ==
   Share.result(Z.high(63n,a),rows,xs,ys,a,i,B.low(32n,a),R.head(Z.high(63n,b),xs,ys,b,j),R.head(Z.high(63n,a),xs,ys,a,i)) : S.Value}:
  +n = S.rows(rows)
  +here : R.Selection(xs,ys,a,n) = one(side(xs,ys,a,n),side(xs,ys,b,n),chosen(Cmp.is_ge(Z.compare(a,0n)),xs,ys,a,n),sides)
  +there : R.Selection(xs,ys,b,n) = two(side(xs,ys,a,n),side(xs,ys,b,n),here,sides)
  +from = R.head(Z.high(63n,b),xs,ys,b,j)
  +own = R.head(Z.high(63n,a),xs,ys,a,i)
  +goal = Share.result(Z.high(63n,a),rows,xs,ys,a,i,B.low(32n,a),from,own)
  %Equal.sym(S.Value,R.reads(xs,ys,b),S.Good{from},R.fetched(Z.high(63n,b),xs,ys,b,j,n,{==},on => R.lower(Z.high(63n,b),Z.high(63n,j),low,on),R.recall(xs,ys,b,j,n,other,low,there))) :
    {around(checked,rows,xs,ys,a,S.word(b),_,R.reads(xs,ys,a)) == goal : S.Value}
  %Equal.sym(S.Value,R.reads(xs,ys,a),S.Good{own},R.fetched(Z.high(63n,a),xs,ys,a,i,n,{==},on => R.lower(Z.high(63n,a),Z.high(63n,i),lo,on),R.recall(xs,ys,a,i,n,same,lo,here))) :
    {around(checked,rows,xs,ys,a,S.word(b),S.Good{from},_) == goal : S.Value}
    copied(checked,rows,xs,ys,a,i,S.word(b),from,own,same,lo,fit,K.opened(Z.high(30n,n),few),sorted,first,second,here,
      R.sound(Z.high(63n,b),xs,ys,b,j,n,R.recall(xs,ys,b,j,n,other,low,there)),R.sound(Z.high(63n,a),xs,ys,a,i,n,R.recall(xs,ys,a,i,n,same,lo,here)))

def parts(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, +b: Nat, +j: Nat, +same: R.Index(a,i), +lo: R.Low(a,i), +other: R.Index(b,j), +low: R.Low(b,j),
          facts: R.Conjuncts(K.fit(a),Bool.not(Z.high(30n,S.rows(rows))),S.descending(rows,0n,3n,True{}),S.short_column(rows,1n),S.short_column(rows,2n),
            R.and(side(xs,ys,a,S.rows(rows)),side(xs,ys,b,S.rows(rows))))) ->
  {around(checked,rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a)) ==
   Share.result(Z.high(63n,a),rows,xs,ys,a,i,B.low(32n,a),R.head(Z.high(63n,b),xs,ys,b,j),R.head(Z.high(63n,a),xs,ys,a,i)) : S.Value}:
  (fit,few,sorted,first,second,sides) = facts
  finished(checked,rows,xs,ys,a,i,b,j,same,lo,other,low,fit,few,sorted,first,second,sides)

def condition(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) ->
  {G.eval(Req.entry(),C.inputs(rows,xs,ys,p,q),S.Exact{}) == entry(rows,xs,ys,B.low(64n,p),B.low(64n,q)) : S.Value}:
  {==}

def accepted(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, +b: Nat, +j: Nat,
             first: {Z.high(63n,a) == True{} : Bool} -> {S.difference(64n,0n,a) == 1n+i : Nat}, second: {Z.high(63n,a) == True{} : Bool} -> {Z.high(63n,i) == False{} : Bool},
             third: {Z.high(63n,b) == True{} : Bool} -> {S.difference(64n,0n,b) == 1n+j : Nat}, fourth: {Z.high(63n,b) == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
             ok: {entry(rows,xs,ys,a,b) == S.bit(True{}) : S.Value}) ->
  {around(checked,rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a)) == Share.copied(rows,xs,ys,a,i,b,j) : S.Value}:
  parts(checked,rows,xs,ys,a,i,b,j,R.indexed(Z.high(63n,a),S.difference(64n,0n,a),1n+i,first),R.lowered(Z.high(63n,a),Z.high(63n,i),second),
    R.indexed(Z.high(63n,b),S.difference(64n,0n,b),1n+j,third),R.lowered(Z.high(63n,b),Z.high(63n,j),fourth),
    R.conjuncts(K.fit(a),Bool.not(Z.high(30n,S.rows(rows))),S.descending(rows,0n,3n,True{}),S.short_column(rows,1n),S.short_column(rows,2n),
      R.and(side(xs,ys,a,S.rows(rows)),side(xs,ys,b,S.rows(rows))),ok))

# The function with the conditions of all its calls.
def head(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  Rules.guarded(Rules.head_rule(i),R.reads(xs,ys,i))

def prepared(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: S.Value, +b: S.Value) ->
  {G.prepare(Guard.tree(),T.plain(T.receiver(rows,xs,ys),a,b)) == Copy.plant(Guard.tree(),Guard.rounds(1n+S.rows(rows))) : G.Expr}:
  {==}

def framed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +run: G.Expr) ->
  {G.execute(Copy.plant(Guard.tree(),run),T.plain(T.receiver(rows,xs,ys),S.word(a),S.word(b)),S.Exact{}) ==
   T.frame(L.receiver(rows,xs,ys),S.word(a),S.word(b),head(xs,ys,b),head(xs,ys,a),S.choose(S.binary(S.SignedLt{},S.Exact{},head(xs,ys,a),S.word(0n)),
     call(True{},rows,xs,ys,a,head(xs,ys,b)),S.seq(head(xs,ys,b),G.execute(run,scope(L.receiver(rows,xs,ys),S.word(a),S.word(b),head(xs,ys,b),head(xs,ys,a)),S.Exact{})))) : S.Value}:
  {==}

def evaluated(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) ->
  {G.eval(Guard.tree(),T.plain(T.receiver(rows,xs,ys),S.word(a),S.word(b)),S.Exact{}) == around(True{},rows,xs,ys,a,S.word(b),head(xs,ys,b),head(xs,ys,a)) : S.Value}:
  +env = T.plain(T.receiver(rows,xs,ys),S.word(a),S.word(b))
  +run = Guard.rounds(1n+S.rows(rows))
  %Equal.sym(G.Expr,G.prepare(Guard.tree(),env),Copy.plant(Guard.tree(),run),prepared(rows,xs,ys,S.word(a),S.word(b))) :
    {G.execute(_,env,S.Exact{}) == around(True{},rows,xs,ys,a,S.word(b),head(xs,ys,b),head(xs,ys,a)) : S.Value}
    framed(rows,xs,ys,a,b,run)

def readable(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, ok: R.Selection(xs,ys,i,n)) -> {head(xs,ys,i) == R.reads(xs,ys,i) : S.Value}:
  Rules.allowed(Rules.head_rule(i),R.reads(xs,ys,i),Rules.head_side(Cmp.is_ge(Z.compare(i,0n)),xs,ys,i,n,ok))

def checked_heads(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, one: {head(xs,ys,a) == R.reads(xs,ys,a) : S.Value}, two: {head(xs,ys,b) == R.reads(xs,ys,b) : S.Value}) ->
  {around(True{},rows,xs,ys,a,S.word(b),head(xs,ys,b),head(xs,ys,a)) == around(True{},rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a)) : S.Value}:
  +goal = around(True{},rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a))
  %Equal.sym(S.Value,head(xs,ys,a),R.reads(xs,ys,a),one) : {around(True{},rows,xs,ys,a,S.word(b),head(xs,ys,b),_) == goal : S.Value}
  %Equal.sym(S.Value,head(xs,ys,b),R.reads(xs,ys,b),two) : {around(True{},rows,xs,ys,a,S.word(b),_,R.reads(xs,ys,a)) == goal : S.Value}
    {==}

def sides(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
          facts: R.Conjuncts(K.fit(a),Bool.not(Z.high(30n,S.rows(rows))),S.descending(rows,0n,3n,True{}),S.short_column(rows,1n),S.short_column(rows,2n),
            R.and(side(xs,ys,a,S.rows(rows)),side(xs,ys,b,S.rows(rows))))) -> {R.and(side(xs,ys,a,S.rows(rows)),side(xs,ys,b,S.rows(rows))) == S.bit(True{}) : S.Value}:
  (fit,few,sorted,first,second,both) = facts
  both

def readings(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +both: {R.and(side(xs,ys,a,S.rows(rows)),side(xs,ys,b,S.rows(rows))) == S.bit(True{}) : S.Value}) ->
  {around(True{},rows,xs,ys,a,S.word(b),head(xs,ys,b),head(xs,ys,a)) == around(True{},rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a)) : S.Value}:
  +n = S.rows(rows)
  +here : R.Selection(xs,ys,a,n) = one(side(xs,ys,a,n),side(xs,ys,b,n),chosen(Cmp.is_ge(Z.compare(a,0n)),xs,ys,a,n),both)
  checked_heads(rows,xs,ys,a,b,readable(xs,ys,a,n,here),readable(xs,ys,b,n,two(side(xs,ys,a,n),side(xs,ys,b,n),here,both)))

def entered(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, ok: {entry(rows,xs,ys,a,b) == S.bit(True{}) : S.Value}) ->
  {G.eval(Guard.tree(),T.plain(T.receiver(rows,xs,ys),S.word(a),S.word(b)),S.Exact{}) == around(True{},rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a)) : S.Value}:
  +n = S.rows(rows)
  Equal.trans(S.Value,G.eval(Guard.tree(),T.plain(T.receiver(rows,xs,ys),S.word(a),S.word(b)),S.Exact{}),around(True{},rows,xs,ys,a,S.word(b),head(xs,ys,b),head(xs,ys,a)),
    around(True{},rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a)),evaluated(rows,xs,ys,a,b),
    readings(rows,xs,ys,a,b,sides(rows,xs,ys,a,b,R.conjuncts(K.fit(a),Bool.not(Z.high(30n,n)),S.descending(rows,0n,3n,True{}),S.short_column(rows,1n),S.short_column(rows,2n),
      R.and(side(xs,ys,a,n),side(xs,ys,b,n)),ok))))
