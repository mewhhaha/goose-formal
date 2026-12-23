import Base
import ./ImageTypeRule.bend as X
import ./PrefixMember.bend as A
import ./PrefixRule.bend as R
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeRoot.bend as O

# The work of one query after a cache miss. The model and the source
# share this shape too. A scan also receives the borrowed row and the
# i32 link of the first field.
def Scan() -> Type:
  @+a: S.Value -> @+r: S.Value -> @+at: S.Value -> @+j: S.Value -> S.Value

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def repack(v: S.Value) -> S.Value:
  S.chain(v,+a => S.bind(S.second(a),+r => S.bind(S.first(a),+b => S.apply(~S.pair,b,r))))

def owner(sized: S.Value,root: A.Query(),+i: S.Value) -> S.Value:
  A.gate(A.level(sized,2n),+a => +r => S.apply(~S.pair,S.invert(root(a,r,i)),r),+a => +r => A.answer(False{},r))

def enter(+r: S.Value,+at: S.Value,scan: @+j: S.Value -> S.Value) -> S.Value:
  +k = A.column(r,5n,at,0n)
  repack(S.choose(either(A.eq(k,8n),A.eq(k,9n)),
    S.bind(A.column(r,4n,A.column(r,5n,at,3n),4n),+j => repack(scan(j))),A.answer(False{},r)))

def scanned(+r: S.Value,i: S.Value,scan: @+at: S.Value -> @+j: S.Value -> S.Value) -> S.Value:
  S.bind(A.borrow(r,5n,i),+at => enter(r,at,scan(at)))

def record(sized: S.Value,root: A.Query(),scan: Scan(),+i: S.Value) -> S.Value:
  A.gate(owner(sized,root,i),+a => +r => scanned(r,i,scan(a,r)),+a => +r => A.answer(False{},r))

def packed(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) -> {repack(X.value(xs,r)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{_,_}: {==}

def opened(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {A.column(Y.input(xs,ys),5n,S.word(i),k) == S.word(S.cell(S.row_at(ys,i),k)) : S.Value}:
  +v = S.word(S.cell(S.row_at(ys,i),k))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) : {S.within(_,v) == v : S.Value}
  {==}

def borrowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {A.borrow(Y.input(xs,ys),5n,S.word(i)) == S.word(i) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {S.second(S.apply(~S.pair,S.within(_,S.Good{S.Row{S.row_at(ys,i)}}),S.word(i))) == S.word(i) : S.Value}
  {==}

def walk(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat) -> X.Reply:
  R.run(s,p,xs,ys,D.At{D.wide(S.row_at(xs,d),4n)})

def kinds(+a: Bool,+b: Bool) -> {either(S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def Fields(scan: @+j: S.Value -> S.Value,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Type:
  @kind: {Bool.or(Nat.is_eq(S.cell(row,0n),8n),Nat.is_eq(S.cell(row,0n),9n)) == True{} : Bool} ->
  @inside: {Nat.is_lt(S.cell(row,3n),S.rows(xs)) == True{} : Bool} ->
  {scan(S.word(S.cell(S.row_at(xs,S.cell(row,3n)),4n))) == X.value(xs,walk(s,p,xs,ys,S.cell(row,3n))) : S.Value}

def declared(-scan: @+j: S.Value -> S.Value,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
             +ys: List<&2,List<&2,Nat>>,+d: Nat,+inside: Bool,
             ok: @yes: {inside == True{} : Bool} ->
               {scan(S.word(S.cell(S.row_at(xs,d),4n))) == X.value(xs,walk(s,p,xs,ys,d)) : S.Value},
             bad: {R.run(s,p,xs,ys,D.Outside{}) == X.Failed{} : X.Reply}) ->
  {S.bind(S.within(inside,S.word(S.cell(S.row_at(xs,d),4n))),+j => repack(scan(j))) ==
   X.value(xs,R.run(s,p,xs,ys,Bool.pick(D.Cursor,inside,D.At{D.wide(S.row_at(xs,d),4n)},D.Outside{}))) : S.Value}:
  match inside:
    case False{}:
      %Equal.sym(X.Reply,R.run(s,p,xs,ys,D.Outside{}),X.Failed{},bad) : {S.Fault{} == X.value(xs,_) : S.Value}
      {==}
    case True{}:
      +r = walk(s,p,xs,ys,d)
      %Equal.sym(S.Value,scan(S.word(S.cell(S.row_at(xs,d),4n))),X.value(xs,r),ok({==})) :
        {repack(_) == X.value(xs,r) : S.Value}
      packed(xs,r)

def container(-scan: @+j: S.Value -> S.Value,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
              +ys: List<&2,List<&2,Nat>>,+d: Nat,+kind: Bool,
              ok: @yes: {kind == True{} : Bool} -> @inside: {Nat.is_lt(d,S.rows(xs)) == True{} : Bool} ->
                {scan(S.word(S.cell(S.row_at(xs,d),4n))) == X.value(xs,walk(s,p,xs,ys,d)) : S.Value},
              bad: {R.run(s,p,xs,ys,D.Outside{}) == X.Failed{} : X.Reply},
              none: {R.run(s,p,xs,ys,D.NoFields{}) == X.Flagged{False{},ys} : X.Reply}) ->
  {repack(S.choose(S.bit(kind),S.bind(S.within(Nat.is_lt(d,S.rows(xs)),S.word(S.cell(S.row_at(xs,d),4n))),+j => repack(scan(j))),
     A.answer(False{},Y.input(xs,ys)))) ==
   X.value(xs,R.run(s,p,xs,ys,Bool.pick(D.Cursor,kind,
     Bool.pick(D.Cursor,Nat.is_lt(d,S.rows(xs)),D.At{D.wide(S.row_at(xs,d),4n)},D.Outside{}),D.NoFields{}))) : S.Value}:
  match kind:
    case False{}:
      %Equal.sym(X.Reply,R.run(s,p,xs,ys,D.NoFields{}),X.Flagged{False{},ys},none) :
        {A.answer(False{},Y.input(xs,ys)) == X.value(xs,_) : S.Value}
      {==}
    case True{}:
      +inside = Nat.is_lt(d,S.rows(xs))
      +r = R.run(s,p,xs,ys,Bool.pick(D.Cursor,inside,D.At{D.wide(S.row_at(xs,d),4n)},D.Outside{}))
      %Equal.sym(S.Value,S.bind(S.within(inside,S.word(S.cell(S.row_at(xs,d),4n))),+j => repack(scan(j))),X.value(xs,r),
        declared(scan,s,p,xs,ys,d,inside,ok({==}),bad)) : {repack(_) == X.value(xs,r) : S.Value}
      packed(xs,r)

def entered(-scan: @+j: S.Value -> S.Value,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            ok: Fields(scan,s,p,xs,ys,S.row_at(ys,i)),
            bad: {R.run(s,p,xs,ys,D.Outside{}) == X.Failed{} : X.Reply},
            none: {R.run(s,p,xs,ys,D.NoFields{}) == X.Flagged{False{},ys} : X.Reply}) ->
  {enter(Y.input(xs,ys),S.word(i),scan) == X.value(xs,R.run(s,p,xs,ys,R.first(xs,S.row_at(ys,i)))) : S.Value}:
  +r = Y.input(xs,ys)
  +v = S.word(i)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +a = Nat.is_eq(k,8n)
  +b = Nat.is_eq(k,9n)
  +goal = X.value(xs,R.run(s,p,xs,ys,R.first(xs,row)))
  %Equal.sym(S.Value,A.column(r,5n,v,0n),S.word(k),opened(xs,ys,i,0n,inside)) :
    {repack(S.choose(either(A.eq(_,8n),A.eq(_,9n)),S.bind(A.column(r,4n,A.column(r,5n,v,3n),4n),+j => repack(scan(j))),
      A.answer(False{},r))) == goal : S.Value}
  %Equal.sym(S.Value,A.column(r,5n,v,3n),S.word(d),opened(xs,ys,i,3n,inside)) :
    {repack(S.choose(either(S.bit(a),S.bit(b)),S.bind(A.column(r,4n,_,4n),+j => repack(scan(j))),
      A.answer(False{},r))) == goal : S.Value}
  %Equal.sym(S.Value,either(S.bit(a),S.bit(b)),S.bit(Bool.or(a,b)),kinds(a,b)) :
    {repack(S.choose(_,S.bind(A.column(r,4n,S.word(d),4n),+j => repack(scan(j))),A.answer(False{},r))) == goal : S.Value}
  container(scan,s,p,xs,ys,d,Bool.or(a,b),ok,bad,none)

def Rooted(root: A.Query(),+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply) -> Type:
  @+zs: List<&2,List<&2,Nat>> -> @+a: S.Value -> @done: {r == D.Sized{D.Class2{},zs} : D.Reply} ->
  {root(a,Y.input(xs,zs),S.word(i)) == O.result(xs,S.row_at(zs,i),True{}) : S.Value}

def Scanned(scan: Scan(),+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply) -> Type:
  @+zs: List<&2,List<&2,Nat>> -> @+a: S.Value -> @done: {r == D.Sized{D.Class2{},zs} : D.Reply} ->
  Fields(scan(a,Y.input(xs,zs),S.word(i)),s,p,xs,zs,S.row_at(zs,i))

def Kept(+i: Nat,+r: D.Reply) -> Type:
  @+zs: List<&2,List<&2,Nat>> -> @done: {r == D.Sized{D.Class2{},zs} : D.Reply} -> {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}

def rooted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+active: Bool,+inside: Bool,+flag: Bool,
           -scan: @+a: S.Value -> @+r: S.Value -> S.Value,+r: X.Reply,
           ok: @+a: S.Value -> {scan(a,Y.input(xs,ys)) == X.value(xs,r) : S.Value}) ->
  {A.gate(S.apply(~S.pair,S.invert(S.choose(S.bit(active),S.within(inside,S.bit(flag)),S.bit(False{}))),Y.input(xs,ys)),
     scan,+a => +r => A.answer(False{},r)) ==
   X.value(xs,Bool.pick(X.Reply,active,Bool.pick(X.Reply,inside,
     Bool.pick(X.Reply,flag,X.Flagged{False{},ys},r),X.Failed{}),r)) : S.Value}:
  match active inside flag:
    case False{} _ _: ok(X.value(xs,X.Flagged{True{},ys}))
    case True{} False{} _: {==}
    case True{} True{} True{}: {==}
    case True{} True{} False{}: ok(X.value(xs,X.Flagged{True{},ys}))

def fields(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> R.Fields():
  +ys => +at => R.run(s,p,xs,ys,at)

def owned(-root: A.Query(),-scan: Scan(),+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+a: S.Value,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          one: {root(a,Y.input(xs,ys),S.word(i)) == O.result(xs,S.row_at(ys,i),True{}) : S.Value},
          two: @+a: S.Value -> Fields(scan(a,Y.input(xs,ys),S.word(i)),s,p,xs,ys,S.row_at(ys,i)),
          bad: {R.run(s,p,xs,ys,D.Outside{}) == X.Failed{} : X.Reply},
          none: {R.run(s,p,xs,ys,D.NoFields{}) == X.Flagged{False{},ys} : X.Reply}) ->
  {A.gate(S.apply(~S.pair,S.invert(root(a,Y.input(xs,ys),S.word(i))),Y.input(xs,ys)),
     +a => +r => scanned(r,S.word(i),scan(a,r)),+a => +r => A.answer(False{},r)) ==
   X.value(xs,R.owned(xs,S.row_at(ys,i),R.run(s,p,xs,ys,R.first(xs,S.row_at(ys,i))),ys)) : S.Value}:
  +row = S.row_at(ys,i)
  +d = S.cell(row,3n)
  +v = Y.input(xs,ys)
  +r = R.run(s,p,xs,ys,R.first(xs,row))
  %Equal.sym(S.Value,root(a,v,S.word(i)),O.result(xs,row,True{}),one) :
    {A.gate(S.apply(~S.pair,S.invert(_),v),+a => +r => scanned(r,S.word(i),scan(a,r)),+a => +r => A.answer(False{},r)) ==
     X.value(xs,R.owned(xs,row,r,ys)) : S.Value}
  rooted(xs,ys,i,O.valid(row),Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)),+a => +r => scanned(r,S.word(i),scan(a,r)),r,
    +a => (%Equal.sym(S.Value,A.borrow(v,5n,S.word(i)),S.word(i),borrowed(xs,ys,i,inside)) :
        {S.bind(_,+at => enter(v,at,scan(a,v,at))) == X.value(xs,r) : S.Value}
      entered(scan(a,v,S.word(i)),s,p,xs,ys,i,inside,two(a),bad,none)))

def after(-root: A.Query(),-scan: Scan(),+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,
          one: Rooted(root,xs,i,r),two: Scanned(scan,s,p,xs,i,r),kept: Kept(i,r),
          bad: @+ys: List<&2,List<&2,Nat>> -> {R.run(s,p,xs,ys,D.Outside{}) == X.Failed{} : X.Reply},
          none: @+ys: List<&2,List<&2,Nat>> -> {R.run(s,p,xs,ys,D.NoFields{}) == X.Flagged{False{},ys} : X.Reply}) ->
  {record(D.value(xs,r),root,scan,S.word(i)) == X.value(xs,R.after(xs,i,r,fields(s,p,xs))) : S.Value}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},_}: {==}
    case D.Sized{D.Class1{},_}: {==}
    case D.Sized{D.Class2{},+zs}:
      +inside = kept(zs,{==})
      +a = X.value(xs,X.Flagged{True{},zs})
      +row = S.row_at(zs,i)
      +rest = R.run(s,p,xs,zs,R.first(xs,row))
      +v = Y.input(xs,zs)
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},inside) :
        {A.gate(S.apply(~S.pair,S.invert(root(a,v,S.word(i))),v),+a => +r => scanned(r,S.word(i),scan(a,r)),+a => +r => A.answer(False{},r)) ==
         X.value(xs,Bool.pick(X.Reply,_,R.owned(xs,row,rest,zs),X.Failed{})) : S.Value}
      owned(root,scan,s,p,xs,zs,i,a,inside,one(zs,a,{==}),+a => two(zs,a,{==}),bad(zs),none(zs))

def computed(-root: A.Query(),-scan: Scan(),+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+sized: S.Value,+r: D.Reply,
             size: {sized == D.value(xs,r) : S.Value},
             one: Rooted(root,xs,i,r),two: Scanned(scan,s,p,xs,i,r),kept: Kept(i,r),
             bad: @+ys: List<&2,List<&2,Nat>> -> {R.run(s,p,xs,ys,D.Outside{}) == X.Failed{} : X.Reply},
             none: @+ys: List<&2,List<&2,Nat>> -> {R.run(s,p,xs,ys,D.NoFields{}) == X.Flagged{False{},ys} : X.Reply}) ->
  {record(sized,root,scan,S.word(i)) == X.value(xs,R.after(xs,i,r,fields(s,p,xs))) : S.Value}:
  %Equal.sym(S.Value,sized,D.value(xs,r),size) :
    {record(_,root,scan,S.word(i)) == X.value(xs,R.after(xs,i,r,fields(s,p,xs))) : S.Value}
  after(root,scan,s,p,xs,i,r,one,two,kept,bad,none)
