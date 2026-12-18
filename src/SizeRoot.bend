import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z

def test(left: S.Value,right: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},left,right)

def flags(name: S.Value, bits: S.Value, active: S.Value) -> S.Value:
  test(test(active,S.binary(S.Eq{},S.Exact{},S.widen32(name),S.word(5n))),
    S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},bits,S.power(43n)),S.word(0n)))

def declaration(+xs: List<&2,List<&2,Nat>>, +row: S.Value) -> S.Value:
  +k = S.member(row,0n)
  +d = S.member(row,3n)
  yes = test(S.binary(S.Eq{},S.Exact{},k,S.word(8n)),S.binary(S.SignedGe{},S.Exact{},d,S.word(0n)))
  flags(S.apply(~S.column,S.table(xs),S.apply(~S.pair,d,S.word(2n))),
        S.apply(~S.column,S.table(xs),S.apply(~S.pair,d,S.word(1n))),yes)

def check(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,inside: Bool) -> S.Value:
  S.bind(S.within(inside,S.Good{S.Row{S.row_at(ys,i)}}),+row => declaration(xs,row))

def invoke(helper: G.Expr,p: S.Policy,r: S.Value,i: Nat) -> S.Value:
  G.execute(helper,G.Bind{N.root_id(),S.word(i),G.Bind{N.root_owner(),r,G.EmptyEnv{}}},p)

def expand(+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {invoke(N.root(),p,P.input(xs,ys),i) ==
    S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),check(xs,ys,i,Nat.is_lt(i,S.rows(ys)))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def predicate(+left: Bool,+right: Bool) ->
  {test(S.bit(left),S.bit(right)) == S.bit(Bool.and(left,right)) : S.Value}:
  match left:
    case True{}: {==}
    case False{}: {==}

def choose(+active: Bool,+inside: Bool,+name: Bool,+flag: Bool) ->
  {test(test(S.bit(active),S.within(inside,S.bit(name))),S.within(inside,S.bit(flag))) ==
   S.choose(S.bit(active),S.within(inside,S.bit(Bool.and(name,flag))),S.bit(False{})) : S.Value}:
  match active inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: predicate(name,flag)

def classify(+active: Bool,+inside: Bool,+row: List<&2,Nat>) ->
  {flags(S.within(inside,S.word(S.cell(row,2n))),S.within(inside,S.word(S.cell(row,1n))),S.bit(active)) ==
    S.choose(S.bit(active),S.within(inside,S.bit(D.root(row))),S.bit(False{})) : S.Value}:
  match inside:
    case False{}:
      choose(active,False{},False{},False{})
    case True{}:
      choose(active,True{},Nat.is_eq(D.wide(row,2n),5n),Nat.is_ne(B.single(43n,S.cell(row,1n)),0n))

def valid(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(S.cell(row,3n)))

def result(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>,inside: Bool) -> S.Value:
  +d = S.cell(row,3n)
  S.within(inside,S.choose(S.bit(valid(row)),
    S.within(Nat.is_lt(d,S.rows(xs)),S.bit(D.root(S.row_at(xs,d)))),S.bit(False{})))

def lookup(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+inside: Bool) ->
  {check(xs,ys,i,inside) == result(xs,S.row_at(ys,i),inside) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +row = S.row_at(ys,i)
      +d = S.cell(row,3n)
      +r = S.row_at(xs,d)
      +ok = Nat.is_lt(d,S.rows(xs))
      +a = Nat.is_eq(S.cell(row,0n),8n)
      +b = D.nonnegative(d)
      %Equal.sym(S.Value,test(S.bit(a),S.bit(b)),S.bit(valid(row)),predicate(a,b)) :
        {flags(S.within(ok,S.word(S.cell(r,2n))),S.within(ok,S.word(S.cell(r,1n))),_) ==
          result(xs,row,True{}) : S.Value}
      classify(valid(row),ok,r)

def lift(+value: S.Value,+r: S.Value,root: S.Value) -> S.Value:
  yes = test(S.binary(S.SignedGt{},S.Exact{},value,S.word(0n)),root)
  S.bind(S.choose(yes,S.word(2n),value),+v => S.apply(~S.pair,v,r))

def promote(helper: G.Expr,+p: S.Policy,+i: Nat,value: S.Value) -> S.Value:
  S.chain(value,+pair =>
    S.bind(S.second(pair),+r => S.bind(S.first(pair),+a => lift(a,r,S.seq(r,invoke(helper,p,r,i))))))

def positive(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: D.Class,
             +root: S.Value) -> S.Value:
  S.bind(S.choose(root,S.word(2n),S.word(D.size(a))),+v => S.apply(~S.pair,v,P.input(xs,ys)))

def revised(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: D.Class,
            +in_range: Bool, +active: Bool, +inside: Bool, +root: Bool) ->
  {positive(xs,ys,a,S.within(in_range,S.choose(S.bit(active),S.within(inside,S.bit(root)),S.bit(False{})))) ==
    D.value(xs,Bool.pick(D.Reply,in_range,
      Bool.pick(D.Reply,active,Bool.pick(D.Reply,inside,
        D.Sized{Bool.pick(D.Class,root,D.Class2{},a),ys},D.Failed{}),D.Sized{a,ys}),D.Failed{})) : S.Value}:
  match in_range active inside root:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} True{}: {==}
    case True{} True{} True{} False{}: {==}

def level(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+a: D.Class) ->
  {lift(S.word(D.size(a)),P.input(xs,ys),result(xs,S.row_at(ys,i),Nat.is_lt(i,S.rows(ys)))) ==
    D.value(xs,D.override(xs,i,D.Sized{a,ys})) : S.Value}:
  match a:
    case D.Class0{}: {==}
    case D.Class1{}:
      +row = S.row_at(ys,i)
      +d = S.cell(row,3n)
      revised(xs,ys,D.Class1{},Nat.is_lt(i,S.rows(ys)),valid(row),
        Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)))
    case D.Class2{}:
      +row = S.row_at(ys,i)
      +d = S.cell(row,3n)
      revised(xs,ys,D.Class2{},Nat.is_lt(i,S.rows(ys)),valid(row),
        Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)))

def promote_class(+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +i: Nat,+reply: D.Reply,
                  sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {promote(N.root(),p,i,D.value(xs,reply)) == D.value(xs,D.override(xs,i,reply)) : S.Value}:
  match reply:
    case D.Failed{}: {==}
    case D.Sized{+a,+ys}:
      +r = P.input(xs,ys)
      +inside = Nat.is_lt(i,S.rows(ys))
      +v = D.value(xs,D.override(xs,i,D.Sized{a,ys}))
      +neg = Cmp.is_lt(Z.compare(i,0n))
      +n = S.word(D.size(a))
      %Equal.sym(S.Value,invoke(N.root(),p,r,i),
        S.choose(S.bit(neg),S.bit(False{}),check(xs,ys,i,inside)),expand(p,xs,ys,i)) :
        {lift(n,r,_) == v : S.Value}
      %Equal.sym(Bool,neg,False{},sign) :
        {lift(n,r,S.choose(S.bit(_),S.bit(False{}),check(xs,ys,i,inside))) == v : S.Value}
      %Equal.sym(S.Value,check(xs,ys,i,inside),result(xs,S.row_at(ys,i),inside),lookup(xs,ys,i,inside)) :
        {lift(n,r,_) == v : S.Value}
      level(xs,ys,i,a)

# Both the unguarded root check and the check with the helper's
# precondition have this effect on a completed field walk.
def Rule(+helper: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat) -> Type:
  @+reply: D.Reply -> @sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool} ->
  {promote(helper,p,i,D.value(xs,reply)) == D.value(xs,D.override(xs,i,reply)) : S.Value}
