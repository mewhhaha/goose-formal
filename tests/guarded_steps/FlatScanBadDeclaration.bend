import Base
import ./FlatScanEntry.bend as E
import ./FlatScanFold.bend as F
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

# The size query may return class one even when the declaration is
# absent. The failed initial cursor read prevents any field visit.
def cursor(+xs: K.Rows(),+zs: K.Rows(),+i: Nat,
           inside: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool},
           missing: {Nat.is_lt(R.declaration(zs,i),S.rows(xs)) == False{} : Bool}) ->
  {R.start(xs,zs,i) == S.Fault{} : S.Value}:
  +d = R.declaration(zs,i)
  +out = S.word(R.first(xs,zs,i))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},inside) :
    {E.field(E.record(xs,zs),4n,S.within(_,S.word(d)),4n) == S.Fault{} : S.Value}
  %Equal.sym(Bool,Nat.is_lt(d,S.rows(xs)),False{},missing) : {S.within(_,out) == S.Fault{} : S.Value}
  {==}

def route(+r: S.Value,+s: S.Value,+i: S.Value,
          failed: {E.field(s,4n,E.field(s,5n,i,3n),4n) == S.Fault{} : S.Value}) ->
  {E.walk(r,s,i) == S.Fault{} : S.Value}:
  +x = E.field(s,4n,E.field(s,5n,i,3n),4n)
  %Equal.sym(S.Value,x,S.Fault{},failed) :
    {R.landing(S.visits(S.member(r,4n)),s,i,_) == S.Fault{} : S.Value}
  {==}

def fault(+xs: K.Rows(),+x: S.Value,failed: {x == S.Fault{} : S.Value}) ->
  {x == F.value(False{},xs,Z.Fault{}) : S.Value}:
  failed

def model(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
          failed: {R.start(xs,zs,S.bits64(id)) == S.Fault{} : S.Value}) ->
  {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) == F.value(False{},xs,Z.Fault{}) : S.Value}:
  fault(xs,E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)),
    route(E.record(xs,ys),E.record(xs,zs),S.word64(id),failed))

def run(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+p: S.Policy,+value: G.Expr,+body: G.Expr,
        prepared: {value == R.block(1n+S.rows(xs),body) : G.Expr},
        failed: {R.start(xs,zs,S.bits64(id)) == S.Fault{} : S.Value}) ->
  {G.execute(value,R.base(xs,ys,zs,id),p) == S.Fault{} : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +env = R.base(xs,ys,zs,id)
  %Equal.sym(G.Expr,value,R.block(n,body),prepared) : {G.execute(_,env,p) == S.Fault{} : S.Value}
  %Equal.sym(S.Value,R.start(xs,zs,S.bits64(id)),S.Fault{},failed) :
    {S.bind(_,+key => G.execute(R.body(n,body),G.Bind{30n,key,env},p)) == S.Fault{} : S.Value}
  {==}

def source(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+p: S.Policy,
           failed: {R.start(xs,zs,S.bits64(id)) == S.Fault{} : S.Value}) ->
  {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),p) == F.value(False{},xs,Z.Fault{}) : S.Value}:
  +value = R.selected(xs,ys,id)
  fault(xs,G.execute(value,R.base(xs,ys,zs,id),p),
    run(xs,ys,zs,id,p,value,R.branch(value),R.shape(xs,ys,id),failed))

def rule(+mode: K.Mode,+xs: K.Rows(),+zs: K.Rows(),+i: Nat,
         inside: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool},
         missing: {Nat.is_lt(R.declaration(zs,i),S.rows(xs)) == False{} : Bool}) ->
  {Z.after(mode,xs,i,D.Sized{D.Class1{},zs}) == Z.finish(i,Z.Fault{}) : X.Reply}:
  +d = R.declaration(zs,i)
  +a = Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,i),False{})
  +r = Z.finish(i,a)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},inside) :
    {Bool.pick(X.Reply,Bool.and(_,Nat.is_lt(d,S.rows(xs))),r,X.Failed{}) == X.Failed{} : X.Reply}
  %Equal.sym(Bool,Nat.is_lt(d,S.rows(xs)),False{},missing) :
    {Bool.pick(X.Reply,_,r,X.Failed{}) == X.Failed{} : X.Reply}
  {==}
