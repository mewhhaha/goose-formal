import Base
import ./FlatScanColdSource.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as A
import ./FlatScanFold.bend as F
import ./FlatScanRule.bend as Z
import ./FlatScanSize.bend as V
import ./FlatScanSkip.bend as U
import ./FlatScanWalk.bend as H
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./TailRule.bend as K

# Extract the exact reference arm from the prepared caller. The shape
# proof checks the surrounding block, field operations and both exits.
def arm(expr: G.Expr) -> G.Expr:
  match expr:
    case G.Let{_,_,tail}: arm(tail)
    case G.If{_,_,G.Let{34n,_,G.If{_,x,_}}}: x
    case _: G.Abort{}

def branch(expr: G.Expr) -> G.Expr:
  match expr:
    case G.Block{x}: arm(C.root(x))
    case _: G.Abort{}

def selected(xs: K.Rows(),ys: K.Rows(),id: Nat) -> G.Expr:
  U.scan(U.body(xs,ys,id))

def body(n: Nat,x: G.Expr) -> G.Expr:
  G.Let{31n,G.Boolean{False{}},G.Let{32n,G.Boolean{True{}},
  G.Let{193n,G.Pair{G.Name{0n},G.Pair{G.Name{30n},G.Pair{G.Name{31n},G.Name{32n}}}},
  G.Let{194n,G.Boolean{False{}},
  G.Let{193n,G.Share{G.Second{G.Block{F.fold(n,A.code(x))}}},C.output()}}}}}

def block(n: Nat,x: G.Expr) -> G.Expr:
  G.Block{G.Let{30n,C.cursor(),body(n,x)}}

def shape(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {selected(xs,ys,id) == block(1n+S.rows(xs),branch(selected(xs,ys,id))) : G.Expr}:
  {==}

def base(+xs: K.Rows(),ys: K.Rows(),+zs: K.Rows(),id: Nat) -> G.Env:
  G.Bind{0n,E.record(xs,zs),G.Bind{28n,X.value(xs,X.Flagged{True{},zs}),V.base(xs,ys,id)}}

def declaration(zs: K.Rows(),i: Nat) -> Nat:
  S.cell(S.row_at(zs,i),3n)

def first(xs: K.Rows(),zs: K.Rows(),i: Nat) -> Nat:
  S.cell(S.row_at(xs,declaration(zs,i)),4n)

def start(+xs: K.Rows(),+zs: K.Rows(),i: Nat) -> S.Value:
  +r = E.record(xs,zs)
  E.field(r,4n,E.field(r,5n,S.word(i),3n),4n)

def cursor(+xs: K.Rows(),+zs: K.Rows(),+i: Nat,
           inside: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool},
           actual: {Nat.is_lt(declaration(zs,i),S.rows(xs)) == True{} : Bool}) ->
  {start(xs,zs,i) == S.word(first(xs,zs,i)) : S.Value}:
  +d = declaration(zs,i)
  +out = S.word(first(xs,zs,i))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},inside) :
    {E.field(E.record(xs,zs),4n,S.within(_,S.word(d)),4n) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(d,S.rows(xs)),True{},actual) : {S.within(_,out) == out : S.Value}
  {==}

def finish(e: G.Env,p: S.Policy,v: S.Value) -> S.Value:
  S.chain(S.second(v),+owner => G.execute(C.output(),G.Bind{193n,owner,e},p))

def output(+xs: K.Rows(),+e: G.Env,+p: S.Policy,+a: Z.Action) ->
  {finish(e,p,F.value(True{},xs,a)) == F.value(False{},xs,a) : S.Value}:
  match p a:
    case S.Exact{} Z.Fault{}: {==}
    case S.Modulo{m} Z.Fault{}: {==}
    case S.Exact{} Z.More{_,_,_}: {==}
    case S.Modulo{m} Z.More{_,_,_}: {==}
    case S.Exact{} Z.Finished{j,b,ok,zs}: {==}
    case S.Modulo{m} Z.Finished{j,b,ok,zs}: {==}

def split(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+j: Nat,+n: Nat,+x: G.Expr,+p: S.Policy) ->
  {G.execute(body(n,x),G.Bind{30n,S.word(j),base(xs,ys,zs,id)},p) ==
   finish(F.scope(F.Initial{base(xs,ys,zs,id)},xs,zs,j,False{}),p,
     F.actual(True{},n,A.code(x),p,F.Initial{base(xs,ys,zs,id)},xs,zs,S.bits64(id),j,False{})) : S.Value}:
  {==}

def walked(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+j: Nat,+n: Nat,+x: G.Expr,+p: S.Policy,
           +mode: K.Mode,ok: H.Holds(H.simple(n,xs,zs,j))) ->
  {G.execute(body(n,x),G.Bind{30n,S.word(j),base(xs,ys,zs,id)},p) ==
   F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{})) : S.Value}:
  +e = base(xs,ys,zs,id)
  +c : F.Context = F.Initial{e}
  +env = F.scope(c,xs,zs,j,False{})
  +a = Z.walk(n,mode,xs,zs,j,False{})
  +v = F.actual(True{},n,A.code(x),p,c,xs,zs,S.bits64(id),j,False{})
  +actual = G.execute(body(n,x),G.Bind{30n,S.word(j),e},p)
  %Equal.sym(S.Value,actual,finish(env,p,v),split(xs,ys,zs,id,j,n,x,p)) :
    {_ == F.value(False{},xs,a) : S.Value}
  %Equal.sym(S.Value,v,F.value(True{},xs,a),H.induction(True{},n,mode,x,p,xs,zs,S.bits64(id),j,False{})(c,ok)) :
    {finish(env,p,_) == F.value(False{},xs,a) : S.Value}
  output(xs,env,p,a)

# Keep the entire reference arm opaque while proving the generic
# execution. The caller supplies its exact shape in run.
def apply(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+p: S.Policy,+mode: K.Mode,+original: G.Expr,+x: G.Expr,
        prepared: {original == block(1n+S.rows(xs),x) : G.Expr},
        inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
        actual: {Nat.is_lt(declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
        ok: H.Holds(H.simple(1n+S.rows(xs),xs,zs,first(xs,zs,S.bits64(id))))) ->
  {G.execute(original,base(xs,ys,zs,id),p) ==
   F.value(False{},xs,Z.walk(1n+S.rows(xs),mode,xs,zs,first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  +i = S.bits64(id)
  +j = first(xs,zs,i)
  +n : Nat = 1n+S.rows(xs)
  +e = base(xs,ys,zs,id)
  +goal = F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{}))
  %Equal.sym(G.Expr,original,block(n,x),prepared) : {G.execute(_,e,p) == goal : S.Value}
  %Equal.sym(S.Value,start(xs,zs,i),S.word(j),cursor(xs,zs,i,inside,actual)) :
    {S.bind(_,+key => G.execute(body(n,x),G.Bind{30n,key,e},p)) == goal : S.Value}
  walked(xs,ys,zs,id,j,n,x,p,mode,ok)

def run(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+p: S.Policy,+mode: K.Mode,
        inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
        actual: {Nat.is_lt(declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
        ok: H.Holds(H.simple(1n+S.rows(xs),xs,zs,first(xs,zs,S.bits64(id))))) ->
  {G.execute(selected(xs,ys,id),base(xs,ys,zs,id),p) ==
   F.value(False{},xs,Z.walk(1n+S.rows(xs),mode,xs,zs,first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  +expr = selected(xs,ys,id)
  apply(xs,ys,zs,id,p,mode,expr,branch(expr),shape(xs,ys,id),inside,actual,ok)

# Do the strict bindings before specializing the generated loop to the
# nonempty visit budget. The body is still suspended at arbitrary n.
def landing(n: Nat,r: S.Value,i: S.Value,x: S.Value) -> S.Value:
  S.bind(x,+j => S.bind(S.bit(False{}),+b => S.bind(S.bit(True{}),+ok =>
    M.walk0(n,r,i,S.apply(~S.pair,j,S.apply(~S.pair,b,ok))))))

def begin(+n: Nat,+r: S.Value,+i: S.Value,+j: Nat,+x: S.Value,at: {x == S.word(j) : S.Value}) ->
  {landing(n,r,i,x) == M.walk0(n,r,i,F.state(j,False{},True{})) : S.Value}:
  %Equal.sym(S.Value,x,S.word(j),at) :
    {landing(n,r,i,_) == M.walk0(n,r,i,F.state(j,False{},True{})) : S.Value}
  {==}

def route(+r: S.Value,+s: S.Value,+i: S.Value,+n: Nat,+j: Nat,
          count: {S.visits(S.member(r,4n)) == n : Nat},
          at: {E.field(s,4n,E.field(s,5n,i,3n),4n) == S.word(j) : S.Value}) ->
  {E.walk(r,s,i) == M.walk0(n,s,i,F.state(j,False{},True{})) : S.Value}:
  +x = E.field(s,4n,E.field(s,5n,i,3n),4n)
  +out = M.walk0(n,s,i,F.state(j,False{},True{}))
  %Equal.sym(Nat,S.visits(S.member(r,4n)),n,count) : {landing(_,s,i,x) == out : S.Value}
  begin(n,s,i,j,x,at)

def entered(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
            inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
            actual: {Nat.is_lt(declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool}) ->
  {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) ==
   M.walk0(1n+S.rows(xs),E.record(xs,zs),S.word64(id),
     F.state(first(xs,zs,S.bits64(id)),False{},True{})) : S.Value}:
  route(E.record(xs,ys),E.record(xs,zs),S.word64(id),1n+S.rows(xs),first(xs,zs,S.bits64(id)),{==},
    cursor(xs,zs,S.bits64(id),inside,actual))

def iterate(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+mode: K.Mode,+n: Nat,+j: Nat,+x: G.Expr,
            ok: H.Holds(H.simple(n,xs,zs,j))) ->
  {M.walk0(n,E.record(xs,zs),S.word64(id),F.state(j,False{},True{})) ==
   F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{})) : S.Value}:
  +e = base(xs,ys,zs,id)
  H.induction(False{},n,mode,x,S.Exact{},xs,zs,S.bits64(id),j,False{})(F.Initial{e},ok)

def model(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+mode: K.Mode,
          inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
          actual: {Nat.is_lt(declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
          ok: H.Holds(H.simple(1n+S.rows(xs),xs,zs,first(xs,zs,S.bits64(id))))) ->
  {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) ==
   F.value(False{},xs,Z.walk(1n+S.rows(xs),mode,xs,zs,first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  +j = first(xs,zs,S.bits64(id))
  +n : Nat = 1n+S.rows(xs)
  +walk = E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id))
  +value = M.walk0(n,E.record(xs,zs),S.word64(id),F.state(j,False{},True{}))
  +goal = F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{}))
  Equal.trans(S.Value,walk,value,goal,entered(xs,ys,zs,id,inside,actual),
    iterate(xs,ys,zs,id,mode,n,j,branch(selected(xs,ys,id)),ok))
