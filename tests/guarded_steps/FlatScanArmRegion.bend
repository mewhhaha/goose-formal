import Base
import ./FlatScanArmBridge.bend as B
import ./FlatScanArmAdmission.bend as J
import ./FlatScanArmComplete.bend as C
import ./FlatScanArmMode.bend as P
import ./FlatScanArmWalk.bend as W
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as A
import ./FlatScanFold.bend as F
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./TailRule.bend as K

# Match the stored receiver and the initial cursor before entering
# the first field. The ranked program uses the counts at caller entry.
def walked(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+j: Nat,+n: Nat,+x: G.Expr,+p: S.Policy,
           +mode: K.Mode,
           go: {F.actual(True{},n,A.code(x),p,F.Initial{R.base(xs,ys,zs,id)},xs,zs,S.bits64(id),j,False{}) ==
               F.value(True{},xs,Z.walk(n,mode,xs,zs,j,False{})) : S.Value}) ->
  {G.execute(R.body(n,x),G.Bind{30n,S.word(j),R.base(xs,ys,zs,id)},p) ==
   F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{})) : S.Value}:
  +e = R.base(xs,ys,zs,id)
  +c : F.Context = F.Initial{e}
  +env = F.scope(c,xs,zs,j,False{})
  +a = Z.walk(n,mode,xs,zs,j,False{})
  +v = F.actual(True{},n,A.code(x),p,c,xs,zs,S.bits64(id),j,False{})
  +actual = G.execute(R.body(n,x),G.Bind{30n,S.word(j),e},p)
  %Equal.sym(S.Value,actual,R.finish(env,p,v),R.split(xs,ys,zs,id,j,n,x,p)) :
    {_ == F.value(False{},xs,a) : S.Value}
  %Equal.sym(S.Value,v,F.value(True{},xs,a),go) :
    {R.finish(env,p,_) == F.value(False{},xs,a) : S.Value}
  R.output(xs,env,p,a)

def apply(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+p: S.Policy,+mode: K.Mode,+n: Nat,
          +original: G.Expr,+x: G.Expr,
          prepared: {original == R.block(n,x) : G.Expr},
          inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
          actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
          go: {F.actual(True{},n,A.code(x),p,F.Initial{R.base(xs,ys,zs,id)},
                      xs,zs,S.bits64(id),R.first(xs,zs,S.bits64(id)),False{}) ==
               F.value(True{},xs,Z.walk(n,mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value}) ->
  {G.execute(original,R.base(xs,ys,zs,id),p) ==
   F.value(False{},xs,Z.walk(n,mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  +i = S.bits64(id)
  +j = R.first(xs,zs,i)
  +e = R.base(xs,ys,zs,id)
  +goal = F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{}))
  %Equal.sym(G.Expr,original,R.block(n,x),prepared) : {G.execute(_,e,p) == goal : S.Value}
  %Equal.sym(S.Value,R.start(xs,zs,i),S.word(j),R.cursor(xs,zs,i,inside,actual)) :
    {S.bind(_,+key => G.execute(R.body(n,x),G.Bind{30n,key,e},p)) == goal : S.Value}
  walked(xs,ys,zs,id,j,n,x,p,mode,go)

# Apply the induction before choosing the reader, field, or context.
def carried(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+i: Nat,
            +ys: K.Rows(),+j: Nat,+b: Bool,+c: F.Context,
            shape: B.Shape(x),held: W.Ready(s,n,m,x,p,xs,ys,j,b)) ->
  {F.actual(s,n,A.code(x),p,c,xs,ys,i,j,b) == F.value(s,xs,Z.walk(n,m,xs,ys,j,b)) : S.Value}:
  W.induction(s,n,m,x,p,xs,i,shape)(ys,j,b,c,held)

# Compare the two iterations at arbitrary fuel before specializing
# either reader to the nonempty budget of the caller.
def captured(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+mode: K.Mode,+n: Nat,+j: Nat,
             +x: G.Expr,shape: B.Shape(x),
             visit: @+k: Nat -> J.Rest(True{},k,mode,x,K.policy(mode),xs,S.rows(ys)),
             size: {S.rows(zs) == S.rows(ys) : Nat},
             done: {J.admitted(mode,Z.walk(n,mode,xs,zs,j,False{})) == True{} : Bool}) ->
  {F.actual(True{},n,A.code(x),K.policy(mode),F.Initial{R.base(xs,ys,zs,id)},xs,zs,S.bits64(id),j,False{}) ==
   F.value(True{},xs,Z.walk(n,mode,xs,zs,j,False{})) : S.Value}:
  +c : F.Context = F.Initial{R.base(xs,ys,zs,id)}
  carried(True{},n,mode,x,K.policy(mode),xs,S.bits64(id),
    zs,j,False{},c,shape,visit(n)(zs,j,False{},size,done))

# The lowered program has an exact arithmetic policy. Its walk can
# be read against either the checked or the plain exact rule.
def lowered(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+mode: K.Mode,+n: Nat,+j: Nat,
            +x: G.Expr,shape: B.Shape(x),
            visit: @+k: Nat -> J.Rest(False{},k,mode,x,S.Exact{},xs,S.rows(ys)),
            size: {S.rows(zs) == S.rows(ys) : Nat},
            done: {J.admitted(mode,Z.walk(n,mode,xs,zs,j,False{})) == True{} : Bool}) ->
  {M.walk0(n,E.record(xs,zs),S.word64(id),F.state(j,False{},True{})) ==
   F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{})) : S.Value}:
  +c : F.Context = F.Initial{R.base(xs,ys,zs,id)}
  carried(False{},n,mode,x,S.Exact{},xs,S.bits64(id),
    zs,j,False{},c,shape,visit(n)(zs,j,False{},size,done))

def table(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+mode: K.Mode,+n: Nat,+j: Nat,
          +x: G.Expr,
          reader: C.Request(False{},mode,x,S.Exact{},xs,S.rows(ys)),
          size: {S.rows(zs) == S.rows(ys) : Nat},
          done: {J.admitted(mode,Z.walk(n,mode,xs,zs,j,False{})) == True{} : Bool},
          entered: {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) ==
                    M.walk0(n,E.record(xs,zs),S.word64(id),F.state(j,False{},True{})) : S.Value}) ->
  {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) ==
   F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{})) : S.Value}:
  (shape,visit) = reader
  +walk = E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id))
  +value = M.walk0(n,E.record(xs,zs),S.word64(id),F.state(j,False{},True{}))
  +goal = F.value(False{},xs,Z.walk(n,mode,xs,zs,j,False{}))
  Equal.trans(S.Value,walk,value,goal,entered,lowered(xs,ys,zs,id,mode,n,j,x,shape,visit,size,done))

def ordinary(+p: S.Policy,+a: Z.Action) ->
  {J.admitted(K.Plain{p},a) == True{} : Bool}:
  {==}

def exact(+a: Z.Action,ok: {J.complete(a) == True{} : Bool}) ->
  {J.admitted(K.Checked{},a) == True{} : Bool}:
  ok

# Resolve the policy before unfolding the walk's prepared body.
def as_policy(+x: G.Expr,+env: G.Env,+p: S.Policy,+m: K.Mode,+out: S.Value,
              same: {K.policy(m) == p : S.Policy},
              visit: {G.execute(x,env,K.policy(m)) == out : S.Value}) ->
  {G.execute(x,env,p) == out : S.Value}:
  %same : {G.execute(x,env,_) == out : S.Value}
  visit

# Resolve the fold while the captured expression and visit count
# are parameters. Its reconstruction is checked at the actual call.
def select(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+mode: K.Mode,+n: Nat,+expr: G.Expr,+x: G.Expr,
           prepared: {expr == R.block(n,x) : G.Expr},
           reader: C.Request(True{},mode,x,K.policy(mode),xs,S.rows(ys)),
           size: {S.rows(zs) == S.rows(ys) : Nat},
           inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
           actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
           done: {J.admitted(mode,Z.walk(n,mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) == True{} : Bool}) ->
  {G.execute(expr,R.base(xs,ys,zs,id),K.policy(mode)) ==
   F.value(False{},xs,Z.walk(n,mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  (shape,visit) = reader
  +j = R.first(xs,zs,S.bits64(id))
  apply(xs,ys,zs,id,K.policy(mode),mode,n,expr,x,prepared,inside,actual,
    captured(xs,ys,zs,id,mode,n,j,x,shape,visit,size,done))

def run(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+mode: K.Mode,
        size: {S.rows(zs) == S.rows(ys) : Nat},
        inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
        actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
        done: {J.admitted(mode,Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) == True{} : Bool}) ->
  {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),K.policy(mode)) ==
   F.value(False{},xs,Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  select(xs,ys,zs,id,mode,1n+S.rows(xs),R.selected(xs,ys,id),P.code(xs,ys,id),
    P.prepared(xs,ys,id),
    C.selected(P.Source{mode},xs,ys,id,True{},mode,K.policy(mode),{==},{==},{==}),size,inside,actual,done)

def model(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
          size: {S.rows(zs) == S.rows(ys) : Nat},
          inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
          actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
          done: {J.complete(Z.walk(1n+S.rows(xs),K.Checked{},xs,zs,R.first(xs,zs,S.bits64(id)),False{})) == True{} : Bool}) ->
  {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) ==
   F.value(False{},xs,Z.walk(1n+S.rows(xs),K.Checked{},xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  +j = R.first(xs,zs,S.bits64(id))
  +n : Nat = 1n+S.rows(xs)
  +a = Z.walk(n,K.Checked{},xs,zs,j,False{})
  table(xs,ys,zs,id,K.Checked{},n,j,P.code(xs,ys,id),
    C.selected(P.Model{},xs,ys,id,False{},K.Checked{},S.Exact{},{==},{==},{==}),
    size,exact(a,done),R.entered(xs,ys,zs,id,inside,actual))

def plain(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
          size: {S.rows(zs) == S.rows(ys) : Nat},
          inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
          actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool}) ->
  {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) ==
   F.value(False{},xs,Z.walk(1n+S.rows(xs),K.Plain{S.Exact{}},xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  +j = R.first(xs,zs,S.bits64(id))
  +n : Nat = 1n+S.rows(xs)
  +a = Z.walk(n,K.Plain{S.Exact{}},xs,zs,j,False{})
  table(xs,ys,zs,id,K.Plain{S.Exact{}},n,j,P.code(xs,ys,id),
    C.selected(P.PlainModel{},xs,ys,id,False{},K.Plain{S.Exact{}},S.Exact{},{==},{==},{==}),
    size,ordinary(S.Exact{},a),R.entered(xs,ys,zs,id,inside,actual))

# Convert policies at a symbolic mode before selecting the checked or
# plain walk. Plain execution admits faults as well as successful walks.
def bridge(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+mode: K.Mode,+p: S.Policy,
           same: {K.policy(mode) == p : S.Policy},
           size: {S.rows(zs) == S.rows(ys) : Nat},
           inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
           actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
           done: {J.admitted(mode,Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) == True{} : Bool}) ->
  {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),p) ==
   F.value(False{},xs,Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  +a = Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})
  as_policy(R.selected(xs,ys,id),R.base(xs,ys,zs,id),p,mode,F.value(False{},xs,a),same,
    run(xs,ys,zs,id,mode,size,inside,actual,done))

def plain_source(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+p: S.Policy,
                 size: {S.rows(zs) == S.rows(ys) : Nat},
                 inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
                 actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool}) ->
  {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),p) ==
   F.value(False{},xs,Z.walk(1n+S.rows(xs),K.Plain{p},xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value}:
  +a = Z.walk(1n+S.rows(xs),K.Plain{p},xs,zs,R.first(xs,zs,S.bits64(id)),False{})
  bridge(xs,ys,zs,id,K.Plain{p},p,{==},size,inside,actual,ordinary(p,a))
