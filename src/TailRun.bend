import Base
import ./BINDINGS.bend as Slot
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageCache.bend as E
import ./TailAgree.bend as A
import ./TailLevel.bend as L
import ./TailMemo.bend as M
import ./TailParts.bend as T
import ./TailRule.bend as U
import ./TailSource.bend as P
import ./TailValue.bend as V

# The source of one level, with its nested calls in canonical places.
def value(+early: Bool,+late: Bool,+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr,+env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  P.value(U.policy(check),early,late,L.code(m,check,xs,child,T.get()),L.code(m,check,xs,child,T.root()),L.code(m,check,xs,child,T.size()),
    L.code(m,check,xs,child,T.run()),L.code(m,check,xs,child,T.self()),L.code(m,check,xs,child,T.scan()),
    L.code(m,check,xs,child,T.first()),L.code(m,check,xs,child,T.second()),L.code(m,check,xs,child,T.save()),env,r,i)

def region(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr) -> G.Expr:
  P.body(L.code(m,check,xs,child,T.get()),L.code(m,check,xs,child,T.root()),L.code(m,check,xs,child,T.size()),
    L.code(m,check,xs,child,T.run()),L.code(m,check,xs,child,T.self()),L.code(m,check,xs,child,T.scan()),
    L.code(m,check,xs,child,T.first()),L.code(m,check,xs,child,T.second()),L.code(m,check,xs,child,T.save()))

def tree(+m: Nat,+check: U.Mode,+xs: U.Rows(),n: Nat) -> G.Expr:
  G.descend(n,L.links(xs),G.resolve(T.enforced(U.strict(check),Slot.tail_region(Slot.tail_loop())),1n+m,L.links(xs)))

def level(+n: Nat,+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+ok: {S.rows(ys) == m : Nat},+i: Nat,+outer: G.Env,+child: G.Expr,
          ih: L.Level(m,check,xs,n,child)) ->
  {G.execute(L.code(m,check,xs,child,Slot.tail_region(Slot.tail_loop())),M.start(xs,ys,i,outer),U.policy(check)) ==
   X.value(xs,U.run(1n+n,check,xs,ys,i)) : S.Value}:
  +env = M.start(xs,ys,i,outer)
  +r = Y.input(xs,ys)
  +goal = X.value(xs,U.run(1n+n,check,xs,ys,i))
  +late = G.replaces(Slot.tail0(),L.code(m,check,xs,child,T.save()))
  %Equal.sym(G.Expr,L.code(m,check,xs,child,Slot.tail_region(Slot.tail_loop())),region(m,check,xs,child),T.level(U.strict(check),1n+m,L.links(xs),child)) :
    {G.execute(_,env,U.policy(check)) == goal : S.Value}
  %Equal.sym(S.Value,G.execute(region(m,check,xs,child),env,U.policy(check)),
    value(G.replaces(Slot.tail5(),L.code(m,check,xs,child,T.get())),late,m,check,xs,child,env,r,S.word(i)),
    P.unfold(U.policy(check),L.code(m,check,xs,child,T.get()),L.code(m,check,xs,child,T.root()),L.code(m,check,xs,child,T.size()),
      L.code(m,check,xs,child,T.run()),L.code(m,check,xs,child,T.self()),L.code(m,check,xs,child,T.scan()),
      L.code(m,check,xs,child,T.first()),L.code(m,check,xs,child,T.second()),L.code(m,check,xs,child,T.save()),
      D.record(xs,ys),S.Word{i},outer)) : {_ == goal : S.Value}
  %Equal.sym(Bool,G.replaces(Slot.tail5(),L.code(m,check,xs,child,T.get())),False{},L.flags(m,check,xs,child)) :
    {value(_,late,m,check,xs,child,env,r,S.word(i)) == goal : S.Value}
  %Equal.sym(Bool,late,True{},L.refreshed(m,check,xs,child)) :
    {value(False{},_,m,check,xs,child,env,r,S.word(i)) == goal : S.Value}
  A.query(m,check,xs,ys,ok,i,n,L.call(U.policy(check),L.code(m,check,xs,child,T.get())),L.call(U.policy(check),L.code(m,check,xs,child,T.root())),
    L.call(U.policy(check),L.code(m,check,xs,child,T.size())),L.call(U.policy(check),L.code(m,check,xs,child,T.run())),L.call(U.policy(check),L.code(m,check,xs,child,T.self())),
    +e => +_ => +_ => +_ => G.execute(L.code(m,check,xs,child,T.scan()),e,U.policy(check)),
    L.call(U.policy(check),L.code(m,check,xs,child,T.first())),L.call(U.policy(check),L.code(m,check,xs,child,T.second())),
    +e => +_ => +_ => +_ => G.execute(L.code(m,check,xs,child,T.save()),e,U.policy(check)),env,
    L.load(m,check,xs,ys,i,outer,child),+in => L.root(m,check,xs,ys,i,outer,child,in),L.size(m,check,xs,ys,ok,i,outer,child),
    L.run(m,check,xs,L.base(xs,ys,i,outer),child),L.down(m,check,xs,n,L.base(xs,ys,i,outer),child,ih),
    L.scan(m,check,xs,ys,i,outer,child),L.first(m,check,xs,L.base(xs,ys,i,outer),child),
    L.second(m,check,xs,ys,i,outer,child),L.put(m,check,xs,ys,i,outer,child))

# The rows keep their number, so the budgets of the outermost call serve
# every call below it.
def run(+n: Nat,+m: Nat,+check: U.Mode,+xs: U.Rows()) -> L.Level(m,check,xs,n,tree(m,check,xs,n)):
  match n:
    case 0n: +ys => +ok => +i => +outer => {==}
    case 1n+ +d: +ys => +ok => +i => +outer => level(d,m,check,xs,ys,ok,i,outer,tree(m,check,xs,d),run(d,m,check,xs))

# The whole search, in the environment of any caller.
def execute(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env) ->
  {G.execute(tree(S.rows(ys),check,xs,1n+S.rows(ys)),M.start(xs,ys,i,outer),U.policy(check)) == U.result(check,xs,ys,i) : S.Value}:
  run(1n+S.rows(ys),S.rows(ys),check,xs)(ys,{==},i,outer)
