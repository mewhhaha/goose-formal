import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./GuardEntry.bend as E
import ./GuardFrame.bend as A
import ./GuardInvoke.bend as I
import ./GuardRule.bend as F
import ./Requires.bend as Q
import ./RunFrame.bend as R
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Signed

# A checked call of cc_self_run inside a caller.
# Every inserted check stays in the prepared tree. Each is discharged
# only after the tests in front of its call have succeeded.
def guard(test: G.Expr,code: G.Expr) -> G.Expr:
  G.If{test,code,G.Abort{}}

def self_check() -> G.Expr:
  R.precondition(Q.rules(),N.self_index())

def scan_check() -> G.Expr:
  R.precondition(Q.rules(),N.run_child())

def nested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> G.Expr:
  guard(self_check(),R.frame(guard(scan_check(),A.program(True{},xs,ys))))

# The self check is the entry contract of that function at a new slot.
def inserted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env) ->
  {G.execute(self_check(),R.input(xs,ys,i,outer),S.Exact{}) == R.require(xs,ys,i) : S.Value}:
  +live = Nat.is_lt(i,S.rows(ys))
  +row = S.row_at(ys,i)
  +env = R.input(xs,ys,i,outer)
  %R.loaded(live,row,N.run_id(),env,self_check(),E.require(xs,ys,S.cell(row,1n)),{==}) :
    {G.execute(self_check(),env,S.Exact{}) == E.either(S.bit(Cmp.is_lt(Signed.compare(i,0n))),_) : S.Value}
  {==}

def enter(+test: G.Expr,+code: G.Expr,+env: G.Env,+v: S.Value,
          allowed: {G.execute(test,env,S.Exact{}) == S.bit(True{}) : S.Value},
          done: {G.execute(code,env,S.Exact{}) == v : S.Value}) ->
  {G.execute(guard(test,code),env,S.Exact{}) == v : S.Value}:
  %Equal.sym(S.Value,G.execute(test,env,S.Exact{}),S.bit(True{}),allowed) :
    {S.choose(_,G.execute(code,env,S.Exact{}),S.Fault{}) == v : S.Value}
  done

# What follows the inserted check of the call.
def within(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+ok: R.Allowed(xs,ys,i)) ->
  {G.execute(R.frame(guard(scan_check(),A.program(True{},xs,ys))),R.input(xs,ys,i,outer),S.Exact{}) == U.result(S.Exact{},xs,ys,i) : S.Value}:
  +env = R.input(xs,ys,i,outer)
  +code = A.program(True{},xs,ys)
  +p : S.Policy = S.Exact{}
  +j = S.cell(S.row_at(ys,i),1n)
  R.execute(p,xs,ys,i,outer,guard(scan_check(),code),sign => live => kind => mode =>
    +allowed = R.child(xs,ys,i,ok,sign,live,kind,mode)
    enter(scan_check(),code,A.input(xs,ys,j,env),F.result(p,xs,ys,j),allowed,I.checked(xs,ys,j,env,allowed)))

def self(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+ok: R.Allowed(xs,ys,i)) ->
  {G.execute(nested(xs,ys),R.input(xs,ys,i,outer),S.Exact{}) == U.result(S.Exact{},xs,ys,i) : S.Value}:
  +env = R.input(xs,ys,i,outer)
  enter(self_check(),R.frame(guard(scan_check(),A.program(True{},xs,ys))),env,U.result(S.Exact{},xs,ys,i),
    Equal.trans(S.Value,G.execute(self_check(),env,S.Exact{}),R.require(xs,ys,i),S.bit(True{}),inserted(xs,ys,i,outer),ok),
    within(xs,ys,i,outer,ok))
