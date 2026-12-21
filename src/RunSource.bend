import Base
import ./Capture.bend as T
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardEntry.bend as E
import ./GuardFrame.bend as A
import ./GuardInvoke.bend as B
import ./GuardRule.bend as H
import ./Requires.bend as Q
import ./RunDispatch.bend as D
import ./RunEntry.bend as U
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizePlan.bend as P

# Parameter lets are part of the actual caller. Only the nested body
# expands, using the two table lengths of the reborrowed receiver.
def frame(code: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.Or{}, G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}},
    G.Binary{S.Ne{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{0n}}}, G.Constant{0n, 5n}}},
    G.Binary{S.Ne{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{9n}}}, G.Constant{1n, 3n}}},
    G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{0n}}}},
    G.Return{G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n,
      G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{1n}}}, code}}}}}}

def guard(code: G.Expr) -> G.Expr:
  G.If{U.gate(),code,G.Abort{}}

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.prepare(T.tree(),T.inputs(xs,ys,id)) == frame(A.program(False{},xs,ys)) : G.Expr}:
  {==}

def required(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.prepare(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id)) == frame(guard(A.program(True{},xs,ys))) : G.Expr}:
  {==}

def call(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,id: Nat,p: S.Policy,code: G.Expr) -> D.Call():
  +v => S.seq(v,G.execute(code,G.Bind{3n,v,G.Bind{2n,P.input(xs,ys),T.inputs(xs,ys,id)}},p))

def projection(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+code: G.Expr) ->
  {G.execute(frame(code),T.inputs(xs,ys,id),p) == D.run(xs,ys,S.bits64(id),call(xs,ys,id,p,code)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def execute(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+code: G.Expr,
            correct: @sign: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool} ->
              @live: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool} ->
              @kind: {Nat.is_ne(S.cell(S.row_at(ys,S.bits64(id)),0n),5n) == False{} : Bool} ->
              @mode: {Nat.is_ne(S.cell(S.row_at(ys,S.bits64(id)),9n),3n) == False{} : Bool} ->
                {G.execute(code,A.input(xs,ys,S.cell(S.row_at(ys,S.bits64(id)),1n),T.inputs(xs,ys,id)),p) ==
                 H.result(p,xs,ys,S.cell(S.row_at(ys,S.bits64(id)),1n)) : S.Value}) ->
  {G.execute(frame(code),T.inputs(xs,ys,id),p) == R.result(p,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  Equal.trans(S.Value,G.execute(frame(code),T.inputs(xs,ys,id),p),D.run(xs,ys,i,call(xs,ys,id,p,code)),
    R.result(p,xs,ys,i),projection(p,xs,ys,id,code),
    D.agree(p,xs,ys,i,call(xs,ys,id,p,code),sign => live => kind => mode => correct(sign,live,kind,mode)))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,id),p) == R.result(p,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +code = A.program(False{},xs,ys)
  +env = T.inputs(xs,ys,id)
  B.evaluate(T.tree(),env,frame(code),p,R.result(p,xs,ys,i),prepared(xs,ys,id),
    execute(p,xs,ys,id,code,sign => live => kind => mode =>
      B.source(p,xs,ys,S.cell(S.row_at(ys,i),1n),env)))

def enter(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+i: Nat,+code: G.Expr,
          ok: E.Raw(xs,ys,i),done:
            {G.execute(code,A.input(xs,ys,i,T.inputs(xs,ys,id)),S.Exact{}) == H.result(S.Exact{},xs,ys,i) : S.Value}) ->
  {G.execute(guard(code),A.input(xs,ys,i,T.inputs(xs,ys,id)),S.Exact{}) == H.result(S.Exact{},xs,ys,i) : S.Value}:
  +env = A.input(xs,ys,i,T.inputs(xs,ys,id))
  +p : S.Policy = S.Exact{}
  +v = G.execute(U.gate(),env,p)
  %Equal.sym(S.Value,v,S.bit(True{}),
    Equal.trans(S.Value,v,E.require(xs,ys,i),S.bit(True{}),U.enforced(xs,ys,id,i),ok)) :
    {S.choose(_,G.execute(code,env,p),S.Fault{}) == H.result(p,xs,ys,i) : S.Value}
  done

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: U.Allowed(xs,ys,id)) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),S.Exact{}) ==
   R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +k = S.cell(S.row_at(ys,i),1n)
  +code = A.program(True{},xs,ys)
  +env = T.inputs(xs,ys,id)
  +p : S.Policy = S.Exact{}
  B.evaluate(K.enforce(T.tree(),Q.rules()),env,frame(guard(code)),p,R.result(p,xs,ys,i),required(xs,ys,id),
    execute(p,xs,ys,id,guard(code),sign => live => kind => mode =>
      +allowed = U.child(xs,ys,id,ok,sign,live,kind,mode)
      enter(xs,ys,id,k,code,allowed,B.checked(xs,ys,k,env,allowed))))
