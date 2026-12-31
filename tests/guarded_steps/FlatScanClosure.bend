import Base
import ./Target.bend as T
import ./FlatScanClosed.bend as J
import ./FlatScanEntry.bend as E
import ./FlatScanMemo.bend as M
import ./FlatScanMemoSource.bend as Q
import ./FlatScanMiss.bend as N
import ./FlatScanMissEnd.bend as U
import ./FlatScanPlainCases.bend as L
import ./FlatScanRule.bend as Z
import ./FlatScanWrapped.bend as H
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageGraph.bend as I
import ./TailRule.bend as K
import ./Wasm.bend as W

# Split the guard and memo around an arbitrary observed value.
# Only the selected proof gets the actual hit or miss.
def Hit(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: S.Value) -> Type:
  @+c: D.Class -> @valid: {X.outside(i,ys) == False{} : Bool} ->
  @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  @hit: {Q.cache(ys,i) == Some{c} : Maybe<&2,D.Class>} ->
  {v == X.value(xs,X.Flagged{Nat.is_eq(D.size(c),1n),ys}) : S.Value}

def Miss(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,v: S.Value) -> Type:
  @valid: {X.outside(i,ys) == False{} : Bool} ->
  @miss: {Q.cache(ys,i) == None{} : Maybe<&2,D.Class>} ->
  {v == X.value(xs,Z.miss(H.mode(m),xs,ys,i)) : S.Value}

def publish(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,+v: S.Value,+cache: Maybe<&2,D.Class>,
            +valid: {X.outside(i,ys) == False{} : Bool},
            stored: {Q.cache(ys,i) == cache : Maybe<&2,D.Class>},
            done: {v == Q.answer(xs,ys,cache,X.value(xs,Z.miss(H.mode(m),xs,ys,i))) : S.Value}) ->
  {v == X.value(xs,Z.run(H.mode(m),xs,ys,i)) : S.Value}:
  +out = Q.answer(xs,ys,cache,X.value(xs,Z.miss(H.mode(m),xs,ys,i)))
  +goal = X.value(xs,Z.run(H.mode(m),xs,ys,i))
  Equal.trans(S.Value,v,out,goal,done,
    Equal.sym(S.Value,goal,out,
      Q.rule(H.mode(m),xs,ys,i,cache,valid,I.inside(i,ys,valid),{==},stored)))

def lookup(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,+v: S.Value,cache: Maybe<&2,D.Class>,
           +valid: {X.outside(i,ys) == False{} : Bool},
           +stored: {Q.cache(ys,i) == cache : Maybe<&2,D.Class>},
           hit: Hit(xs,ys,i,v),miss: Miss(xs,ys,i,m,v)) ->
  {v == X.value(xs,Z.run(H.mode(m),xs,ys,i)) : S.Value}:
  match cache:
    case None{}: publish(xs,ys,i,m,v,None{},valid,stored,miss(valid,stored))
    case Some{+c}: publish(xs,ys,i,m,v,Some{c},valid,stored,hit(c,valid,I.inside(i,ys,valid),stored))

def cases(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+v: S.Value,
          initial: @out: {X.outside(S.bits64(id),ys) == True{} : Bool} -> {v == E.rejected(xs,ys) : S.Value},
          hit: Hit(xs,ys,S.bits64(id),v),miss: Miss(xs,ys,S.bits64(id),m,v)) ->
  {v == X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id))) : S.Value}:
  +i = S.bits64(id)
  +end = X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id)))
  L.split({v == end : S.Value},X.outside(i,ys),
    out =>
      +bad : {X.outside(i,ys) == True{} : Bool} = out
      Equal.trans(S.Value,v,E.rejected(xs,ys),end,initial(bad),
        Equal.sym(S.Value,end,E.rejected(xs,ys),E.rule(H.mode(m),xs,ys,i,bad))),
    valid => lookup(xs,ys,i,m,v,Q.cache(ys,i),valid,{==},hit,miss))

# Leave the linked program folded while changing only the table
# stored in the argument record.
def align(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,+v: S.Value,
          same: {zs == ys : K.Rows()},done: {v == X.value(xs,Z.miss(H.mode(m),xs,zs,i)) : S.Value}) ->
  {v == X.value(xs,Z.miss(H.mode(m),xs,ys,i)) : S.Value}:
  %same : {v == X.value(xs,Z.miss(H.mode(m),xs,_,i)) : S.Value}
  done

def linked(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+r: X.Reply,
           path: N.End(xs,E.link(xs,R.initial(U.header(a,ys)),
             E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())),
             M.start(U.header(a,ys),xs,id),m,r)) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,r) : S.Value}:
  E.enter_scan(xs,ys,T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),X.value(xs,r),U.observed(
      E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries()),a,xs,ys,id,m,r,path))

def outer(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
          pending: Miss(xs,ys,S.bits64(id),m,W.enter_scan(T.code(),E.params(a,xs,ys,id),m,
            T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries(),ys,5n,E.record(xs,ys),xs))) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id))) : S.Value}:
  cases(xs,ys,id,m,W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs),
    out => E.linked(a,xs,ys,id,m,out),
    +c => valid => inside => hit => M.linked(a,xs,ys,id,m,c,valid,inside,hit),
    pending)

def Pending(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+child: W.Code) -> Type:
  @valid: {X.outside(S.bits64(id),ys) == False{} : Bool} ->
  @miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>} ->
  N.End(xs,E.link(xs,R.initial(U.header(a,ys)),child),M.start(U.header(a,ys),xs,id),m,
    Z.miss(H.mode(m),xs,R.initial(U.header(a,ys)),S.bits64(id)))

def dispatch(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
             pending: Pending(a,xs,ys,id,m,E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries()))) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id))) : S.Value}:
  outer(a,xs,ys,id,m,valid => miss =>
    +zs = R.initial(U.header(a,ys))
    +i = S.bits64(id)
    +r = Z.miss(H.mode(m),xs,zs,i)
    align(xs,ys,zs,i,m,
      W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
        T.queries(),ys,5n,E.record(xs,ys),xs),
      {==},linked(a,xs,ys,id,m,r,pending(valid,miss))))

# Keep the miss proof general in the receiver. Its concrete
# implementation is FlatScanClosed.missed.
def Receiver() -> Type:
  @+a: R.ABI -> @+xs: K.Rows() -> @+id: Nat -> @+m: Nat -> @+child: W.Code ->
  @+valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool} ->
  @+miss: {Q.cache(R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>} ->
  @fields: J.Fields(a,xs,S.bits64(id),m,child) ->
    N.End(xs,E.link(xs,R.initial(a),child),M.start(a,xs,id),m,Z.miss(H.mode(m),xs,R.initial(a),S.bits64(id)))

def serve(receive: Receiver(),+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+child: W.Code,
          fields: J.Fields(U.header(a,ys),xs,S.bits64(id),m,child)) ->
  Pending(a,xs,ys,id,m,child):
  valid => miss => receive(U.header(a,ys),xs,id,m,child,valid,miss)(fields)

# Leave the proof arguments abstract while composing the two
# continuations. The final application supplies Receiver, Request
# and Pending, followed by the three proofs.
def Stage() -> Type:
  @+a: R.ABI -> @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat -> @+m: Nat -> @+child: W.Code -> Type

def Request(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+child: W.Code) -> Type:
  J.Fields(U.header(a,ys),xs,S.bits64(id),m,child)

def Route(-Receive: Type,-Need: Stage(),-Next: Stage()) -> Type:
  @receive: Receive ->
  @+a: R.ABI -> @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat -> @+m: Nat -> @+child: W.Code ->
  @fields: Need(a,xs,ys,id,m,child) -> Next(a,xs,ys,id,m,child)

def Dispatch(-Next: Stage()) -> Type:
  @+a: R.ABI -> @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat -> @+m: Nat ->
  @pending: Next(a,xs,ys,id,m,E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id))) : S.Value}

# The frame, size and loop budgets come from the original receiver.
# The field proof receives the exact linked frame code.
def execute(-Receive: Type,-Need: Stage(),-Next: Stage(),
            continue_at: Route(Receive,Need,Next),
            receive: Receive,outermost: Dispatch(Next),
            +a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
            fields: Need(a,xs,ys,id,m,
              E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries()))) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id))) : S.Value}:
  outermost(a,xs,ys,id,m,continue_at(receive,a,xs,ys,id,m,
    E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries()),fields))
