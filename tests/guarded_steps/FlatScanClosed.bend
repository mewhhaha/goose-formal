import Base
import ./FlatScanAccepted.bend as A
import ./FlatScanBadDeclaration.bend as Y
import ./FlatScanBadSize.bend as T
import ./FlatScanEntry.bend as E
import ./FlatScanMemo.bend as M
import ./FlatScanMemoSource.bend as Q
import ./FlatScanMiss.bend as N
import ./FlatScanMissSize.bend as V
import ./FlatScanPlainCases.bend as L
import ./FlatScanRegion.bend as O
import ./FlatScanRule.bend as Z
import ./FlatScanTraps.bend as F
import ./FlatScanTraverse.bend as P
import ./FlatScanWrapped.bend as H
import ./GuardDeclare.bend as G
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageGraph.bend as I
import ./TailRule.bend as K
import ./Wasm.bend as W

# An execution proof for the field suffix is needed only if every
# preceding test succeeded. The receiver can change at the size call.
def Fields(+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,+child: W.Code) -> Type:
  +ys = R.initial(a)
  @+zs: K.Rows() ->
  @valid: {X.outside(i,ys) == False{} : Bool} ->
  @miss: {Q.cache(ys,i) == None{} : Maybe<&2,D.Class>} ->
  @eight: {A.kind(ys,i) == True{} : Bool} ->
  @size: {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply} ->
  @actual: {Nat.is_lt(G.declaration(zs,i),S.rows(xs)) == True{} : Bool} ->
    P.Pending(a,xs,zs,i,m,child,H.mode(m))

# Change the expected result while leaving its observation abstract.
# In the linked instance this avoids reducing the whole program inside
# each branch of the kind, size and declaration tests.
def reply(-observe: @r: X.Reply -> Type,+v: X.Reply,+r: X.Reply,
          rule: {v == r : X.Reply},done: observe(r)) -> observe(v):
  %Equal.sym(X.Reply,v,r,rule) : observe(_)
  done

def classified(-observe: @r: X.Reply -> Type,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,
               +c: D.Class,+r: X.Reply,eight: {A.kind(ys,i) == True{} : Bool},
               result: {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{c,zs} : D.Reply},
               rule: {Z.after(H.mode(m),xs,i,D.Sized{c,zs}) == r : X.Reply},done: observe(r)) ->
  observe(Z.miss(H.mode(m),xs,ys,i)):
  +next = Z.after(H.mode(m),xs,i,D.Sized{c,zs})
  reply(observe,Z.miss(H.mode(m),xs,ys,i),r,
    Equal.trans(X.Reply,Z.miss(H.mode(m),xs,ys,i),next,r,H.classified(xs,ys,zs,i,m,c,eight,result),rule),done)

def Missing(-observe: @r: X.Reply -> Type,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat) -> Type:
  @+zs: K.Rows() ->
  @eight: {A.kind(ys,i) == True{} : Bool} ->
  @result: {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply} ->
  @invalid: {Nat.is_lt(G.declaration(zs,i),S.rows(xs)) == False{} : Bool} ->
    observe(X.Failed{})

def Visit(-observe: @r: X.Reply -> Type,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat) -> Type:
  @+zs: K.Rows() ->
  @eight: {A.kind(ys,i) == True{} : Bool} ->
  @result: {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply} ->
  @actual: {Nat.is_lt(G.declaration(zs,i),S.rows(xs)) == True{} : Bool} ->
    observe(Z.finish(i,P.action(H.mode(m),xs,zs,i)))

# Change only the start cursor. Keep both visits folded.
def start(+xs: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,+j: Nat,+k: Nat,same: {j == k : Nat},
          done: {Z.after(H.mode(m),xs,i,D.Sized{D.Class1{},zs}) ==
            Z.finish(i,Z.walk(1n+S.rows(xs),H.mode(m),xs,zs,j,False{})) : X.Reply}) ->
  {Z.after(H.mode(m),xs,i,D.Sized{D.Class1{},zs}) ==
   Z.finish(i,Z.walk(1n+S.rows(xs),H.mode(m),xs,zs,k,False{})) : X.Reply}:
  %same : {Z.after(H.mode(m),xs,i,D.Sized{D.Class1{},zs}) ==
            Z.finish(i,Z.walk(1n+S.rows(xs),H.mode(m),xs,zs,_,False{})) : X.Reply}
  done

def scan(-observe: @r: X.Reply -> Type,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         +eight: {A.kind(ys,i) == True{} : Bool},
         +result: {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply},
         failed: Missing(observe,xs,ys,i,m),go: Visit(observe,xs,ys,i,m)) ->
  observe(Z.miss(H.mode(m),xs,ys,i)):
  +present = H.still(xs,ys,zs,i,m,D.Class1{},inside,result)
  +r = Z.finish(i,P.action(H.mode(m),xs,zs,i))
  L.split(observe(Z.miss(H.mode(m),xs,ys,i)),Nat.is_lt(G.declaration(zs,i),S.rows(xs)),
    ok =>
      +actual : {Nat.is_lt(G.declaration(zs,i),S.rows(xs)) == True{} : Bool} = ok
      classified(observe,xs,ys,zs,i,m,D.Class1{},r,eight,result,
        start(xs,zs,i,m,O.first(xs,zs,i),P.first(xs,zs,i),{==},H.scan(xs,zs,i,m,present,actual)),
        go(zs,eight,result,actual)),
    bad =>
      +missing : {Nat.is_lt(G.declaration(zs,i),S.rows(xs)) == False{} : Bool} = bad
      classified(observe,xs,ys,zs,i,m,D.Class1{},X.Failed{},eight,result,
        Y.rule(H.mode(m),xs,zs,i,present,missing),failed(zs,eight,result,missing)))

def kind(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,row: A.Struct(H.mode(m),xs,ys,i)) ->
  {A.kind(ys,i) == True{} : Bool}:
  (_,eight,_) = row
  eight

# A miss with a valid index selects exactly one of the five outcomes.
def joined(-observe: @r: X.Reply -> Type,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,
           +valid: {X.outside(i,ys) == False{} : Bool},
           miss: {Q.cache(ys,i) == None{} : Maybe<&2,D.Class>},
           wrong: @fail: {A.kind(ys,i) == False{} : Bool} -> observe(Z.write(ys,i,False{})),
           fault: @eight: {A.kind(ys,i) == True{} : Bool} ->
             @bad: {X.classify(xs,ys,i,S.Modulo{m}) == D.Failed{} : D.Reply} -> observe(X.Failed{}),
           skip: @+zs: K.Rows() -> @+c: D.Class -> @eight: {A.kind(ys,i) == True{} : Bool} ->
             @sized: {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{c,zs} : D.Reply} ->
             @short: {Nat.is_eq(D.size(c),1n) == False{} : Bool} -> observe(Z.write(zs,i,False{})),
           failed: Missing(observe,xs,ys,i,m),go: Visit(observe,xs,ys,i,m)) ->
  observe(Z.miss(H.mode(m),xs,ys,i)):
  +out = Z.miss(H.mode(m),xs,ys,i)
  L.missed(observe(out),S.Modulo{m},xs,ys,i,A.kind(ys,i),((valid,{==}),miss),{==},
    empty => fail =>
      +other : {A.kind(ys,i) == False{} : Bool} = fail
      reply(observe,out,Z.write(ys,i,False{}),H.other(xs,ys,i,m,other),wrong(other)),
    row => bad =>
      +eight = kind(xs,ys,i,m,row)
      +reject : {X.classify(xs,ys,i,S.Modulo{m}) == D.Failed{} : D.Reply} = bad
      reply(observe,out,X.Failed{},T.rejected(xs,ys,i,m,eight,reject),fault(eight,reject)),
    +zs => +c => row => sized => no =>
      +eight = kind(xs,ys,i,m,row)
      +result : {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{c,zs} : D.Reply} = sized
      +short : {Nat.is_eq(D.size(c),1n) == False{} : Bool} = no
      classified(observe,xs,ys,zs,i,m,c,Z.write(zs,i,False{}),eight,result,
        H.negative(xs,zs,i,m,c,short),skip(zs,c,eight,result,short)),
    +zs => row => sized =>
      +eight = kind(xs,ys,i,m,row)
      scan(observe,xs,ys,zs,i,m,I.inside(i,ys,valid),eight,sized,failed,go))

# The remaining obligation is never consumed on an early exit.
def missed(+a: R.ABI,+xs: K.Rows(),+id: Nat,+m: Nat,+child: W.Code,
           +valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
           +miss: {Q.cache(R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>}) ->
  @fields: Fields(a,xs,S.bits64(id),m,child) ->
  N.End(xs,E.link(xs,R.initial(a),child),M.start(a,xs,id),m,Z.miss(H.mode(m),xs,R.initial(a),S.bits64(id))):
  fields =>
    +ys = R.initial(a)
    +i = S.bits64(id)
    +inside = I.inside(i,ys,valid)
    joined(r => N.End(xs,E.link(xs,R.initial(a),child),M.start(a,xs,id),m,r),xs,ys,i,m,valid,miss,
      other => N.other(a,xs,id,m,child,valid,inside,miss,other),
      eight => bad => F.size(a,xs,id,m,child,valid,inside,miss,eight,bad),
      +zs => +c => eight => result => short =>
        V.negative(a,xs,zs,id,m,child,c,valid,inside,miss,eight,result,short),
      +zs => eight => result => invalid =>
        F.declaration(a,xs,zs,id,m,child,valid,inside,miss,eight,result,invalid),
      +zs => eight => result => actual =>
        +kind : {A.kind(ys,i) == True{} : Bool} = eight
        +sized : {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply} = result
        +found : {Nat.is_lt(G.declaration(zs,i),S.rows(xs)) == True{} : Bool} = actual
        P.execute(a,xs,zs,id,m,child,H.mode(m),valid,inside,miss,kind,sized,found,
          fields(zs,valid,miss,kind,sized,found)))
