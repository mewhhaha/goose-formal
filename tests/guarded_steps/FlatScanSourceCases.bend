import Base
import ./Capture.bend as C
import ./FlatScanAccepted.bend as A
import ./FlatScanClassify.bend as L
import ./FlatScanEntry.bend as E
import ./FlatScanHits.bend as H
import ./FlatScanMemoSource.bend as Q
import ./FlatScanRule.bend as Z
import ./FlatScanSkipChecks.bend as U
import ./FlatScanWrapped.bend as W
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

# Compare the two policy expressions before specializing the source text.
def policy(+p: S.Policy,+q: S.Policy,+text: G.Expr,+env: G.Env,+out: S.Value,
           same: {p == q : S.Policy},ran: {out == G.eval(text,env,p) : S.Value}) ->
  {out == G.eval(text,env,q) : S.Value}:
  %same : {out == G.eval(text,env,_) : S.Value}
  ran

def as_mode(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,same: {K.policy(m) == p : S.Policy},
            ran: {X.value(xs,Z.run(m,xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),K.policy(m)) : S.Value}) ->
  {X.value(xs,Z.run(m,xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),p) : S.Value}:
  policy(K.policy(m),p,C.tree(),C.inputs(xs,ys,id),X.value(xs,Z.run(m,xs,ys,S.bits64(id))),same,ran)

def computed(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+c: D.Class,+zs: K.Rows(),+p: S.Policy,
             same: {K.policy(m) == p : S.Policy},got: A.Size(m,xs,ys,i,c,zs)) ->
  {X.classify(xs,ys,i,p) == D.Sized{c,zs} : D.Reply}:
  %same : {X.classify(xs,ys,i,_) == D.Sized{c,zs} : D.Reply}
  got

def outside(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+out: {X.outside(S.bits64(id),ys) == True{} : Bool}) ->
  {X.value(xs,Z.run(m,xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),K.policy(m)) : S.Value}:
  +src = G.eval(C.tree(),C.inputs(xs,ys,id),K.policy(m))
  Equal.trans(S.Value,X.value(xs,Z.run(m,xs,ys,S.bits64(id))),E.rejected(xs,ys),src,
    E.rule(m,xs,ys,S.bits64(id),out),Equal.sym(S.Value,src,E.rejected(xs,ys),E.captured(xs,ys,id,K.policy(m),out)))

def denied(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+out: {X.outside(S.bits64(id),ys) == True{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (E.agrees(xs,ys,id,out),
   as_mode(K.Checked{},xs,ys,id,S.Exact{},{==},outside(K.Checked{},xs,ys,id,out)))

def hit(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+v: D.Class,key: A.Valid(K.Checked{},ys,S.bits64(id)),
        +stored: {Q.cache(ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (+valid,+fits) = key
  (H.lowered(xs,ys,id,v,valid,fits,stored),
   as_mode(K.Checked{},xs,ys,id,S.Exact{},{==},H.rule(K.Checked{},xs,ys,id,v,valid,fits,stored)))

def other(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,empty: A.EmptySlot(K.Checked{},ys,S.bits64(id)),
          fail: {A.kind(ys,S.bits64(id)) == False{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  ((valid,fits),miss) = empty
  U.non_struct(xs,ys,id,valid,fits,miss,fail)

def skip(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+zs: K.Rows(),+c: D.Class,
         row: A.Struct(K.Checked{},xs,ys,S.bits64(id)),sized: A.Size(K.Checked{},xs,ys,S.bits64(id),c,zs),
         negative: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (((valid,fits),miss),eight,allowed) = row
  L.skipped(xs,ys,zs,id,c,valid,fits,miss,eight,allowed,
    computed(K.Checked{},xs,ys,S.bits64(id),c,zs,S.Exact{},{==},sized),negative)

def checked(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,yes: A.Answer(Z.run(K.Checked{},xs,ys,S.bits64(id))),
            go: A.Scan(K.Checked{},xs,ys,S.bits64(id),(
    {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
    {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}))) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  A.cases((
    {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
    {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}),
    K.Checked{},xs,ys,S.bits64(id),yes,
    out => denied(xs,ys,id,out),
    +v => key => stored => hit(xs,ys,id,v,key,stored),
    empty => fail => other(xs,ys,id,empty,fail),
    +zs => +c => row => sized => neg => skip(xs,ys,id,zs,c,row,sized,neg),go)

def cached(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+v: D.Class,key: A.Valid(m,ys,S.bits64(id)),
           stored: {Q.cache(ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {X.value(xs,Z.run(m,xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),K.policy(m)) : S.Value}:
  (valid,fits) = key
  H.rule(m,xs,ys,id,v,valid,fits,stored)

def bypass(+m: Nat,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,empty: A.EmptySlot(W.mode(m),ys,S.bits64(id)),
           fail: {A.kind(ys,S.bits64(id)) == False{} : Bool}) ->
  {X.value(xs,Z.run(W.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  ((valid,_),miss) = empty
  W.non_struct(xs,ys,id,m,valid,miss,fail)

def skipped(+m: Nat,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+zs: K.Rows(),+c: D.Class,
            row: A.Struct(W.mode(m),xs,ys,S.bits64(id)),sized: A.Size(W.mode(m),xs,ys,S.bits64(id),c,zs),
            negative: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {X.value(xs,Z.run(W.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  (((valid,_),miss),eight,_) = row
  W.skipped(xs,ys,zs,id,m,c,valid,miss,eight,
    computed(W.mode(m),xs,ys,S.bits64(id),c,zs,S.Modulo{m},{==},sized),negative)
