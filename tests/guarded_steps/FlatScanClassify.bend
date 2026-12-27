import Base
import ./BINDINGS.bend as N
import ./Capture.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanMemoSource.bend as Q
import ./FlatScanRule.bend as Z
import ./FlatScanSize.bend as V
import ./FlatScanSkip.bend as U
import ./FlatScanSkipChecks.bend as H
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SharedSize.bend as A
import ./SizeClass.bend as D
import ./SizeGraph.bend as J
import ./SizePlan.bend as P
import ./StorageGraph.bend as I
import ./TailRule.bend as K

# The recursive child, including all of its own memo updates. The
# schedule uses the lengths at entry to the flat caller.
def classify(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {M.callee1(E.record(xs,ys),S.word(i)) == D.value(xs,X.classify(xs,ys,i,S.Exact{})) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +plan = S.schedule(depth,links)
  +r = E.record(xs,ys)
  +key = S.word(i)
  +actual = X.classify(xs,ys,i,S.Exact{})
  +value = D.value(xs,actual)
  %Equal.sym(S.Value,M.callee1(r,key),N.query(V.budget(r),r,key,S.Fault{}),V.call(r,key)) : {_ == value : S.Value}
  %Equal.sym(S.Schedule,V.budget(r),plan,V.sized(xs,ys)) : {N.query(_,r,key,S.Fault{}) == value : S.Value}
  %Equal.sym(S.Value,r,P.input(xs,ys),{==}) : {N.query(plan,_,key,S.Fault{}) == value : S.Value}
  %Equal.sym(D.Reply,actual,D.run(plan,S.Exact{},xs,ys,D.At{i},D.Class0{}),{==}) :
    {N.query(plan,P.input(xs,ys),key,S.Fault{}) == D.value(xs,_) : S.Value}
  A.classifies(depth,links,xs,ys,i)

def kind(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool}) ->
  {S.binary(S.Eq{},S.Exact{},E.field(E.record(xs,ys),5n,S.word(i),0n),S.word(8n)) == S.bit(True{}) : S.Value}:
  +k = S.cell(S.row_at(ys,i),0n)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {S.binary(S.Eq{},S.Exact{},S.within(_,S.word(k)),S.word(8n)) == S.bit(True{}) : S.Value}
  %eight : {S.bit(Nat.is_eq(k,8n)) == S.bit(_) : S.Value}
  {==}

def one(x: S.Value) -> S.Value:
  S.chain(x,+v => S.bind(S.second(v),+r =>
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},S.first(v),S.word(1n)),r)))

def decision(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
             inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool}) ->
  {E.size(E.record(xs,ys),S.word(i)) == one(D.value(xs,X.classify(xs,ys,i,S.Exact{}))) : S.Value}:
  +r = E.record(xs,ys)
  +t = S.binary(S.Eq{},S.Exact{},E.field(r,5n,S.word(i),0n),S.word(8n))
  +answer = D.value(xs,X.classify(xs,ys,i,S.Exact{}))
  %Equal.sym(S.Value,t,S.bit(True{}),kind(xs,ys,i,inside,eight)) :
    {S.choose(_,one(M.callee1(r,S.word(i))),U.no(xs,ys)) == one(answer) : S.Value}
  %Equal.sym(S.Value,M.callee1(r,S.word(i)),answer,classify(xs,ys,i)) :
    {one(_) == one(answer) : S.Value}
  {==}

def negative(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+c: D.Class,
             inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
             result: {X.classify(xs,ys,i,S.Exact{}) == D.Sized{c,zs} : D.Reply},
             other: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {E.size(E.record(xs,ys),S.word(i)) == U.no(xs,zs) : S.Value}:
  +r = X.classify(xs,ys,i,S.Exact{})
  +value = E.size(E.record(xs,ys),S.word(i))
  %Equal.sym(S.Value,value,one(D.value(xs,r)),decision(xs,ys,i,inside,eight)) :
    {_ == U.no(xs,zs) : S.Value}
  %Equal.sym(D.Reply,r,D.Sized{c,zs},result) : {one(D.value(xs,_)) == U.no(xs,zs) : S.Value}
  %Equal.sym(Bool,Nat.is_eq(D.size(c),1n),False{},other) :
    {S.apply(~S.pair,S.bit(_),E.record(xs,zs)) == U.no(xs,zs) : S.Value}
  {==}

def guarded(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+c: D.Class,
            eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
            allowed: {J.allowed(xs,ys,i) == True{} : Bool},
            result: {X.classify(xs,ys,i,S.Exact{}) == D.Sized{c,zs} : D.Reply},
            other: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {Z.miss(K.Checked{},xs,ys,i) == Z.write(zs,i,False{}) : X.Reply}:
  +k = S.cell(S.row_at(ys,i),0n)
  +r = X.classify(xs,ys,i,S.Exact{})
  +a = Z.after(K.Checked{},xs,i,r)
  +saved = Z.write(zs,i,False{})
  %Equal.sym(Bool,Nat.is_eq(k,8n),True{},eight) :
    {Bool.pick(X.Reply,_,K.allow(K.Checked{},J.allowed(xs,ys,i),a),Z.write(ys,i,False{})) == saved : X.Reply}
  %Equal.sym(Bool,J.allowed(xs,ys,i),True{},allowed) : {K.allow(K.Checked{},_,a) == saved : X.Reply}
  %Equal.sym(D.Reply,r,D.Sized{c,zs},result) : {Z.after(K.Checked{},xs,i,_) == saved : X.Reply}
  %Equal.sym(Bool,Nat.is_eq(D.size(c),1n),False{},other) :
    {Bool.pick(X.Reply,_,Z.scan(K.Checked{},xs,zs,i),saved) == saved : X.Reply}
  {==}

# All class-zero and class-two exits, with no assumption that the
# returned memo table agrees with the original rows.
def skipped(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+c: D.Class,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
            +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
            allowed: {J.allowed(xs,ys,S.bits64(id)) == True{} : Bool},
            +result: {X.classify(xs,ys,S.bits64(id),S.Exact{}) == D.Sized{c,zs} : D.Reply},
            +other: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +inside = I.inside(S.bits64(id),ys,valid)
  +i = S.bits64(id)
  +skip = negative(xs,ys,zs,i,c,inside,eight,result,other)
  (U.skipped(xs,ys,zs,id,valid,inside,fits,miss,skip),
   H.complete(xs,ys,zs,id,valid,inside,fits,miss,skip,guarded(xs,ys,zs,i,c,eight,allowed,result,other)))
