import Base
import ./Capture.bend as C
import ./FlatScanMemoSource.bend as Q
import ./FlatScanPlain.bend as P
import ./FlatScanPlainWrap.bend as B
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./FlatScanSkip.bend as U
import ./FlatScanWalk.bend as H
import ./FlatScanWrap.bend as W
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as I
import ./TailRule.bend as K

# The plain wrapping rule uses the same rows and visit budget, with
# the caller's modulus at every nested classification and field read.
def mode(m: Nat) -> K.Mode:
  K.Plain{S.Modulo{m}}

def choose(+live: Bool,+r: X.Reply,+out: X.Reply,
           yes: {live == True{} : Bool}) ->
  {Bool.pick(X.Reply,live,r,out) == r : X.Reply}:
  %Equal.sym(Bool,live,True{},yes) : {Bool.pick(X.Reply,_,r,out) == r : X.Reply}
  {==}

def classified(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,+c: D.Class,
               eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
               result: {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{c,zs} : D.Reply}) ->
  {Z.miss(mode(m),xs,ys,i) == Z.after(mode(m),xs,i,D.Sized{c,zs}) : X.Reply}:
  +k = S.cell(S.row_at(ys,i),0n)
  +r = X.classify(xs,ys,i,S.Modulo{m})
  +q = Z.after(mode(m),xs,i,r)
  +out = Z.after(mode(m),xs,i,D.Sized{c,zs})
  %Equal.sym(X.Reply,Z.miss(mode(m),xs,ys,i),q,choose(Nat.is_eq(k,8n),q,Z.write(ys,i,False{}),eight)) :
    {_ == out : X.Reply}
  %Equal.sym(D.Reply,r,D.Sized{c,zs},result) : {Z.after(mode(m),xs,i,_) == out : X.Reply}
  {==}

def join(+xs: K.Rows(),+a: X.Reply,+b: X.Reply,+v: S.Value,+src: S.Value,
         miss: {v == X.value(xs,a) : S.Value},
         next: {a == b : X.Reply},
         final: {src == X.value(xs,b) : S.Value}) ->
  {v == src : S.Value}:
  %Equal.sym(S.Value,v,X.value(xs,a),miss) : {_ == src : S.Value}
  %Equal.sym(X.Reply,a,b,next) : {X.value(xs,_) == src : S.Value}
  Equal.sym(S.Value,src,X.value(xs,b),final)

def complete(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+r: X.Reply,
             valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             rule: {Z.miss(mode(m),xs,ys,S.bits64(id)) == r : X.Reply},
             source: {G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) == X.value(xs,r) : S.Value}) ->
  {X.value(xs,Z.run(mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +i = S.bits64(id)
  +q = Z.miss(mode(m),xs,ys,i)
  +v = X.value(xs,Z.run(mode(m),xs,ys,i))
  join(xs,q,r,v,G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}),
    U.missing(xs,ys,v,X.value(xs,q),Q.rule(mode(m),xs,ys,i,None{},valid,inside,{==},miss)),rule,source)

def other(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,
          fail: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == False{} : Bool}) ->
  {Z.miss(mode(m),xs,ys,i) == Z.write(ys,i,False{}) : X.Reply}:
  +k = S.cell(S.row_at(ys,i),0n)
  +r = Z.after(mode(m),xs,i,X.classify(xs,ys,i,S.Modulo{m}))
  +out = Z.write(ys,i,False{})
  %Equal.sym(Bool,Nat.is_eq(k,8n),False{},fail) : {Bool.pick(X.Reply,_,r,out) == out : X.Reply}
  {==}

def non_struct(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
               +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
               +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
               +fail: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == False{} : Bool}) ->
  {X.value(xs,Z.run(mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +i = S.bits64(id)
  +inside = I.inside(i,ys,valid)
  complete(xs,ys,id,m,Z.write(ys,i,False{}),valid,inside,miss,other(xs,ys,i,m,fail),
    W.non_struct(xs,ys,id,m,valid,inside,miss,fail))

def negative(+xs: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,+c: D.Class,
             skip: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {Z.after(mode(m),xs,i,D.Sized{c,zs}) == Z.write(zs,i,False{}) : X.Reply}:
  +out = Z.write(zs,i,False{})
  %Equal.sym(Bool,Nat.is_eq(D.size(c),1n),False{},skip) :
    {Bool.pick(X.Reply,_,Z.scan(mode(m),xs,zs,i),out) == out : X.Reply}
  {==}

def still(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,+c: D.Class,
          present: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          result: {X.classify(xs,ys,i,S.Modulo{m}) == D.Sized{c,zs} : D.Reply}) ->
  {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),P.current(xs,ys,zs,i,S.Modulo{m},c,result)) :
    {Nat.is_lt(i,_) == True{} : Bool}
  present

def skipped(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+c: D.Class,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
            +result: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Sized{c,zs} : D.Reply},
            +skip: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {X.value(xs,Z.run(mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +i = S.bits64(id)
  +out = Z.write(zs,i,False{})
  +inside = I.inside(i,ys,valid)
  +present = still(xs,ys,zs,i,m,c,inside,result)
  +next = Z.after(mode(m),xs,i,D.Sized{c,zs})
  complete(xs,ys,id,m,out,valid,inside,miss,
    Equal.trans(X.Reply,Z.miss(mode(m),xs,ys,i),next,out,
      classified(xs,ys,zs,i,m,c,eight,result),negative(xs,zs,i,m,c,skip)),
    W.skipped(xs,ys,zs,id,m,valid,inside,present,miss,W.negative(xs,ys,zs,id,m,c,inside,eight,result,skip)))

def scan(+xs: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,
         present: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool},
         actual: {Nat.is_lt(R.declaration(zs,i),S.rows(xs)) == True{} : Bool}) ->
  {Z.after(mode(m),xs,i,D.Sized{D.Class1{},zs}) ==
    Z.finish(i,Z.walk(1n+S.rows(xs),mode(m),xs,zs,R.first(xs,zs,i),False{})) : X.Reply}:
  +a = Z.walk(1n+S.rows(xs),mode(m),xs,zs,R.first(xs,zs,i),False{})
  P.choose(Nat.is_lt(i,S.rows(zs)),Nat.is_lt(R.declaration(zs,i),S.rows(xs)),Z.finish(i,a),present,actual)

def scanned(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
            +result: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply},
            +actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
            ok: {H.simple(1n+S.rows(xs),xs,zs,R.first(xs,zs,S.bits64(id))) == True{} : Bool}) ->
  {X.value(xs,Z.run(mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +i = S.bits64(id)
  +out = Z.finish(i,Z.walk(1n+S.rows(xs),mode(m),xs,zs,R.first(xs,zs,i),False{}))
  +inside = I.inside(i,ys,valid)
  +present = still(xs,ys,zs,i,m,D.Class1{},inside,result)
  +next = Z.after(mode(m),xs,i,D.Sized{D.Class1{},zs})
  complete(xs,ys,id,m,out,valid,inside,miss,
    Equal.trans(X.Reply,Z.miss(mode(m),xs,ys,i),next,out,
      classified(xs,ys,zs,i,m,D.Class1{},eight,result),scan(xs,zs,i,m,present,actual)),
    B.captured(xs,ys,zs,id,m,mode(m),valid,inside,present,miss,eight,result,actual,ok))
