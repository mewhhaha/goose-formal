import Base
import ./FlatScanEntry.bend as E
import ./FlatScanKind.bend as B
import ./FlatScanMemo.bend as M
import ./FlatScanMiss.bend as N
import ./FlatScanQuery.bend as V
import ./FlatScanRule.bend as Z
import ./GuardClassify.bend as H
import ./ImageTypeRule.bend as X
import ./MemoFlagProbe.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as Y
import ./Target.bend as T
import ./Wasm.bend as W

# Both non-unit classes jump past the fields. Publish false on the
# updated receiver returned by the size query.
def skipped(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+i: Nat,+m: Nat,+n: Nat,+c: D.Class,
            +body: W.Code,+query: W.Code,+scan: W.Code,
            guard: V.Guard(a,xs,body,query,scan),
            inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
            eight: {B.kind(R.initial(a),i) == True{} : Bool},
            result: {H.answer(xs,R.initial(a),i,m) == D.Sized{c,zs} : D.Reply},
            skip: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  N.Know(R.owner(a,xs),R.initial(a),i,m,n,body,X.Flagged{False{},zs}):
  +ys = R.initial(a)
  N.dropped(a,xs,zs,i,m,n,body,
    +ls => +rec => +key =>
      +t = B.ready(R.owner(a,xs),ls)
      +f = W.limited(query,R.start(t,ys),m,n)
      V.select(a,xs,i,ls,m,n,body,query,scan,W.Jump{0n,t,R.state(zs)},guard,rec,key,inside,eight,
        call => V.jump(query,scan,t,ys,zs,m,n,
          V.no(t,zs,c,f,H.answer(xs,ys,i,m),call,result,skip))))

def lower(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+id: Nat,+m: Nat,+c: D.Class,
          +code: W.Code,+query: W.Code,+scan: W.Code,
          path: N.Bound(a,xs,id,m,code,X.Flagged{False{},zs}),
          guard: V.Guard(a,xs,B.decision(code),query,scan),
          inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
          eight: {B.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
          +result: {H.answer(xs,R.initial(a),S.bits64(id),m) == D.Sized{c,zs} : D.Reply},
          skip: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  N.End(xs,code,M.start(a,xs,id),m,Z.write(zs,S.bits64(id),False{})):
  +i = S.bits64(id)
  +ys = R.initial(a)
  %N.write(zs,i,False{}) : N.End(xs,code,M.start(a,xs,id),m,_)
  N.apply(a,xs,id,m,code,X.Flagged{False{},zs},path,
    (V.length(xs,ys,zs,i,m,c,result),
      skipped(a,xs,zs,i,m,1n+S.rows(xs),c,B.decision(code),query,scan,guard,inside,eight,result,skip)))

def negative(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+c: D.Class,
             valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
             +inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
             cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             eight: {B.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
             result: {H.answer(xs,R.initial(a),S.bits64(id),m) == D.Sized{c,zs} : D.Reply},
             skip: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  N.End(xs,E.link(xs,R.initial(a),child),M.start(a,xs,id),m,Z.write(zs,S.bits64(id),False{})):
  +ys = R.initial(a)
  +code = E.link(xs,ys,child)
  lower(a,xs,zs,id,m,c,code,B.size(code),B.fields(code),
    N.projected(a,xs,id,m,child,T.code_second(),T.code(),X.Flagged{False{},zs},{==},valid,inside,cache),
    (B.actual(xs,ys,child),V.shape(a,xs,child)),inside,eight,result,skip)
