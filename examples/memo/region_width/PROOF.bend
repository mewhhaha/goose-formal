import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FlagField.bend as F
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as I
import ./LAWS.bend as L
import ./MemoRows.bend as H
import ./Model.bend as M
import ./RegionCache.bend as K
import ./RegionCacheFrame.bend as A
import ./RegionGraph.bend as J
import ./RegionGraphTotal.bend as T
import ./RegionModel.bend as P
import ./RegionRule.bend as R
import ./RegionSource.bend as Z
import ./Requires.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./Token.bend as V

def L.width(xs,ys,id):
  P.exact(xs,ys,id)

def work(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> K.Reply:
  P.after(I.fields(xs,ys),xs,i,X.run(S.Exact{},xs,ys,i))

def key(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))

def route(+ys: List<&2,List<&2,Nat>>,+i: Nat,out: Bool,valid: Bool,hit: Bool,r: K.Reply) -> K.Reply:
  Bool.pick(K.Reply,out,K.Width{0n,ys},Bool.pick(K.Reply,valid,
    Bool.pick(K.Reply,hit,K.Width{K.cached(ys,i),ys},K.write(S.Exact{},i,r)),K.Failed{}))

def L.outside(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +end = K.value(xs,K.Width{0n,ys})
  %Equal.sym(S.Value,M.run(xs,ys,id),R.result(S.Exact{},xs,ys,i),L.width(xs,ys,id)) : {_ == end : S.Value}
  %Equal.sym(Bool,X.outside(i,ys),True{},out) :
    {K.value(xs,route(ys,i,_,key(ys,i),K.hit(ys,i),work(xs,ys,i))) == end : S.Value}
  {==}

def L.cached(xs,ys,id,inside,valid,hit):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +r = work(xs,ys,i)
  +end = K.value(xs,K.Width{K.cached(ys,i),ys})
  %Equal.sym(S.Value,M.run(xs,ys,id),R.result(S.Exact{},xs,ys,i),L.width(xs,ys,id)) : {_ == end : S.Value}
  %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
    {K.value(xs,route(ys,i,_,key(ys,i),K.hit(ys,i),r)) == end : S.Value}
  %Equal.sym(Bool,key(ys,i),True{},valid) :
    {K.value(xs,route(ys,i,False{},_,K.hit(ys,i),r)) == end : S.Value}
  %Equal.sym(Bool,K.hit(ys,i),True{},hit) :
    {K.value(xs,route(ys,i,False{},True{},_,r)) == end : S.Value}
  {==}

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
            ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {J.allowed(xs,ys,S.bits64(id)) == True{} : Bool}:
  +b = J.allowed(xs,ys,S.bits64(id))
  V.enabled(True{},b,V.yes(S.bit(b),ok))

def Output(+xs: List<&2,List<&2,Nat>>,v: S.Value) -> Type:
  (&w:Nat -> (&zs:List<&2,List<&2,Nat>> -> {v == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value}))

def observe(+xs: List<&2,List<&2,Nat>>,+v: S.Value,+r: K.Reply,ok: T.Good(r),
            same: {v == K.value(xs,r) : S.Value}) -> Output(xs,v):
  match r:
    case K.Failed{}: match ok:
    case K.Width{+w,+zs}: (w,zs,same)

def L.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  observe(xs,M.run(xs,ys,id),T.reply(xs,ys,i),T.total(xs,ys,i,allowed(xs,ys,id,ok)),L.width(xs,ys,id))

def Published(+xs: List<&2,List<&2,Nat>>,+i: Nat,v: S.Value) -> Type:
  (&w:Nat -> (&zs:List<&2,List<&2,Nat>> ->
    {v == K.value(xs,K.Width{w,K.changed(zs,i,w)}) : S.Value} &
    {S.cell(S.row_at(K.changed(zs,i,w),i),27n) == B.low(32n,w) : Nat} &
    {H.bits(K.changed(zs,i,w),i) == B.value(F.marked(20n,11n,H.bits(K.prepared(zs,i),i))) : Nat} &
    {K.hit(K.changed(zs,i,w),i) == True{} : Bool} &
    {K.cached(K.changed(zs,i,w),i) == B.extend(31n,32n,B.low(32n,w)) : Nat} &
    {K.cached(K.changed(zs,i,w),i) == w : Nat}))

def Returns(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Empty
    case S.Good{a}: Unit

def success(+xs: List<&2,List<&2,Nat>>,+v: S.Value,proof: Output(xs,v)) -> Returns(v):
  (+w,+zs,same) = proof
  %Equal.sym(S.Value,v,S.Good{S.Pair{S.Word{w},D.record(xs,zs)}},same) : Returns(_)
  Unit{}

def saved(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,
          +inside: Bool,+fits: Bool,post: {Nat.is_lt(i,S.rows(zs)) == inside : Bool},
          width: {D.valid_key(S.Exact{},w) == fits : Bool},
          ok: Returns(K.value(xs,Bool.pick(K.Reply,Bool.and(inside,fits),K.Width{w,K.changed(zs,i,w)},K.Failed{})))) ->
  Published(xs,i,K.value(xs,Bool.pick(K.Reply,Bool.and(inside,fits),K.Width{w,K.changed(zs,i,w)},K.Failed{}))):
  match inside fits:
    case False{} _: match ok:
    case True{} False{}: match ok:
    case True{} True{}:
      +yes = post
      (w,zs,{==},A.raw(zs,i,w,yes),A.flags(zs,i,w,yes),A.hit(zs,i,w,yes),A.readback(zs,i,w,yes),A.exact(zs,i,w,yes,width))

def written(+xs: List<&2,List<&2,Nat>>,+i: Nat,+valid: Bool,+r: K.Reply,
            ok: Returns(K.value(xs,Bool.pick(K.Reply,valid,K.write(S.Exact{},i,r),K.Failed{})))) ->
  Published(xs,i,K.value(xs,Bool.pick(K.Reply,valid,K.write(S.Exact{},i,r),K.Failed{}))):
  match valid r:
    case False{} _: match ok:
    case True{} K.Failed{}: match ok:
    case True{} K.Width{+w,+zs}:
      saved(xs,zs,i,w,Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},w),{==},{==},ok)

def published(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +out: Bool,+hit: Bool,+r: K.Reply,+inside: {out == False{} : Bool},+cold: {hit == False{} : Bool},
              ok: Returns(K.value(xs,route(ys,i,out,key(ys,i),hit,r)))) ->
  Published(xs,i,K.value(xs,route(ys,i,out,key(ys,i),hit,r))):
  %Equal.sym(Bool,out,False{},inside) :
    Published(xs,i,K.value(xs,route(ys,i,_,key(ys,i),hit,r)))
  %Equal.sym(Bool,hit,False{},cold) :
    Published(xs,i,K.value(xs,route(ys,i,False{},key(ys,i),_,r)))
  written(xs,i,key(ys,i),r,
    %cold : Returns(K.value(xs,route(ys,i,False{},key(ys,i),_,r)))
    %inside : Returns(K.value(xs,route(ys,i,_,key(ys,i),hit,r)))
    ok)

def publication(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: S.Value,
                inside: {X.outside(i,ys) == False{} : Bool},cold: {K.hit(ys,i) == False{} : Bool},
                +same: {v == R.result(S.Exact{},xs,ys,i) : S.Value},output: Output(xs,v)) ->
  Published(xs,i,v):
  %Equal.sym(S.Value,v,R.result(S.Exact{},xs,ys,i),same) : Published(xs,i,_)
  published(xs,ys,i,X.outside(i,ys),K.hit(ys,i),work(xs,ys,i),inside,cold,
    %same : Returns(_) success(xs,v,output))

def L.published(xs,ys,id,ok,inside,cold):
  +xs = xs
  +ys = ys
  +id = id
  publication(xs,ys,S.bits64(id),M.run(xs,ys,id),inside,cold,L.width(xs,ys,id),L.succeeds(xs,ys,id,ok))

def answer(+xs: List<&2,List<&2,Nat>>,+v: S.Value,proof: Output(xs,v)) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (+w,+zs,same) = proof
  (S.Pair{S.Word{w},D.record(xs,zs)},same)

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  answer(xs,M.run(xs,ys,id),L.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[],0n,{==})

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +actual = G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})
  +out = R.result(S.Exact{},xs,ys,S.bits64(i))
  Equal.trans(S.Value,M.run(xs,ys,i),out,actual,P.exact(xs,ys,i),
    Equal.sym(S.Value,actual,out,Z.source(S.Exact{},xs,ys,i)))
