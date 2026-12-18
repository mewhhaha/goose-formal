import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeCode.bend as V
import ./ImageCode.bend as U
import ./ImageTypeCode.bend as C
import ./Target.bend as T
import ./ImageTypeExecution.bend as Program
import ./EnumImageSource.bend as Source
import ./Goose.bend as G
import ./Capture.bend as Capture
import ./EnumImageCode.bend as B
import ./EnumImageExecution.bend as Run
import ./ImageTypeOutput.bend as O

def project(+code: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            same: {code == T.code() : W.Code},
            args: {ls == K.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals}) ->
  {W.nested_queries(code,ls,m,T.queries(),R.initial(a),5n,S.put(4n,S.table(xs),S.put(5n,S.table(R.initial(a)),S.blank())),xs) ==
   Source.result(S.Modulo{m},xs,R.initial(a),i) : S.Value}:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +v = Run.run(S.Modulo{m},xs,ys,i)
  +child = C.whole(V.linked(d,n),U.linked(d,n))
  %Equal.sym(W.Code,code,T.code(),same) :
    {W.nested_queries(_,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
     Source.result(S.Modulo{m},xs,ys,i) : S.Value}
  %Run.result(S.Modulo{m},xs,ys,i) :
    {W.nested_queries(T.code(),ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == _ : S.Value}
  O.active(T.code(),B.whole(child),ls,B.params(R.owner(a,xs),i),m,xs,ys,v,
    B.linked(d,n),args,Run.execute(child,a,xs,i,m,Program.execute(a,xs,i,m,False{},W.BaseLocals{})))

def at(+code: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
       same: {code == T.code() : W.Code},rows: {ys == R.initial(a) : List<&2,List<&2,Nat>>},
       args: {ls == K.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals}) ->
  {W.nested_queries(code,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   Source.result(S.Modulo{m},xs,ys,i) : S.Value}:
  %Equal.sym(List<&2,List<&2,Nat>>,ys,R.initial(a),rows) :
    {W.nested_queries(code,ls,m,T.queries(),_,5n,S.put(4n,S.table(xs),S.put(5n,S.table(_),S.blank())),xs) ==
     Source.result(S.Modulo{m},xs,_,i) : S.Value}
  project(code,ls,a,xs,i,m,same,args)

def program(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.nested_queries(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   Source.result(S.Modulo{m},xs,ys,S.bits64(i)) : S.Value}:
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  at(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),a,xs,ys,S.bits64(i),m,{==},{==},{==})

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.nested_queries(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(Capture.tree(),Capture.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +out = Source.result(S.Modulo{m},xs,ys,S.bits64(i))
  +target = G.eval(Capture.tree(),Capture.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.nested_queries(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    out,target,program(xs,ys,i,r,d,h,e,g,m),Equal.sym(S.Value,target,out,Source.source(xs,ys,i,S.Modulo{m})))
