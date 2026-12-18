import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./Target.bend as T
import ./ImageTypePublish.bend as Pub

def observe(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(Pub.end(r),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),Pub.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      observe(r,xs,ys)))

def linked(+raw: W.Code,+body: W.Code,+entry: W.Flow,+m: Nat,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           same: {raw == body : W.Code},ok: {R.finish(W.exec(body,entry,m)) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(W.exec(raw,entry,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == X.value(xs,r) : S.Value}:
  %Equal.sym(W.Code,raw,body,same) :
    {W.revision_result(W.exec(_,entry,m),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  publish(W.exec(body,entry,m),r,xs,ys,ok)

# Keep the raw quote, frame and table abstract until their respective
# equalities are in place. Otherwise conversion unfolds both recursive
# Wasm bodies when comparing equivalent presentations of the receiver.
def active(+code: W.Code,+body: W.Code,+ls: W.Locals,+frame: W.Locals,+m: Nat,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
           same: {W.embedded(code,T.queries(),1n+S.rows(ys),1n+S.rows(xs)) == body : W.Code},
           args: {ls == frame : W.Locals},
           ok: {R.finish(W.exec(body,R.start(frame,ys),m)) == Pub.end(r) : W.Flow}) ->
  {W.nested_queries(code,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   X.value(xs,r) : S.Value}:
  %Equal.sym(W.Locals,ls,frame,args) :
    {W.nested_queries(code,_,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
     X.value(xs,r) : S.Value}
  linked(W.embedded(code,T.queries(),1n+S.rows(ys),1n+S.rows(xs)),body,R.start(frame,ys),m,r,xs,ys,same,ok)
