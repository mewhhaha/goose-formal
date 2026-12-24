import Base
import ./BINDINGS.bend as N
import ./ArrayRef.bend as A
import ./ArrayRefCode.bend as Z
import ./ImageCode.bend as U
import ./ImageTypeCode.bend as C
import ./ImageTypeExecution.bend as Program
import ./ImageTypePublish.bend as Pub
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeCode.bend as V
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./Target.bend as T
import ./Wasm.bend as W

# The query does not see the second record.
def hidden(+owner: W.Slot,+receiver: W.Slot,+i: Nat,+x: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{1n,W.Unknown{},Z.args(owner,receiver,i,x,pics)}

def calling(+body: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{3n},W.Call{W.Groups{110n,21n},2n,body,W.End{}}}}

def linked(+d: Nat,+n: Nat) ->
  {W.embedded(Z.asked(Z.cut()),T.queries(),d,n) == calling(C.whole(V.linked(d,n),U.linked(d,n))) : W.Code}:
  {==}

# The callee runs with its own locals and the caller gets its own back.
def entered(+body: W.Code,+p: Nat,+cells: W.Slot,+receiver: W.Slot,+i: Nat,+x: Nat,+pics: N.Images,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {W.exec(calling(body),R.start(hidden(W.Record{p,0n,cells},receiver,i,x,pics),ys),m) ==
   W.exec(W.End{},W.resume(W.exec(body,R.start(K.params(False{},W.Record{p,0n,cells},i,N.statics(pics)),ys),m),hidden(W.Record{p,0n,cells},receiver,i,x,pics)),m) : W.Flow}:
  {==}

def shown(+r: X.Reply,+ls: W.Locals,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) ->
  {R.observe(R.project(R.bind(Pub.end(r),ls)),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: {==}

def resumed(+f: W.Flow,+ls: W.Locals,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(W.resume(f,ls),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  %Equal.sym(S.Value,W.revision_result(W.resume(f,ls),5n,S.Good{D.record(xs,ys)}),R.observe(R.finish(W.resume(f,ls)),5n,S.Good{D.record(xs,ys)}),R.result(W.resume(f,ls),5n,S.Good{D.record(xs,ys)})) :
    {_ == X.value(xs,r) : S.Value}
  %Equal.sym(W.Flow,R.finish(W.resume(f,ls)),R.project(F.path(W.resume(f,ls))),R.selected(W.resume(f,ls))) :
    {R.observe(_,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  %Equal.sym(W.Flow,F.path(W.resume(f,ls)),R.bind(R.finish(f),ls),R.resume(f,ls)) :
    {R.observe(R.project(_),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  %Equal.sym(W.Flow,R.finish(f),Pub.end(r),ok) :
    {R.observe(R.project(R.bind(_,ls)),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  shown(r,ls,xs,ys)

# Both recursive bodies stay variables while the caller runs.
def joined(+raw: W.Code,+body: W.Code,+owner: W.Slot,+p: Nat,+cells: W.Slot,+receiver: W.Slot,+i: Nat,+x: Nat,+pics: N.Images,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+r: X.Reply,
           same: {raw == calling(body) : W.Code},+shape: {owner == W.Record{p,0n,cells} : W.Slot},
           ok: {R.finish(W.exec(body,R.start(K.params(False{},owner,i,N.statics(pics)),ys),m)) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(W.exec(raw,R.start(hidden(owner,receiver,i,x,pics),ys),m),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +ls = hidden(W.Record{p,0n,cells},receiver,i,x,pics)
  +f = W.exec(body,R.start(K.params(False{},W.Record{p,0n,cells},i,N.statics(pics)),ys),m)
  %Equal.sym(W.Slot,owner,W.Record{p,0n,cells},shape) :
    {W.revision_result(W.exec(raw,R.start(hidden(_,receiver,i,x,pics),ys),m),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  %Equal.sym(W.Code,raw,calling(body),same) : {W.revision_result(W.exec(_,R.start(ls,ys),m),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  %Equal.sym(W.Flow,W.exec(calling(body),R.start(ls,ys),m),W.exec(W.End{},W.resume(f,ls),m),entered(body,p,cells,receiver,i,x,pics,ys,m)) :
    {W.revision_result(_,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  %Equal.sym(W.Flow,W.exec(W.End{},W.resume(f,ls),m),W.resume(f,ls),F.end_in(W.resume(f,ls),m,W.scratch())) :
    {W.revision_result(_,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  resumed(f,ls,r,xs,ys,(%shape : {R.finish(W.exec(body,R.start(K.params(False{},_,i,N.statics(pics)),ys),m)) == Pub.end(r) : W.Flow} ok))

def cells(s: W.Slot) -> W.Slot:
  match s:
    case W.Record{_,_,c}: c
    case _: W.Unknown{}

def owner(+r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> W.Slot:
  R.owner(R.Header{r,d,h,e,g,ys},xs)

# The code and its locals are variables here, so stating the model does
# not run it.
def active(+code: W.Code,+ls: W.Locals,+body: W.Code,+owner: W.Slot,+p: Nat,+cells: W.Slot,+receiver: W.Slot,+i: Nat,+x: Nat,+pics: N.Images,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+r: X.Reply,
           same: {W.embedded(code,T.queries(),1n+S.rows(ys),1n+S.rows(xs)) == calling(body) : W.Code},+shape: {owner == W.Record{p,0n,cells} : W.Slot},
           args: {ls == hidden(owner,receiver,i,x,pics) : W.Locals},
           ok: {R.finish(W.exec(body,R.start(K.params(False{},owner,i,N.statics(pics)),ys),m)) == Pub.end(r) : W.Flow}) ->
  {W.nested_queries(code,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == X.value(xs,r) : S.Value}:
  %Equal.sym(W.Locals,ls,hidden(owner,receiver,i,x,pics),args) : {W.nested_queries(code,_,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == X.value(xs,r) : S.Value}
  joined(W.embedded(code,T.queries(),1n+S.rows(ys),1n+S.rows(xs)),body,owner,p,cells,receiver,i,x,pics,xs,ys,m,r,same,shape,ok)

def projected(+a: R.ABI,+receiver: W.Slot,+i: Nat,+x: Nat,+pics: N.Images,+xs: List<&2,List<&2,Nat>>,+m: Nat) ->
  {W.nested_queries(Z.asked(Z.cut()),hidden(R.owner(a,xs),receiver,i,x,pics),m,T.queries(),R.initial(a),5n,S.put(4n,S.table(xs),S.put(5n,S.table(R.initial(a)),S.blank())),xs) == X.value(xs,X.run(S.Modulo{m},xs,R.initial(a),i)) : S.Value}:
  active(Z.asked(Z.cut()),hidden(R.owner(a,xs),receiver,i,x,pics),C.whole(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),U.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs))),
    R.owner(a,xs),R.addr(a,0n),cells(R.owner(a,xs)),receiver,i,x,pics,xs,R.initial(a),m,X.run(S.Modulo{m},xs,R.initial(a),i),
    linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),{==},{==},Program.execute(a,xs,i,m,False{},N.statics(pics)))

# Any code, receiver and rows that are those of the caller.
def asks(+code: W.Code,+ls: W.Locals,+a: R.ABI,+receiver: W.Slot,+i: Nat,+x: Nat,+pics: N.Images,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,
         same: {code == Z.asked(Z.cut()) : W.Code},args: {ls == hidden(R.owner(a,xs),receiver,i,x,pics) : W.Locals},rows: {ys == R.initial(a) : List<&2,List<&2,Nat>>}) ->
  {W.nested_queries(code,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == X.value(xs,X.run(S.Modulo{m},xs,ys,i)) : S.Value}:
  %Equal.sym(W.Code,code,Z.asked(Z.cut()),same) : {W.nested_queries(_,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == X.value(xs,X.run(S.Modulo{m},xs,ys,i)) : S.Value}
  %Equal.sym(W.Locals,ls,hidden(R.owner(a,xs),receiver,i,x,pics),args) : {W.nested_queries(Z.asked(Z.cut()),_,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == X.value(xs,X.run(S.Modulo{m},xs,ys,i)) : S.Value}
  %Equal.sym(List<&2,List<&2,Nat>>,ys,R.initial(a),rows) : {W.nested_queries(Z.asked(Z.cut()),hidden(R.owner(a,xs),receiver,i,x,pics),m,T.queries(),_,5n,S.put(4n,S.table(xs),S.put(5n,S.table(_),S.blank())),xs) == X.value(xs,X.run(S.Modulo{m},xs,_,i)) : S.Value}
  projected(a,receiver,i,x,pics,xs,m)

def picks(r: X.Reply,+yes: S.Value,+no: S.Value,+xs: List<&2,List<&2,Nat>>) ->
  {W.queried_result(X.value(xs,r),yes,no) == A.selected(r,xs,yes,no) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},zs}: {==}

# The reply of the query selects one of the two writers.
def selects(+r: X.Reply,+found: S.Value,+one: S.Value,+two: S.Value,+yes: S.Value,+no: S.Value,+xs: List<&2,List<&2,Nat>>,
            a: {found == X.value(xs,r) : S.Value},b: {one == yes : S.Value},c: {two == no : S.Value}) ->
  {W.queried_result(found,one,two) == A.selected(r,xs,yes,no) : S.Value}:
  %Equal.sym(S.Value,found,X.value(xs,r),a) : {W.queried_result(_,one,two) == A.selected(r,xs,yes,no) : S.Value}
  %Equal.sym(S.Value,one,yes,b) : {W.queried_result(X.value(xs,r),_,two) == A.selected(r,xs,yes,no) : S.Value}
  %Equal.sym(S.Value,two,no,c) : {W.queried_result(X.value(xs,r),yes,_) == A.selected(r,xs,yes,no) : S.Value}
  picks(r,yes,no,xs)
