import Base
import ./ByteCallCode.bend as C
import ./ByteCallFlow.bend as F
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./FrameOwner.bend as M
import ./RecordImage.bend as X
import ./RecordImageCode.bend as O
import ./RecordImageHead.bend as E
import ./RecordImageStore.bend as K
import ./RecordImageTurn.bend as V
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The linked program is a chain of levels, one for each type row and
# one more. Every level has the same two callees besides the next one.
def chain(d: Nat,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  match d:
    case 0n: W.exhausted()
    case 1n+k: O.level(O.query(xs),O.setter(),chain(k,xs))

def linked(d: Nat,+depth: Nat,+xs: List<&2,List<&2,Nat>>) ->
  {W.descend(d,1n+S.rows(xs),Target.recursion(),O.program(depth,1n+S.rows(xs))) == chain(d,xs) : W.Code}:
  match d:
    case 0n: {==}
    case 1n+ +k:
      +next = W.descend(k,1n+S.rows(xs),Target.recursion(),O.program(depth,1n+S.rows(xs)))
      %linked(k,depth,xs) :
        {W.relink_as(O.program(depth,1n+S.rows(xs)),Target.recursion(),2n,next,1n+S.rows(xs)) == O.level(O.query(xs),O.setter(),_) : W.Code}
      O.linked(depth,1n+S.rows(xs),next)

def deep(d: Nat,+root: Bool,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat,
         +length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {C.observe(xs,W.exec(chain(d,xs),C.start(E.args(root,T.owner(a,xs),j,f),ys),m)) == X.look(d,V.rule(m),xs,ys,j,f) : S.Value}:
  match d:
    case 0n: {==}
    case 1n+ +k: V.level(root,a,xs,ys,j,f,m,chain(k,xs),k,length,+zs => fits => deep(k,False{},a,xs,zs,M.after(xs,zs,j),f,m,fits))

def value(f: W.Flow,key: Nat,record: S.Value) -> S.Value:
  match f:
    case W.Run{ls,s,st}: W.revision_value(s,st,key,record)
    case _: S.Fault{}

def shown(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,r: H.Reply,+ls: W.Locals) ->
  {value(F.shut(r,ls),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == H.value(xs,r) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{b,zs}: {==}

# The host reads what a caller of the same code would read.
def read(+f: W.Flow,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+r: H.Reply,+key: Nat,+record: S.Value,
         ok: {C.observe(xs,f) == H.value(xs,r) : S.Value}) ->
  {W.revision_result(f,key,record) == value(G.path(W.resume(f,ls)),key,record) : S.Value}:
  match f:
    case W.Fork{True{},x,y}: read(x,xs,ls,r,key,record,ok)
    case W.Fork{False{},x,y}: read(y,xs,ls,r,key,record,ok)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{x,st}: F.odd({S.Fault{} == value(W.Run{ls,W.Push{x,W.EmptyStack{}},st},key,record) : S.Value},xs,r,ok)
    case W.Trap{}: {==}

# The programs, the registers and the outcome stay variables here, so
# that no step unfolds them.
def finished(+code: W.Code,+target: W.Immediate,+levels: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +given: W.Locals,+ls: W.Locals,+out: S.Value,+old: S.Value,+m: Nat,+record: S.Value,
             same: {W.descend(1n+S.rows(ys),1n+S.rows(xs),target,code) == levels : W.Code},entry: {given == ls : W.Locals},
             end: {out == old : S.Value},+shape: {out == H.value(xs,M.reply(out)) : S.Value},
             seen: {C.observe(xs,W.exec(levels,C.start(ls,ys),m)) == out : S.Value},
             last: {value(F.shut(M.reply(out),ls),5n,record) == H.value(xs,M.reply(out)) : S.Value}) ->
  {W.recursive(code,given,m,target,ys,5n,record,xs) == old : S.Value}:
  +reply = M.reply(out)
  +start = C.start(ls,ys)
  +flow = W.exec(levels,start,m)
  +seen : {C.observe(xs,flow) == H.value(xs,reply) : S.Value} = Equal.trans(S.Value,C.observe(xs,flow),out,H.value(xs,reply),seen,shape)
  %end : {W.recursive(code,given,m,target,ys,5n,record,xs) == _ : S.Value}
  %Equal.sym(W.Locals,given,ls,entry) : {W.recursive(code,_,m,target,ys,5n,record,xs) == out : S.Value}
  %Equal.sym(W.Code,W.descend(1n+S.rows(ys),1n+S.rows(xs),target,code),levels,same) :
    {W.revision_result(W.exec(_,start,m),5n,record) == out : S.Value}
  Equal.trans(S.Value,W.revision_result(flow,5n,record),value(G.path(W.resume(flow,ls)),5n,record),out,
    read(flow,xs,ls,reply,5n,record,seen),
    Equal.trans(S.Value,value(G.path(W.resume(flow,ls)),5n,record),value(F.shut(reply,ls),5n,record),out,
      %F.resumed(flow,xs,ls,reply,seen) : {value(G.path(W.resume(flow,ls)),5n,record) == value(_,5n,record) : S.Value}
      {==},
      Equal.trans(S.Value,value(F.shut(reply,ls),5n,record),H.value(xs,reply),out,last,Equal.sym(S.Value,out,H.value(xs,reply),shape))))

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.recursive(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),Target.inputs(xs,ys,i,f,r,d,h,e,g),m,
     Target.recursion(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == X.run(M.Plain{S.Modulo{m}},xs,ys,S.bits64(i),f) : S.Value}:
  finished(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),Target.recursion(),chain(1n+S.rows(ys),xs),xs,ys,
    Target.inputs(xs,ys,i,f,r,d,h,e,g),E.args(True{},T.owner(T.At{r,d,h,e,g,ys},xs),S.bits64(i),f),
    X.look(1n+S.rows(ys),V.rule(m),xs,ys,S.bits64(i),f),X.run(M.Plain{S.Modulo{m}},xs,ys,S.bits64(i),f),m,
    S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),
    linked(1n+S.rows(ys),S.rows(ys),xs),{==},{==},
    M.answered(xs,S.rows(ys),X.look(1n+S.rows(ys),V.rule(m),xs,ys,S.bits64(i),f),X.proper(1n+S.rows(ys),V.rule(m),xs,ys,S.bits64(i),f)),
    deep(1n+S.rows(ys),True{},T.At{r,d,h,e,g,ys},xs,ys,S.bits64(i),f,m,{==}),
    shown(xs,ys,M.reply(X.look(1n+S.rows(ys),V.rule(m),xs,ys,S.bits64(i),f)),E.args(True{},T.owner(T.At{r,d,h,e,g,ys},xs),S.bits64(i),f)))
