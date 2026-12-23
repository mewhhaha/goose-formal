import Base
import ./CodeJoin.bend as J
import ./MarkTail.bend as K
import ./MarkTailMachine.bend as M
import ./MarkTailSource.bend as P
import ./MarkTwice.bend as R
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The compiled caller with the recursion as a variable. The second call
# is in the branch that a no takes.
def asking(+child: W.Code, +k: Nat, tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{k},W.Call{T.descent_index(),2n,child,tail}}}

def choice(+child: W.Code, tail: W.Code) -> W.Code:
  W.If32{W.Step{W.True32{},W.End{}},asking(child,2n,W.End{}),tail}

def keep() -> W.Code:
  W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}

def body(+child: W.Code) -> W.Code:
  asking(child,1n,choice(child,keep()))

def caller(+child: W.Code) -> W.Code:
  W.Block{body(child),W.Step{W.Get{3n},W.End{}}}

def child(n: Nat, visits: Nat) -> W.Code:
  W.descend(n,visits,T.descent_index(),T.descent_body())

def linked(+n: Nat, +visits: Nat) ->
  {W.embedded(W.embedded(T.code(),T.leaves(),n,visits),T.queries(),n,visits) == caller(child(n,visits)) : W.Code}:
  {==}

def locals(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, j: Nat, r: Nat, d: Nat, h: Nat, e: Nat, a: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{j},W.SetAt{1n,W.Long{i},W.SetAt{0n,M.owner(xs,ys,r,d,h,e,a),W.EmptyPages{}}}}

# The first call leaves its answer on the stack.
def first(+child: W.Code, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +r: Nat, +d: Nat, +h: Nat,
          +e: Nat, +a: Nat, +m: Nat, +reply: K.Reply,
          ok: {M.finish(W.exec(child,M.start(False{},M.owner(xs,ys,r,d,h,e,a),ys,i),m)) == M.end(reply) : W.Flow}) ->
  {F.path(W.exec(asking(child,1n,W.End{}),W.Run{locals(xs,ys,i,j,r,d,h,e,a),W.EmptyStack{},M.state(ys)},m)) ==
   M.into(reply,locals(xs,ys,i,j,r,d,h,e,a)) : W.Flow}:
  +ls = locals(xs,ys,i,j,r,d,h,e,a)
  +f = W.exec(child,M.start(False{},M.owner(xs,ys,r,d,h,e,a),ys,i),m)
  +back = W.resume(f,ls)
  %M.bound(reply,ls) : {F.path(W.exec(W.End{},back,m)) == _ : W.Flow}
  %ok : {F.path(W.exec(W.End{},back,m)) == M.bind(_,ls) : W.Flow}
  %M.resumed(f,ls) : {F.path(W.exec(W.End{},back,m)) == _ : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},back,m),back,F.end_limit(back,m,W.scratch(),10n)) : {F.path(_) == F.path(back) : W.Flow}
  {==}

# A yes skips the second call.
def second(+child: W.Code, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
           +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat, b: Bool, +reply: K.Reply,
           ok: {M.finish(W.exec(child,M.start(False{},M.owner(xs,ys,r,d,h,e,a),zs,j),m)) == M.end(reply) : W.Flow}) ->
  {F.path(W.exec(choice(child,W.End{}),M.into(K.Found{b,zs},locals(xs,ys,i,j,r,d,h,e,a)),m)) ==
   M.into(Bool.pick(K.Reply,b,K.Found{True{},zs},reply),locals(xs,ys,i,j,r,d,h,e,a)) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: M.returns(W.exec(child,M.start(False{},M.owner(xs,ys,r,d,h,e,a),zs,j),m),locals(xs,ys,i,j,r,d,h,e,a),reply,m,ok)

def kept(r: K.Reply, +ls: W.Locals, +m: Nat) -> {M.read(3n,W.exec(keep(),M.into(r,ls),m),m) == M.end(r) : W.Flow}:
  match r:
    case K.Failed{}: {==}
    case K.Found{b,ys}: {==}

# Run a part of the body, keep the path it takes, then go on.
def joined(+p: J.Prefix, +tail: W.Code, +f: W.Flow, +m: Nat, +g: W.Flow, ok: {F.path(W.exec(J.emit(p,W.End{}),f,m)) == g : W.Flow}) ->
  {M.read(3n,W.exec(J.emit(p,tail),f,m),m) == M.read(3n,W.exec(tail,g,m),m) : W.Flow}:
  +part = W.exec(J.emit(p,W.End{}),f,m)
  +whole = M.read(3n,W.exec(J.emit(p,tail),f,m),m)
  %ok : {whole == M.read(3n,W.exec(tail,_,m),m) : W.Flow}
  %Equal.sym(W.Flow,M.read(3n,W.exec(tail,F.path(part),m),m),M.read(3n,F.path(W.exec(tail,F.path(part),m)),m),M.reads(3n,W.exec(tail,F.path(part),m),m)) :
    {whole == _ : W.Flow}
  %F.through(tail,part,m) : {whole == M.read(3n,_,m) : W.Flow}
  %M.reads(3n,W.exec(tail,part,m),m) : {whole == _ : W.Flow}
  %J.compose(p,tail,f,m) : {whole == M.read(3n,_,m) : W.Flow}
  {==}

def chosen(b: Bool, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat) ->
  {Bool.pick(K.Reply,b,K.Found{True{},zs},K.search(1n+S.rows(zs),xs,zs,j)) == R.again(K.Found{b,zs},xs,j) : K.Reply}:
  match b:
    case True{}: {==}
    case False{}: {==}

def after(+b: Bool, +zs: List<&2,List<&2,Nat>>, +visits: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
          +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat, +size: {S.rows(zs) == S.rows(ys) : Nat}) ->
  {M.read(3n,W.exec(choice(child(1n+S.rows(ys),visits),keep()),M.into(K.Found{b,zs},locals(xs,ys,i,j,r,d,h,e,a)),m),m) ==
   M.end(R.again(K.Found{b,zs},xs,j)) : W.Flow}:
  +code = child(1n+S.rows(ys),visits)
  +ls = locals(xs,ys,i,j,r,d,h,e,a)
  +reply = K.search(1n+S.rows(ys),xs,zs,j)
  +flow = M.into(K.Found{b,zs},ls)
  +answer = Bool.pick(K.Reply,b,K.Found{True{},zs},reply)
  +whole = M.read(3n,W.exec(choice(code,keep()),flow,m),m)
  %chosen(b,zs,xs,j) : {whole == M.end(_) : W.Flow}
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),size) : {whole == M.end(Bool.pick(K.Reply,b,K.Found{True{},zs},K.search(1n+_,xs,zs,j))) : W.Flow}
  %kept(answer,ls,m) : {whole == _ : W.Flow}
  joined(J.prefix(choice(code,W.End{})),keep(),flow,m,M.into(answer,ls),
    second(code,xs,ys,zs,i,j,r,d,h,e,a,m,b,reply,
      M.deep(1n+S.rows(ys),False{},visits,xs,zs,ys,r,d,h,e,a,j,m,Equal.sym(Nat,S.rows(zs),S.rows(ys),size))))

# The table has as many rows after the first call as before it, so the
# number of rounds counted at the start is enough for the second one.
def onward(reply: K.Reply, +visits: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
           +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat, size: P.Sized(reply,S.rows(ys))) ->
  {M.read(3n,W.exec(choice(child(1n+S.rows(ys),visits),keep()),M.into(reply,locals(xs,ys,i,j,r,d,h,e,a)),m),m) ==
   M.end(R.again(reply,xs,j)) : W.Flow}:
  match reply:
    case K.Failed{}: {==}
    case K.Found{+b,+zs}: after(b,zs,visits,xs,ys,i,j,r,d,h,e,a,m,size)

def run(+visits: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
        +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat) ->
  {M.finish(W.exec(caller(child(1n+S.rows(ys),visits)),W.Run{locals(xs,ys,i,j,r,d,h,e,a),W.EmptyStack{},M.state(ys)},m)) ==
   M.end(R.result(xs,ys,i,j)) : W.Flow}:
  +n : Nat = 1n+S.rows(ys)
  +code = child(n,visits)
  +ls = locals(xs,ys,i,j,r,d,h,e,a)
  +entry : W.Flow = W.Run{ls,W.EmptyStack{},M.state(ys)}
  +reply = K.search(n,xs,ys,i)
  +whole = M.finish(W.exec(caller(code),entry,m))
  %onward(reply,visits,xs,ys,i,j,r,d,h,e,a,m,P.kept(n,xs,ys,i)) : {whole == _ : W.Flow}
  joined(J.prefix(asking(code,1n,W.End{})),choice(code,keep()),entry,m,M.into(reply,ls),
    first(code,xs,ys,i,j,r,d,h,e,a,m,reply,M.deep(n,False{},visits,xs,ys,ys,r,d,h,e,a,i,m,{==})))

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat) ->
  {W.nested_queries(W.embedded(T.code(),T.leaves(),1n+S.rows(ys),1n+S.rows(xs)),T.inputs(xs,ys,i,j,r,d,h,e,a),m,T.queries(),
     ys,1n,S.Good{K.owner(xs,ys)},xs) == K.value(xs,R.result(xs,ys,i,j)) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +visits : Nat = 1n+S.rows(xs)
  +entry : W.Flow = W.Run{locals(xs,ys,i,j,r,d,h,e,a),W.EmptyStack{},M.state(ys)}
  +flow = W.exec(caller(child(n,visits)),entry,m)
  +input : S.Value = S.Good{K.owner(xs,ys)}
  +reply = R.result(xs,ys,i,j)
  %Equal.sym(W.Code,W.embedded(W.embedded(T.code(),T.leaves(),n,visits),T.queries(),n,visits),caller(child(n,visits)),linked(n,visits)) :
    {W.revision_result(W.exec(_,entry,m),1n,input) == K.value(xs,reply) : S.Value}
  %M.outcome(reply,xs,ys) : {W.revision_result(flow,1n,input) == _ : S.Value}
  %run(visits,xs,ys,i,j,r,d,h,e,a,m) : {W.revision_result(flow,1n,input) == M.observe(_,1n,input) : S.Value}
  M.shown(flow,1n,input)
