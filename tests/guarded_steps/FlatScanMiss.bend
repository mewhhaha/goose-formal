import Base
import ./CodeJoin.bend as J
import ./FlatScanBare.bend as A
import ./FlatScanCached.bend as U
import ./FlatScanEntry.bend as E
import ./FlatScanKind.bend as B
import ./FlatScanMemo.bend as M
import ./FlatScanRule.bend as Z
import ./FlatScanStore.bend as H
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as N
import ./MemoFlagProbe.bend as Q
import ./MemoFlagPublish.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./TailRule.bend as Y
import ./Target.bend as T
import ./Wasm.bend as W

# On a miss the initial Boolean is false. The block beginning with
# the kind test may change it and the table before the inlined setter.
def rest(c: W.Code,t: W.Code) -> W.Code:
  W.Step{W.False32{},W.Step{W.Mask32{},W.Step{W.And32{},W.Step{W.Set{3n},W.Block{c,t}}}}}

def reset(ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Flag{False{}},ls}

def saved(body: W.Code,ls: W.Locals,ys: Y.Rows(),m: Nat,n: Nat) -> W.Flow:
  W.leave(W.limited(body,R.start(reset(ls),ys),m,n))

# Keep the tail opaque while the setup instructions and nested block
# run. This equality holds before the caller observes or publishes it.
def setup(+body: W.Code,+tail: W.Code,+ls: W.Locals,+ys: Y.Rows(),+m: Nat,+n: Nat) ->
  {W.limited(rest(body,tail),R.start(ls,ys),m,n) == W.limited(tail,saved(body,ls,ys,m,n),m,n) : W.Flow}:
  {==}

def Split(c: W.Code,body: W.Code) -> Data:
  {M.rest(c) == rest(body,H.tail()) : W.Code}

def Last(c: W.Code) -> Data:
  {U.last(c) == P.last() : W.Code}

def Link(c: W.Code,xs: Y.Rows(),ys: Y.Rows(),child: W.Code,t: W.Code) -> Data:
  {c == M.attach(xs,ys,child,t) : W.Code}

def End(+xs: Y.Rows(),c: W.Code,entry: W.Flow,m: Nat,r: X.Reply) -> Data:
  {R.finish(W.limited(c,entry,m,1n+S.rows(xs))) == P.end(r) : W.Flow}

def shape(+xs: Y.Rows(),+ys: Y.Rows(),+child: W.Code,+t: W.Code) ->
  Split(M.attach(xs,ys,child,t),B.decision(M.attach(xs,ys,child,t))):
  {==}

def use(+ls: W.Locals,+ys: Y.Rows(),+m: Nat,+n: Nat,+body: W.Code,+c: W.Code,
        +tail: W.Code,+z: W.Code,+out: W.Flow,
        code: {M.rest(c) == rest(body,tail) : W.Code},
        last: {U.last(c) == z : W.Code},
        done: {R.finish(W.limited(z,W.leave(W.limited(tail,saved(body,ls,ys,m,n),m,n)),m,n)) == out : W.Flow}) ->
  {R.finish(M.finish(m,n,c,R.start(ls,ys))) == out : W.Flow}:
  +f = R.start(ls,ys)
  %Equal.sym(W.Code,M.rest(c),rest(body,tail),code) :
    {R.finish(W.limited(U.last(c),W.leave(W.limited(_,f,m,n)),m,n)) == out : W.Flow}
  %Equal.sym(W.Code,U.last(c),z,last) :
    {R.finish(W.limited(_,W.leave(W.limited(rest(body,tail),f,m,n)),m,n)) == out : W.Flow}
  +v = saved(body,ls,ys,m,n)
  %Equal.sym(W.Flow,W.limited(rest(body,tail),f,m,n),W.limited(tail,v,m,n),
      setup(body,tail,ls,ys,m,n)) :
    {R.finish(W.limited(z,W.leave(_),m,n)) == out : W.Flow}
  done

# Show how a false kind test leaves the entire state intact and keeps
# the original receiver, key and false Boolean live.
def live(+p: W.Slot,+ls: W.Locals,+i: Nat,+ys: Y.Rows(),
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {L.look(R.start(B.ready(p,reset(ls)),ys)) == N.goal(p,i,X.Flagged{False{},ys}) : L.View}:
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {L.LiveSize{_,W.get(ls,1n),W.Flag{False{}},R.state(ys)} == N.goal(p,i,X.Flagged{False{},ys}) : L.View}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {L.LiveSize{p,_,W.Flag{False{}},R.state(ys)} == N.goal(p,i,X.Flagged{False{},ys}) : L.View}
  {==}

# The whole decision between probe and write may run its own children.
# Their contract returns the live Boolean, receiver, key and revised rows.
def Know(+p: W.Slot,+ys: Y.Rows(),+i: Nat,+m: Nat,+n: Nat,+body: W.Code,+r: X.Reply) -> Type:
  @+ls: W.Locals ->
  @+rec: {W.get(ls,0n) == p : W.Slot} ->
  @+key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @+base: {W.shared(ls) == W.BaseLocals{} : W.Locals} ->
  {L.look(saved(body,ls,ys,m,n)) == N.goal(p,i,r) : L.View}

def missed(+a: R.ABI,+xs: Y.Rows(),+i: Nat,+f: W.Flow,+m: Nat,+n: Nat,+c: W.Code,+body: W.Code,+r: X.Reply,
           shape: {M.rest(c) == rest(body,H.tail()) : W.Code},
           last: {U.last(c) == P.last() : W.Code},
           selected: K.Holds(K.NeedSize{R.owner(a,xs),W.Long{i},R.state(R.initial(a))},f),
           base: {A.bare(f) == True{} : Bool},
           decide: Know(R.owner(a,xs),R.initial(a),i,m,n,body,r),length: N.length(a,r)) ->
  {R.finish(M.finish(m,n,c,f)) == P.end(N.commit(6n,i,r)) : W.Flow}:
  (raw,rec,key) = selected
  +same : {f == R.start(K.frame(f),R.initial(a)) : W.Flow} = raw
  +ls = K.frame(f)
  %Equal.sym(W.Flow,f,R.start(ls,R.initial(a)),same) :
    {R.finish(M.finish(m,n,c,_)) == P.end(N.commit(6n,i,r)) : W.Flow}
  +v = saved(body,ls,R.initial(a),m,n)
  use(ls,R.initial(a),m,n,body,c,H.tail(),P.last(),P.end(N.commit(6n,i,r)),shape,last,
    H.leave(a,xs,i,v,m,n,r,decide(ls,rec,key,A.live(f,ls,R.initial(a),same,base)),length))

def resume(+m: Nat,+n: Nat,+c: W.Code,+t: W.Code,+entry: W.Flow,+f: W.Flow,
           same: {c == t : W.Code},
           route: {R.finish(W.limited(t,entry,m,n)) == R.finish(M.finish(m,n,t,f)) : W.Flow}) ->
  {R.finish(W.limited(c,entry,m,n)) == R.finish(M.finish(m,n,c,f)) : W.Flow}:
  %Equal.sym(W.Code,c,t,same) :
    {R.finish(W.limited(_,entry,m,n)) == R.finish(M.finish(m,n,_,f)) : W.Flow}
  route

def close(+actual: W.Flow,+middle: W.Flow,+out: W.Flow,
          one: {actual == middle : W.Flow},two: {middle == out : W.Flow}) ->
  {actual == out : W.Flow}:
  Equal.trans(W.Flow,actual,middle,out,one,two)

def end_code(+xs: Y.Rows(),+ys: Y.Rows(),+child: W.Code,+t: W.Code) ->
  Last(M.attach(xs,ys,child,t)):
  {==}

def route(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+t: W.Code,+c: W.Code,+body: W.Code,+r: X.Reply,
          split: Split(c,body),
          last: Last(c),
          same: Link(c,xs,R.initial(a),child,t),
          valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
          inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
          cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>},
          decide: Know(R.owner(a,xs),R.initial(a),S.bits64(id),m,1n+S.rows(xs),body,r),length: N.length(a,r)) ->
  End(xs,c,M.start(a,xs,id),m,N.commit(6n,S.bits64(id),r)):
  +ys = R.initial(a)
  +i = S.bits64(id)
  +n : Nat = 1n+S.rows(xs)
  +f = F.path(M.read(a,xs,id,m,child,t))
  +actual = R.finish(W.limited(c,M.start(a,xs,id),m,n))
  +selected = R.finish(M.finish(m,n,c,f))
  close(actual,selected,P.end(N.commit(6n,i,r)),
    resume(m,n,c,M.attach(xs,ys,child,t),M.start(a,xs,id),f,same,M.continued(a,xs,id,m,child,t)),
    missed(a,xs,i,f,m,n,c,body,r,split,last,
      M.missing(a,xs,id,m,child,t,valid,inside,cache),A.local(a,xs,id,m,child,t),decide,length))

def Known(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+c: W.Code,+r: X.Reply) -> Type:
  N.length(a,r) & Know(R.owner(a,xs),R.initial(a),S.bits64(id),m,1n+S.rows(xs),B.decision(c),r)

def invoke(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+t: W.Code,+c: W.Code,+r: X.Reply,
           split: Split(c,B.decision(c)),last: Last(c),same: Link(c,xs,R.initial(a),child,t),
           valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
           inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
           cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>},
           answer: Known(a,xs,id,m,c,r)) ->
  End(xs,c,M.start(a,xs,id),m,N.commit(6n,S.bits64(id),r)):
  (length,decide) = answer
  route(a,xs,id,m,child,t,c,B.decision(c),r,split,last,same,valid,inside,cache,decide,length)

# Retain the identity of the selected code together with its path.
# The path is consumed only after joining both halves of the target.
def Bound(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+c: W.Code,+r: X.Reply) -> Type:
  &z: W.Code -> {c == z : W.Code} &
    (@answer: Known(a,xs,id,m,z,r) ->
      End(xs,z,M.start(a,xs,id),m,N.commit(6n,S.bits64(id),r)))

def apply(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+c: W.Code,+r: X.Reply,
          path: Bound(a,xs,id,m,c,r),
          answer: Known(a,xs,id,m,c,r)) ->
  End(xs,c,M.start(a,xs,id),m,N.commit(6n,S.bits64(id),r)):
  (+z,raw,route) = path
  +same : {c == z : W.Code} = raw
  +i = S.bits64(id)
  %Equal.sym(W.Code,c,z,same) : End(xs,_,M.start(a,xs,id),m,N.commit(6n,i,r))
  route(%same : Known(a,xs,id,m,_,r) answer)

# The split point lies inside the kind test. The complete setter
# and all code following the decision are independent of its tail.
def linked(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+t: W.Code,+r: X.Reply,
            valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
            inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
            cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>}) ->
  Bound(a,xs,id,m,M.attach(xs,R.initial(a),child,t),r):
  +ys = R.initial(a)
  +c = M.attach(xs,ys,child,t)
  (c,{==},answer => invoke(a,xs,id,m,child,t,c,r,
    shape(xs,ys,child,t),end_code(xs,ys,child,t),{==},valid,inside,cache,answer))

def projected(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+t: W.Code,+full: W.Code,+r: X.Reply,
              shape: {full == T.code_first(t) : W.Code},
            valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
            inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
            cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>}) ->
  Bound(a,xs,id,m,E.attach(xs,R.initial(a),full,T.target2816(),T.queries(),child),r):
  %Equal.sym(W.Code,full,T.code_first(t),shape) :
    Bound(a,xs,id,m,E.attach(xs,R.initial(a),_,T.target2816(),T.queries(),child),r)
  linked(a,xs,id,m,child,t,r,valid,inside,cache)

def bypass(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+body: W.Code,
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           stop: {F.path(W.limited(body,R.start(reset(ls),R.initial(a)),m,n)) ==
             W.Jump{0n,B.ready(R.owner(a,xs),reset(ls)),R.state(zs)} : W.Flow}) ->
  {L.look(saved(body,ls,R.initial(a),m,n)) ==
   N.goal(R.owner(a,xs),i,X.Flagged{False{},zs}) : L.View}:
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +f = W.limited(body,R.start(reset(ls),ys),m,n)
  +end : W.Flow = W.Jump{0n,B.ready(p,reset(ls)),R.state(zs)}
  L.use(W.leave(f),W.leave(end),N.goal(p,i,X.Flagged{False{},zs}),
    F.leave(f,end,stop),live(p,ls,i,zs,rec,key))

def write(+ys: Y.Rows(),+i: Nat,+b: Bool) ->
  {N.commit(6n,i,X.Flagged{b,ys}) == Z.write(ys,i,b) : X.Reply}:
  {==}

# Both false guards skip the decision block with the last rows and
# the saved receiver. Install the initial false bit independently of
# the code that performed the guard.
def dropped(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+i: Nat,+m: Nat,+n: Nat,+body: W.Code,
            exit: @+ls: W.Locals ->
              @+owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
              @+key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
              {F.path(W.limited(body,R.start(ls,R.initial(a)),m,n)) ==
               W.Jump{0n,B.ready(R.owner(a,xs),ls),R.state(zs)} : W.Flow}) ->
  Know(R.owner(a,xs),R.initial(a),i,m,n,body,X.Flagged{False{},zs}):
  +ls => +rec => +key => +base =>
    bypass(a,xs,zs,i,ls,m,n,body,rec,key,exit(reset(ls),rec,key))

# Select a false guard before applying the concrete code identity.
def declined(+a: R.ABI,+xs: Y.Rows(),+i: Nat,+m: Nat,+n: Nat,
             +body: W.Code,+query: W.Code,+scan: W.Code,
             +same: {body == J.emit(J.prefix(B.code()),B.branch(query,scan)) : W.Code},
             +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
             +fail: {B.kind(R.initial(a),i) == False{} : Bool}) ->
  Know(R.owner(a,xs),R.initial(a),i,m,n,body,X.Flagged{False{},R.initial(a)}):
  +ys = R.initial(a)
  dropped(a,xs,ys,i,m,n,body,
    +ls => +rec => +key =>
      +t = B.ready(R.owner(a,xs),ls)
      B.selected(body,query,scan,t,ys,W.Jump{0n,t,R.state(ys)},m,n,R.start(ls,ys),False{},same,
        B.load(a,xs,ys,i,ls,m,n,False{},rec,key,inside,fail),B.rejected(scan,t,ys,m,n)))

# Keep the kind proof under the selected program before invoking
# the memo path. All three code fragments come from the same caller.
def lower(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+c: W.Code,+query: W.Code,+scan: W.Code,
          path: Bound(a,xs,id,m,c,X.Flagged{False{},R.initial(a)}),
          same: {B.decision(c) == J.emit(J.prefix(B.code()),B.branch(query,scan)) : W.Code},
          inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
          fail: {B.kind(R.initial(a),S.bits64(id)) == False{} : Bool}) ->
  End(xs,c,M.start(a,xs,id),m,Z.write(R.initial(a),S.bits64(id),False{})):
  +i = S.bits64(id)
  +ys = R.initial(a)
  +r : X.Reply = X.Flagged{False{},ys}
  %write(ys,i,False{}) : End(xs,c,M.start(a,xs,id),m,_)
  apply(a,xs,id,m,c,r,path,
    ({==},declined(a,xs,i,m,1n+S.rows(xs),B.decision(c),query,scan,same,inside,fail)))

def other(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,
          valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
          +inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
          cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>},
          fail: {B.kind(R.initial(a),S.bits64(id)) == False{} : Bool}) ->
  End(xs,E.link(xs,R.initial(a),child),M.start(a,xs,id),m,Z.write(R.initial(a),S.bits64(id),False{})):
  +ys = R.initial(a)
  +r : X.Reply = X.Flagged{False{},ys}
  +c = E.link(xs,ys,child)
  lower(a,xs,id,m,c,B.size(c),B.fields(c),
    projected(a,xs,id,m,child,T.code_second(),T.code(),r,{==},valid,inside,cache),B.actual(xs,ys,child),inside,fail)
