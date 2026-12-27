import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FlatScanCached.bend as U
import ./FlatScanEntry.bend as E
import ./ImageTypeRule.bend as X
import ./MemoFlagProbe.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./TailRule.bend as Y
import ./Target.bend as T
import ./Wasm.bend as W

# The initial bounds check, eight setup instructions and two memo blocks
# form the complete prefix. The next instruction starts the miss.
def prefix(c: W.Code) -> W.Code:
  A.take(11n,A.body(c),W.End{})

def rest(c: W.Code) -> W.Code:
  A.after(11n,A.body(c))

def start(+a: R.ABI,xs: Y.Rows(),id: Nat) -> W.Flow:
  R.start(E.params(a,xs,R.initial(a),id),R.initial(a))

# The emitter split the caller in the field-scan arm. No instruction in
# that continuation is needed to look up a memo or return a cache hit.
def attach(xs: Y.Rows(),ys: Y.Rows(),child: W.Code,tail: W.Code) -> W.Code:
  E.attach(xs,ys,T.code_first(tail),T.target2816(),T.queries(),child)

def read(+a: R.ABI,+xs: Y.Rows(),id: Nat,m: Nat,child: W.Code,+tail: W.Code) -> W.Flow:
  W.limited(prefix(attach(xs,R.initial(a),child,tail)),start(a,xs,id),m,1n+S.rows(xs))

def test(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code) ->
  {K.read(read(a,xs,id,m,child,tail)) == P.observed(6n,a,xs,R.initial(a),S.bits64(id)) : K.Read}:
  {==}

def finish(+m: Nat,+n: Nat,+c: W.Code,f: W.Flow) -> W.Flow:
  W.limited(U.last(c),W.leave(W.limited(rest(c),f,m,n)),m,n)

def end(b: Bool,ys: Y.Rows()) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},R.state(ys)}

# Compose at the top-level instruction boundary. Rewrite only the
# code, keeping the unselected size and scan branches suspended.
def combine(+p: J.Prefix,+start: W.Code,+t: W.Code,+z: W.Code,+body: W.Code,+ls: W.Locals,
            +ys: Y.Rows(),+m: Nat,+n: Nat,whole: {body == W.Block{J.emit(p,t),z} : W.Code},
            head: {start == J.emit(p,W.End{}) : W.Code}) ->
  {W.limited(body,R.start(ls,ys),m,n) ==
   W.limited(z,W.leave(W.limited(t,W.limited(start,R.start(ls,ys),m,n),m,n)),m,n) : W.Flow}:
  +entry = R.start(ls,ys)
  +a = W.limited(J.emit(p,t),entry,m,n)
  +b = W.limited(t,W.limited(J.emit(p,W.End{}),entry,m,n),m,n)
  %Equal.sym(W.Code,body,W.Block{J.emit(p,t),z},whole) :
    {W.limited(_,entry,m,n) == W.limited(z,W.leave(W.limited(t,W.limited(start,entry,m,n),m,n)),m,n) : W.Flow}
  %Equal.sym(W.Code,start,J.emit(p,W.End{}),head) :
    {W.limited(W.Block{J.emit(p,t),z},entry,m,n) == W.limited(z,W.leave(W.limited(t,W.limited(_,entry,m,n),m,n)),m,n) : W.Flow}
  %Equal.sym(W.Flow,a,b,J.compose_at(p,t,entry,m,n)) :
    {W.limited(z,W.leave(_),m,n) == W.limited(z,W.leave(b),m,n) : W.Flow}
  {==}

def joined(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code) ->
  {W.limited(attach(xs,R.initial(a),child,tail),start(a,xs,id),m,1n+S.rows(xs)) ==
   finish(m,1n+S.rows(xs),attach(xs,R.initial(a),child,tail),read(a,xs,id,m,child,tail)) : W.Flow}:
  +c = attach(xs,R.initial(a),child,tail)
  combine(J.prefix(prefix(c)),prefix(c),rest(c),U.last(c),c,E.params(a,xs,R.initial(a),id),
    R.initial(a),m,1n+S.rows(xs),{==},{==})

def skipped(+ys: Y.Rows(),+m: Nat,+n: Nat,+c: W.Code,+f: W.Flow,+b: Bool,
            last: {U.last(c) == E.last() : W.Code},
            ok: K.Holds(K.FoundSize{W.Flag{b},R.state(ys)},f)) ->
  {R.finish(finish(m,n,c,f)) == end(b,ys) : W.Flow}:
  (same,flag) = ok
  +ls = K.frame(f)
  +st = R.state(ys)
  +v = W.push(W.get(ls,2n),ls,W.EmptyStack{},st)
  %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {R.finish(finish(m,n,c,_)) == end(b,ys) : W.Flow}
  %Equal.sym(W.Code,U.last(c),E.last(),last) :
    {R.finish(W.limited(_,W.leave(W.limited(rest(c),W.Jump{0n,ls,st},m,n)),m,n)) == end(b,ys) : W.Flow}
  %J.jump_at(rest(c),m,0n,ls,st,n) :
    {R.finish(W.limited(E.last(),W.leave(_),m,n)) == end(b,ys) : W.Flow}
  %Equal.sym(W.Flow,W.limited(W.End{},v,m,n),v,F.end_limit(v,m,W.scratch(),n)) :
    {R.finish(_) == end(b,ys) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Flag{b},flag) :
    {R.finish(W.push(_,ls,W.EmptyStack{},st)) == end(b,ys) : W.Flow}
  {==}

# Select the complete frame produced by the prefix. A miss continues
# at the original instruction immediately after the memo branch.
def continued(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code) ->
  {R.finish(W.limited(attach(xs,R.initial(a),child,tail),start(a,xs,id),m,1n+S.rows(xs))) ==
    R.finish(finish(m,1n+S.rows(xs),attach(xs,R.initial(a),child,tail),F.path(read(a,xs,id,m,child,tail)))) : W.Flow}:
  +ys = R.initial(a)
  +c = attach(xs,ys,child,tail)
  +n : Nat = 1n+S.rows(xs)
  +f = read(a,xs,id,m,child,tail)
  +g = F.path(f)
  +t = rest(c)
  +actual = W.limited(c,start(a,xs,id),m,n)
  +out = R.finish(finish(m,n,c,g))
  %Equal.sym(W.Flow,actual,finish(m,n,c,f),joined(a,xs,id,m,child,tail)) : {R.finish(_) == out : W.Flow}
  R.use(finish(m,n,c,f),finish(m,n,c,g),out,
    U.keep(m,n,U.last(c),W.limited(t,f,m,n),W.limited(t,g,m,n),F.through_limit(t,f,m,W.scratch(),n)),{==})

def lookup(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code,+code: Maybe<&2,D.Class>,
           valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
           inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
           cache: {P.cached(6n,R.initial(a),S.bits64(id)) == code : Maybe<&2,D.Class>}) ->
  {K.read(read(a,xs,id,m,child,tail)) == P.lookup(R.owner(a,xs),S.bits64(id),R.state(R.initial(a)),code) : K.Read}:
  +ys = R.initial(a)
  +i = S.bits64(id)
  +k = K.read(read(a,xs,id,m,child,tail))
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +j = X.outside(i,ys)
  +o = Nat.is_lt(i,S.rows(ys))
  %valid : {k == P.answer(p,i,st,_,True{},code) : K.Read}
  %inside : {k == P.answer(p,i,st,j,_,code) : K.Read}
  %cache : {k == P.answer(p,i,st,j,o,_) : K.Read}
  P.simulate(6n,a,xs,ys,i,read(a,xs,id,m,child,tail),{==},test(a,xs,id,m,child,tail))

# K.Holds at NeedSize retains the exact receiver in local 0, the
# original key in local 1, an empty stack and the entire saved state.
def missing(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code,
            valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
            inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
            cache: {P.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>}) ->
  K.Holds(K.NeedSize{R.owner(a,xs),W.Long{S.bits64(id)},R.state(R.initial(a))},F.path(read(a,xs,id,m,child,tail))):
  K.evidence(read(a,xs,id,m,child,tail),K.NeedSize{R.owner(a,xs),W.Long{S.bits64(id)},R.state(R.initial(a))},
    lookup(a,xs,id,m,child,tail,None{},valid,inside,cache))

def hit(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code,+v: D.Class,
        valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
        inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
        cache: {P.cached(6n,R.initial(a),S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {R.finish(W.limited(attach(xs,R.initial(a),child,tail),start(a,xs,id),m,1n+S.rows(xs))) ==
    end(Nat.is_eq(D.size(v),1n),R.initial(a)) : W.Flow}:
  +ys = R.initial(a)
  +n : Nat = 1n+S.rows(xs)
  +c = attach(xs,ys,child,tail)
  +f = read(a,xs,id,m,child,tail)
  +b = Nat.is_eq(D.size(v),1n)
  +actual = R.finish(W.limited(c,start(a,xs,id),m,n))
  +selected = R.finish(finish(m,n,c,F.path(f)))
  %Equal.sym(W.Flow,actual,selected,continued(a,xs,id,m,child,tail)) : {_ == end(b,ys) : W.Flow}
  skipped(ys,m,n,c,F.path(f),b,{==},K.evidence(f,K.FoundSize{W.Flag{b},R.state(ys)},
    lookup(a,xs,id,m,child,tail,Some{v},valid,inside,cache)))

def publish(+xs: Y.Rows(),+ys: Y.Rows(),+b: Bool,+f: W.Flow,ok: {R.finish(f) == end(b,ys) : W.Flow}) ->
  {W.revision_result(f,5n,E.record(xs,ys)) == X.value(xs,X.Flagged{b,ys}) : S.Value}:
  +r = E.record(xs,ys)
  +value = X.value(xs,X.Flagged{b,ys})
  %Equal.sym(S.Value,W.revision_result(f,5n,r),R.observe(R.finish(f),5n,r),R.result(f,5n,r)) :
    {_ == value : S.Value}
  %Equal.sym(W.Flow,R.finish(f),end(b,ys),ok) : {R.observe(_,5n,r) == value : S.Value}
  {==}

def result(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code,+v: D.Class,
           valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
           inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
           cache: {P.cached(6n,R.initial(a),S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {W.revision_result(W.limited(attach(xs,R.initial(a),child,tail),start(a,xs,id),m,1n+S.rows(xs)),
    5n,E.record(xs,R.initial(a))) == X.value(xs,X.Flagged{Nat.is_eq(D.size(v),1n),R.initial(a)}) : S.Value}:
  +ys = R.initial(a)
  +f = W.limited(attach(xs,ys,child,tail),start(a,xs,id),m,1n+S.rows(xs))
  publish(xs,ys,Nat.is_eq(D.size(v),1n),f,hit(a,xs,id,m,child,tail,v,valid,inside,cache))

# Rewrite the code, initial locals and saved rows separately. The
# unselected size and field branches remain suspended throughout.
def Value(+xs: Y.Rows(),+ys: Y.Rows(),+m: Nat,+v: D.Class,c: W.Code,f: W.Flow) -> Type:
  {W.revision_result(W.limited(c,f,m,1n+S.rows(xs)),5n,E.record(xs,ys)) ==
   X.value(xs,X.Flagged{Nat.is_eq(D.size(v),1n),ys}) : S.Value}

def observed(+child: W.Code,+tail: W.Code,+full: W.Code,+a: R.ABI,+xs: Y.Rows(),+ys: Y.Rows(),+id: Nat,+m: Nat,+v: D.Class,
             shape: {full == T.code_first(tail) : W.Code},
             valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             cache: {P.cached(6n,ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {W.revision_result(W.limited(E.attach(xs,ys,full,T.target2816(),T.queries(),child),
    R.start(E.params(a,xs,ys,id),ys),m,1n+S.rows(xs)),5n,E.record(xs,ys)) ==
   X.value(xs,X.Flagged{Nat.is_eq(D.size(v),1n),ys}) : S.Value}:
  +h : R.ABI = R.Header{R.addr(a,0n),R.addr(a,1n),R.addr(a,2n),R.addr(a,3n),R.addr(a,4n),ys}
  +code = E.attach(xs,ys,T.code_first(tail),T.target2816(),T.queries(),child)
  +env = R.start(E.params(a,xs,ys,id),ys)
  %Equal.sym(W.Code,full,T.code_first(tail),shape) : Value(xs,ys,m,v,E.attach(xs,ys,_,T.target2816(),T.queries(),child),env)
  %Equal.sym(W.Code,code,attach(xs,ys,child,tail),{==}) : Value(xs,ys,m,v,_,env)
  %Equal.sym(W.Flow,env,start(h,xs,id),{==}) : Value(xs,ys,m,v,attach(xs,ys,child,tail),_)
  %Equal.sym(Y.Rows(),ys,R.initial(h),{==}) : Value(xs,_,m,v,attach(xs,_,child,tail),start(h,xs,id))
  result(h,xs,id,m,child,tail,v,valid,inside,cache)

def linked(+a: R.ABI,+xs: Y.Rows(),+ys: Y.Rows(),+id: Nat,+m: Nat,+v: D.Class,
           valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
           inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
           cache: {P.cached(6n,ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,X.Flagged{Nat.is_eq(D.size(v),1n),ys}) : S.Value}:
  E.enter_scan(xs,ys,T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),X.value(xs,X.Flagged{Nat.is_eq(D.size(v),1n),ys}),
    observed(E.pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries()),
      T.code_second(),T.code(),a,xs,ys,id,m,v,{==},valid,inside,cache))
