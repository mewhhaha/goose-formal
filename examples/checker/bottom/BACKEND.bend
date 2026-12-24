import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Target.bend as T
import ./Signed.bend as Z
import ./Bits.bend as B
import ./SelectedFlow.bend as P
import ./CallPath.bend as Path
import ./CallResult.bend as Out
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./BottomTree.bend as Q
import ./DepthCall.bend as D
import ./PROOF.bend as User

# No loop runs in this function, and it has no temporary locals.
def run(m: Nat) -> D.Run:
  D.With{m,1n,0n,False{}}

# One level of the recursive query. The code of its nested calls is open.
def linked(+k: W.Code) -> W.Code:
  W.relink_as(T.code(),T.recursion(),2n,k,1n)

def child(n: Nat) -> W.Code:
  W.descend_as(n,1n,T.recursion(),2n,T.code())

# The tests of the source, each in a block of its own.
def loading(+k: W.Code) -> W.Code:
  D.next(D.main(linked(k)))

def halting(+k: W.Code) -> W.Code:
  D.from(loading(k))

def block(+k: W.Code) -> W.Code:
  D.next(halting(k))

def branches(+k: W.Code) -> W.Code:
  D.next(block(k))

def calling(+k: W.Code) -> W.Code:
  D.next(branches(k))

def finish(+k: W.Code) -> W.Code:
  D.next(calling(k))

# The locals of a call. The entry and the nested calls bind the same
# arguments in different orders.
def args(root: Bool,+rec: W.Slot,+i: Nat,+b: W.Locals) -> W.Locals:
  match root:
    case True{}: W.SetAt{1n,W.Long{i},W.SetAt{0n,rec,b}}
    case False{}: W.SetAt{0n,rec,W.SetAt{1n,W.Long{i},b}}

def nodes(+xs: List<&2,List<&2,Nat>>,p: Nat) -> W.Slot:
  W.Rows{p,64n,W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{28n,5n,W.Dword{},
    W.Column{40n,8n,W.Dword{},W.Column{44n,9n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}}}},xs}

def symbols(+ys: List<&2,List<&2,Nat>>,q: Nat) -> W.Slot:
  W.Rows{q,112n,W.Column{40n,5n,W.Word{},W.Column{72n,9n,W.Word{},W.Unknown{}}},ys}

def record(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat) -> W.Slot:
  W.Record{r,0n,W.Cell{16n,W.Header{h,nodes(xs,p)},W.Cell{48n,W.Header{g,symbols(ys,q)},W.Unknown{}}}}

def node(o: Nat,+n: List<&2,Nat>) -> W.Slot:
  W.Record{o,0n,W.RowData{64n,W.Cell{8n,W.Long{S.cell(n,1n)},W.Cell{16n,W.Full32{S.cell(n,2n)},W.Cell{28n,W.Full32{S.cell(n,5n)},
    W.Cell{40n,W.Full32{S.cell(n,8n)},W.Cell{44n,W.Full32{S.cell(n,9n)},W.Cell{52n,W.Full32{S.cell(n,11n)},W.Unknown{}}}}}}}}}

def symbol(o: Nat,+s: List<&2,Nat>) -> W.Slot:
  W.Record{o,0n,W.RowData{112n,W.Cell{40n,W.Long{S.cell(s,5n)},W.Cell{72n,W.Long{S.cell(s,9n)},W.Unknown{}}}}}

def saved(+ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Saved{},ls}

def loaded(+xs: List<&2,List<&2,Nat>>,+p: Nat,+h: Nat,+i: Nat,+n: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  W.SetAt{4n,node(Nat.add(p,Nat.mul(i,64n)),n),W.SetAt{6n,nodes(xs,p),W.SetAt{4n,W.Header{h,nodes(xs,p)},ls}}}

def named(+ys: List<&2,List<&2,Nat>>,+q: Nat,+g: Nat,+j: Nat,+s: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  W.SetAt{4n,symbol(Nat.add(q,Nat.mul(j,112n)),s),W.SetAt{7n,W.Long{j},W.SetAt{6n,symbols(ys,q),W.SetAt{5n,W.Header{g,symbols(ys,q)},ls}}}}

def query(+k: W.Code,+rec: W.Slot,+i: Nat,+b: W.Locals,+m: Nat) -> W.Flow:
  D.at(k,D.ready(args(False{},rec,i,W.shared(b))),run(m))

def bottom(+root: Bool,+rec: W.Slot,+i: Nat,+b: W.Locals) -> W.Locals:
  saved(args(root,rec,i,b))

def guards(root: Bool,+k: W.Code,+rec: W.Slot,+i: Nat,+b: W.Locals,+m: Nat) ->
  {P.path(D.at(D.head(D.main(linked(k))),D.ready(bottom(root,rec,i,b)),run(m))) ==
   D.pick(Cmp.is_ge(Z.compare(i,0n)),D.jump(bottom(root,rec,i,b),0n),D.ret(False{},Some{False{}},bottom(root,rec,i,b),1n)) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def loads(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
          +i: Nat,+b: W.Locals,+m: Nat) ->
  {P.path(D.at(D.before(loading(k)),D.ready(bottom(root,record(xs,ys,r,p,h,q,g),i,b)),run(m))) ==
   D.inside(Nat.cmp(i,S.rows(xs)),D.ready(loaded(xs,p,h,i,S.row_at(xs,i),bottom(root,record(xs,ys,r,p,h,q,g),i,b)))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def kind(+n: List<&2,Nat>,x: Nat) -> Bool:
  Nat.is_eq(L.link(n,2n),x)

def clear(+n: List<&2,Nat>,bit: Nat) -> Bool:
  Nat.is_eq(B.single(bit,S.cell(n,1n)),0n)

def sign(+n: List<&2,Nat>,field: Nat) -> Cmp:
  Z.compare32(S.cell(n,field),0n)

def later(+n: List<&2,Nat>,+yes: W.Flow,+no: W.Flow) -> W.Flow:
  D.pick(kind(n,33n),yes,D.pick(kind(n,34n),yes,D.pick(Bool.not(kind(n,35n)),no,yes)))

def halts(+k: W.Code,+o: Nat,+n: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {P.path(D.at(D.head(halting(k)),D.ready(W.SetAt{4n,node(o,n),ls}),run(m))) ==
   D.pick(clear(n,36n),later(n,D.ret(False{},Some{True{}},W.SetAt{4n,node(o,n),ls},1n),D.jump(W.SetAt{4n,node(o,n),ls},0n)),
     D.pick(kind(n,3n),later(n,D.ret(False{},Some{True{}},W.SetAt{4n,node(o,n),ls},1n),D.jump(W.SetAt{4n,node(o,n),ls},0n)),
       D.pick(Bool.not(kind(n,43n)),D.ret(False{},Some{True{}},W.SetAt{4n,node(o,n),ls},1n),
         later(n,D.ret(False{},Some{True{}},W.SetAt{4n,node(o,n),ls},1n),D.jump(W.SetAt{4n,node(o,n),ls},0n))))) : W.Flow}:
  {==}

def blocks(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
           +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat) ->
  {P.path(D.at(D.head(block(k)),D.ready(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m))) ==
   D.pick(Bool.not(kind(n,11n)),D.jump(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),0n),
     D.pick(Bool.not(clear(n,25n)),D.jump(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),0n),
       D.pick(Cmp.is_lt(sign(n,5n)),D.jump(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),0n),
         P.path(D.at(D.store(False{},1n),W.resume(query(k,record(xs,ys,r,p,h,q,g),L.link(n,5n),b,m),loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m)))))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

# The code after the first operand of an if with two values.
def pair(c: W.Code) -> W.Code:
  match c:
    case W.If32{_,_,t}: t
    case W.Step{_,t}: pair(t)
    case W.Call{_,_,_,t}: pair(t)
    case _: W.End{}

def second(+k: W.Code) -> W.Code:
  pair(D.head(branches(k)))

def ifs(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat) ->
  {P.path(D.at(D.head(branches(k)),D.ready(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m))) ==
   D.pick(Bool.not(kind(n,27n)),D.jump(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),0n),
     D.pick(Cmp.is_ge(sign(n,9n)),
       P.path(D.at(second(k),W.leave(D.at(W.End{},W.resume(query(k,record(xs,ys,r,p,h,q,g),L.link(n,8n),b,m),loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m))),run(m))),
       D.ret(False{},Some{False{}},loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),1n))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def thirds(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
           +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat) ->
  {P.path(D.at(second(k),W.leave(D.at(W.End{},D.pushed(Some{True{}},loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m))),run(m))) ==
   P.path(D.at(D.store(False{},1n),W.leave(D.at(W.End{},W.resume(query(k,record(xs,ys,r,p,h,q,g),L.link(n,9n),b,m),loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m))),run(m))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

# What the row of a symbol says about its two builtins.
def ruled(+mask: Bool,+x: Bool,+y: Bool,+ls: W.Locals) -> W.Flow:
  D.pick(Bool.not(mask),D.pick(x,D.ret(False{},Some{True{}},ls,1n),D.ret(False{},Some{y},ls,1n)),D.ret(False{},Some{False{}},ls,1n))

def masked(+s: List<&2,Nat>) -> Bool:
  Nat.is_eq(B.masked(64n,S.cell(s,5n),64n),0n)

def index(+s: List<&2,Nat>,x: Nat) -> Bool:
  Nat.is_eq(S.cell(s,9n),x)

def calls(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat) ->
  {P.path(D.at(D.head(calling(k)),D.ready(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m))) ==
   D.pick(Bool.not(kind(n,20n)),D.jump(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),0n),D.pick(Cmp.is_lt(sign(n,11n)),D.jump(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),0n),
     D.inside(Nat.cmp(L.link(n,11n),S.rows(ys)),ruled(masked(S.row_at(ys,L.link(n,11n))),index(S.row_at(ys,L.link(n,11n)),4n),index(S.row_at(ys,L.link(n,11n)),5n),
       named(ys,q,g,L.link(n,11n),S.row_at(ys,L.link(n,11n)),loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))))))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def enters(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+m: Nat) ->
  {D.see(root,D.at(linked(k),D.ready(args(root,record(xs,ys,r,p,h,q,g),i,b)),run(m))) ==
   D.final(root,D.at(D.main(linked(k)),D.ready(bottom(root,record(xs,ys,r,p,h,q,g),i,b)),run(m)),run(m)) : S.Value}:
  match root:
    case True{}: P.observe(D.at(linked(k),D.ready(args(True{},record(xs,ys,r,p,h,q,g),i,b)),run(m)))
    case False{}: D.selected(D.at(linked(k),D.ready(args(False{},record(xs,ys,r,p,h,q,g),i,b)),run(m)))

def starts(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+m: Nat) ->
  {D.at(loading(k),D.ready(bottom(root,record(xs,ys,r,p,h,q,g),i,b)),run(m)) ==
   D.at(halting(k),D.at(D.before(loading(k)),D.ready(bottom(root,record(xs,ys,r,p,h,q,g),i,b)),run(m)),run(m)) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

# The second branch of an if runs only if the first one answers yes.
def operands(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat,x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
             right: {Out.exact(query(k,record(xs,ys,r,p,h,q,g),L.link(n,9n),b,m)) == D.of(y) : S.Value}) ->
  {P.path(D.at(second(k),W.leave(D.at(W.End{},D.pushed(x,loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m))),run(m))) ==
   D.ret(False{},D.together(x,y),loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),1n) : W.Flow}:
  match x:
    case None{}: {==}
    case Some{False{}}: {==}
    case Some{True{}}:
      +ls = loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))
      +f = query(k,record(xs,ys,r,p,h,q,g),L.link(n,9n),b,m)
      +store = D.store(False{},1n)
      +u = P.path(D.at(second(k),W.leave(D.at(W.End{},D.pushed(Some{True{}},ls),run(m))),run(m)))
      +v = P.path(D.at(store,W.leave(D.at(W.End{},W.resume(f,ls),run(m))),run(m)))
      +w = P.path(D.at(store,W.leave(D.at(W.End{},D.pushed(y,ls),run(m))),run(m)))
      Equal.trans(W.Flow,u,v,D.ret(False{},y,ls,1n),thirds(root,k,xs,ys,r,p,h,q,g,i,b,n,m),
        Equal.trans(W.Flow,v,w,D.ret(False{},y,ls,1n),
          Path.block_at(store,D.at(W.End{},W.resume(f,ls),run(m)),D.at(W.End{},D.pushed(y,ls),run(m)),m,1n,D.answers(W.End{},f,ls,y,run(m),right)),
          D.last(y,ls,run(m))))

def both(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
         left: {Out.exact(query(k,record(xs,ys,r,p,h,q,g),L.link(n,8n),b,m)) == D.of(x) : S.Value},right: {Out.exact(query(k,record(xs,ys,r,p,h,q,g),L.link(n,9n),b,m)) == D.of(y) : S.Value}) ->
  {P.path(D.at(second(k),W.leave(D.at(W.End{},W.resume(query(k,record(xs,ys,r,p,h,q,g),L.link(n,8n),b,m),loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m))),run(m))) ==
   D.ret(False{},D.together(x,y),loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),1n) : W.Flow}:
  +ls = loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))
  +f = query(k,record(xs,ys,r,p,h,q,g),L.link(n,8n),b,m)
  Equal.trans(W.Flow,P.path(D.at(second(k),W.leave(D.at(W.End{},W.resume(f,ls),run(m))),run(m))),
    P.path(D.at(second(k),W.leave(D.at(W.End{},D.pushed(x,ls),run(m))),run(m))),D.ret(False{},D.together(x,y),ls,1n),
    Path.block_at(second(k),D.at(W.End{},W.resume(f,ls),run(m)),D.at(W.End{},D.pushed(x,ls),run(m)),m,1n,D.answers(W.End{},f,ls,x,run(m),left)),
    operands(root,k,xs,ys,r,p,h,q,g,i,b,n,m,x,y,right))

# Each test of the source follows the one in the emitted code.
def policy(m: Nat) -> S.Policy:
  D.policy(run(m))

def latest(+c: Bool,+d: Bool,+e: Bool,+yes: W.Flow,+no: W.Flow) -> W.Flow:
  D.pick(c,yes,D.pick(d,yes,D.pick(Bool.not(e),no,yes)))

def last_step(+root: Bool,+t: W.Code,+c: Bool,+d: Bool,+e: Bool,+ls: W.Locals,+m: Nat,+v: S.Value,
              +saved: {W.get(ls,3n) == W.Saved{} : W.Slot},tail: {D.ends(root,t,D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,t,latest(c,d,e,D.ret(False{},Some{True{}},ls,1n),D.jump(ls,0n)),run(m)) ==
   S.choose(L.either(policy(m),L.either(policy(m),S.bit(c),S.bit(d)),S.bit(e)),S.bit(True{}),v) : S.Value}:
  match c d e:
    case True{} _ _: D.recorded(root,t,Some{True{}},ls,run(m),saved)
    case False{} True{} _: D.recorded(root,t,Some{True{}},ls,run(m),saved)
    case False{} False{} True{}: D.recorded(root,t,Some{True{}},ls,run(m),saved)
    case False{} False{} False{}: tail

def halt_step(+root: Bool,+t: W.Code,+f: Bool,+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+ls: W.Locals,+m: Nat,+v: S.Value,
              +saved: {W.get(ls,3n) == W.Saved{} : W.Slot},tail: {D.ends(root,t,D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,t,D.pick(f,latest(c,d,e,D.ret(False{},Some{True{}},ls,1n),D.jump(ls,0n)),
     D.pick(a,latest(c,d,e,D.ret(False{},Some{True{}},ls,1n),D.jump(ls,0n)),D.pick(Bool.not(b),D.ret(False{},Some{True{}},ls,1n),
       latest(c,d,e,D.ret(False{},Some{True{}},ls,1n),D.jump(ls,0n))))),run(m)) ==
   S.choose(L.either(policy(m),L.either(policy(m),L.either(policy(m),L.both(policy(m),L.both(policy(m),S.bit(Bool.not(f)),S.bit(Bool.not(a))),
     S.bit(Bool.not(b))),S.bit(c)),S.bit(d)),S.bit(e)),S.bit(True{}),v) : S.Value}:
  match f a b:
    case True{} _ _: last_step(root,t,c,d,e,ls,m,v,saved,tail)
    case False{} True{} _: last_step(root,t,c,d,e,ls,m,v,saved,tail)
    case False{} False{} True{}: last_step(root,t,c,d,e,ls,m,v,saved,tail)
    case False{} False{} False{}: D.recorded(root,t,Some{True{}},ls,run(m),saved)

def block_step(+root: Bool,+t: W.Code,+e: Bool,+c: Bool,+z: Cmp,+x: Maybe<&2,Bool>,+ls: W.Locals,+m: Nat,+v: S.Value,
               +saved: {W.get(ls,3n) == W.Saved{} : W.Slot},tail: {D.ends(root,t,D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,t,D.pick(Bool.not(e),D.jump(ls,0n),D.pick(Bool.not(c),D.jump(ls,0n),D.pick(Cmp.is_lt(z),D.jump(ls,0n),D.ret(False{},x,ls,1n)))),run(m)) ==
   S.choose(L.both(policy(m),L.both(policy(m),S.bit(e),S.bit(c)),S.bit(Cmp.is_ge(z))),D.of(x),v) : S.Value}:
  match e c z:
    case False{} _ _: tail
    case True{} False{} _: tail
    case True{} True{} LT{}: tail
    case True{} True{} EQ{}: D.recorded(root,t,x,ls,run(m),saved)
    case True{} True{} GT{}: D.recorded(root,t,x,ls,run(m),saved)

def if_step(+root: Bool,+t: W.Code,+e: Bool,+z: Bool,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+ls: W.Locals,+m: Nat,+v: S.Value,
            +saved: {W.get(ls,3n) == W.Saved{} : W.Slot},tail: {D.ends(root,t,D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,t,D.pick(Bool.not(e),D.jump(ls,0n),D.pick(z,D.ret(False{},D.together(x,y),ls,1n),D.ret(False{},Some{False{}},ls,1n))),run(m)) ==
   S.choose(S.bit(e),L.both(policy(m),L.both(policy(m),S.bit(z),D.of(x)),D.of(y)),v) : S.Value}:
  match e z:
    case False{} _: tail
    case True{} False{}: D.recorded(root,t,Some{False{}},ls,run(m),saved)
    case True{} True{}:
      %D.conjunction(x,y,run(m)) : {D.ends(root,t,D.ret(False{},D.together(x,y),ls,1n),run(m)) == _ : S.Value}
      D.recorded(root,t,D.together(x,y),ls,run(m),saved)

def rule_step(+root: Bool,+t: W.Code,+a: Bool,+x: Bool,+y: Bool,+ls: W.Locals,+m: Nat,+saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {D.ends(root,t,ruled(a,x,y,ls),run(m)) == L.both(policy(m),S.bit(Bool.not(a)),L.either(policy(m),S.bit(x),S.bit(y))) : S.Value}:
  match a x:
    case True{} _: D.recorded(root,t,Some{False{}},ls,run(m),saved)
    case False{} True{}: D.recorded(root,t,Some{True{}},ls,run(m),saved)
    case False{} False{}: D.recorded(root,t,Some{y},ls,run(m),saved)

def nothing(+root: Bool,+k: W.Code,+ls: W.Locals,+m: Nat,saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {D.ends(root,finish(k),D.jump(ls,0n),run(m)) == S.bit(False{}) : S.Value}:
  D.closed(root,False{},ls,run(m),saved)

def call_step(+root: Bool,+k: W.Code,+e: Bool,+z: Cmp,+c: Cmp,+s: List<&2,Nat>,+f: W.Flow,+ls: W.Locals,+m: Nat,
              +saved: {W.get(ls,3n) == W.Saved{} : W.Slot},found: {D.ends(root,finish(k),f,run(m)) == Q.called(policy(m),D.row(s)) : S.Value}) ->
  {D.ends(root,finish(k),D.pick(Bool.not(e),D.jump(ls,0n),D.pick(Cmp.is_lt(z),D.jump(ls,0n),D.inside(c,f))),run(m)) ==
   S.choose(L.both(policy(m),S.bit(e),S.bit(Cmp.is_ge(z))),S.seq(S.within(Cmp.is_lt(c),D.row(s)),Q.called(policy(m),S.within(Cmp.is_lt(c),D.row(s)))),S.bit(False{})) : S.Value}:
  match e z c:
    case False{} _ _: nothing(root,k,ls,m,saved)
    case True{} LT{} _: nothing(root,k,ls,m,saved)
    case True{} EQ{} LT{}: found
    case True{} GT{} LT{}: found
    case True{} EQ{} EQ{}: D.fails(root,finish(k),run(m))
    case True{} EQ{} GT{}: D.fails(root,finish(k),run(m))
    case True{} GT{} EQ{}: D.fails(root,finish(k),run(m))
    case True{} GT{} GT{}: D.fails(root,finish(k),run(m))

# What a nested call answers at a row, as the source computes it.
def value(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) -> S.Value:
  Q.walk(n,policy(m),LR.record(xs,ys),S.word(j))

def either_bit(+x: Bool,+y: Bool,+m: Nat) -> D.Binary(L.either(policy(m),S.bit(x),S.bit(y))):
  match x:
    case True{}: Unit{}
    case False{}: Unit{}

def known(inside: Bool,+s: List<&2,Nat>,+m: Nat) ->
  D.Binary(S.seq(S.within(inside,D.row(s)),Q.called(policy(m),S.within(inside,D.row(s))))):
  match inside:
    case False{}: Unit{}
    case True{}:
      D.joined(policy(m),S.bit(Bool.not(masked(s))),L.either(policy(m),S.bit(index(s,4n)),S.bit(index(s,5n))),Unit{},either_bit(index(s,4n),index(s,5n),m))

def answers(inside: Bool,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+m: Nat,
            left: D.Binary(value(f,xs,ys,L.link(n,5n),m)),right: D.Binary(value(f,xs,ys,L.link(n,8n),m)),third: D.Binary(value(f,xs,ys,L.link(n,9n),m))) ->
  D.Binary(Q.rest(f,policy(m),LR.record(xs,ys),S.within(inside,D.row(n)))):
  match inside:
    case False{}: Unit{}
    case True{}:
      +p = policy(m)
      +v = D.row(n)
      +j = L.link(n,11n)
      +s = S.within(Nat.is_lt(j,S.rows(ys)),D.row(S.row_at(ys,j)))
      +kind = L.child(v,2n)
      +x = value(f,xs,ys,L.link(n,5n),m)
      +y = value(f,xs,ys,L.link(n,8n),m)
      +z = value(f,xs,ys,L.link(n,9n),m)
      +c2 = L.both(p,L.both(p,L.equals(p,kind,11n),L.equals(p,Q.flag(p,v,25n),0n)),Q.linked(p,v,5n))
      +c4 = L.both(p,L.equals(p,kind,20n),Q.linked(p,v,11n))
      +a4 = S.choose(c4,S.seq(s,Q.called(p,s)),S.bit(False{}))
      +a3 = S.choose(L.equals(p,kind,27n),L.both(p,L.both(p,Q.linked(p,v,9n),y),z),a4)
      D.either(Q.stops(p,v),S.bit(True{}),S.choose(c2,x,a3),Unit{},D.either(c2,x,a3,left,
        D.either(L.equals(p,kind,27n),L.both(p,L.both(p,Q.linked(p,v,9n),y),z),a4,
          D.joined(p,L.both(p,Q.linked(p,v,9n),y),z,D.joined(p,Q.linked(p,v,9n),y,Unit{},right),third),
          D.either(c4,S.seq(s,Q.called(p,s)),S.bit(False{}),known(Nat.is_lt(j,S.rows(ys)),S.row_at(ys,j),m),Unit{}))))

def boolean(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> D.Binary(value(n,xs,ys,i,m)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +n = S.row_at(xs,i)
      +inside = Nat.is_lt(i,S.rows(xs))
      D.either(S.binary(S.SignedLt{},policy(m),S.word(i),S.word(0n)),S.bit(False{}),
        Q.rest(k,policy(m),LR.record(xs,ys),S.within(inside,D.row(n))),Unit{},
        answers(inside,k,xs,ys,n,m,boolean(k,xs,ys,L.link(n,5n),m),boolean(k,xs,ys,L.link(n,8n),m),boolean(k,xs,ys,L.link(n,9n),m)))

def reply(+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) -> Maybe<&2,Bool>:
  S.predicate(value(f,xs,ys,j,m))

def replies(+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) ->
  {D.of(reply(f,xs,ys,j,m)) == value(f,xs,ys,j,m) : S.Value}:
  D.kept(value(f,xs,ys,j,m),boolean(f,xs,ys,j,m))

# The rest of the source from each test, given the answers of the calls.
def call_value(+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+m: Nat) -> S.Value:
  +s = S.within(Nat.is_lt(L.link(n,11n),S.rows(ys)),D.row(S.row_at(ys,L.link(n,11n))))
  S.choose(L.both(policy(m),S.bit(kind(n,20n)),S.bit(Cmp.is_ge(sign(n,11n)))),S.seq(s,Q.called(policy(m),s)),S.bit(False{}))

def if_value(+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+m: Nat,y: S.Value,z: S.Value) -> S.Value:
  S.choose(S.bit(kind(n,27n)),L.both(policy(m),L.both(policy(m),S.bit(Cmp.is_ge(sign(n,9n))),y),z),call_value(ys,n,m))

def block_value(+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+m: Nat,x: S.Value,y: S.Value,z: S.Value) -> S.Value:
  S.choose(L.both(policy(m),L.both(policy(m),S.bit(kind(n,11n)),S.bit(clear(n,25n))),S.bit(Cmp.is_ge(sign(n,5n)))),x,if_value(ys,n,m,y,z))

def behind_call(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat) ->
  {D.ends(root,finish(k),D.at(D.head(calling(k)),D.ready(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m)),run(m)) == call_value(ys,n,m) : S.Value}:
  +ls = loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))
  +j = L.link(n,11n)
  +s = S.row_at(ys,j)
  +la = named(ys,q,g,j,s,ls)
  +f = ruled(masked(s),index(s,4n),index(s,5n),la)
  +start = D.at(D.head(calling(k)),D.ready(ls),run(m))
  +path = D.pick(Bool.not(kind(n,20n)),D.jump(ls,0n),D.pick(Cmp.is_lt(sign(n,11n)),D.jump(ls,0n),D.inside(Nat.cmp(j,S.rows(ys)),f)))
  %Equal.sym(S.Value,D.ends(root,finish(k),start,run(m)),D.ends(root,finish(k),path,run(m)),
    D.moved(root,finish(k),start,path,run(m),calls(root,k,xs,ys,r,p,h,q,g,i,b,n,m))) : {_ == call_value(ys,n,m) : S.Value}
  call_step(root,k,kind(n,20n),sign(n,11n),Nat.cmp(j,S.rows(ys)),s,f,ls,m,{==},
    rule_step(root,finish(k),masked(s),index(s,4n),index(s,5n),la,m,{==}))

def behind_if(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
        left: {Out.exact(query(k,record(xs,ys,r,p,h,q,g),L.link(n,8n),b,m)) == D.of(x) : S.Value},right: {Out.exact(query(k,record(xs,ys,r,p,h,q,g),L.link(n,9n),b,m)) == D.of(y) : S.Value}) ->
  {D.ends(root,calling(k),D.at(D.head(branches(k)),D.ready(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m)),run(m)) == if_value(ys,n,m,D.of(x),D.of(y)) : S.Value}:
  +ls = loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))
  +start = D.at(D.head(branches(k)),D.ready(ls),run(m))
  +no = D.ret(False{},Some{False{}},ls,1n)
  +path = D.pick(Bool.not(kind(n,27n)),D.jump(ls,0n),D.pick(Cmp.is_ge(sign(n,9n)),D.ret(False{},D.together(x,y),ls,1n),no))
  %Equal.sym(S.Value,D.ends(root,calling(k),start,run(m)),D.ends(root,calling(k),path,run(m)),
    D.moved(root,calling(k),start,path,run(m),
      %both(root,k,xs,ys,r,p,h,q,g,i,b,n,m,x,y,left,right) :
        {P.path(start) == D.pick(Bool.not(kind(n,27n)),D.jump(ls,0n),D.pick(Cmp.is_ge(sign(n,9n)),_,no)) : W.Flow}
      ifs(root,k,xs,ys,r,p,h,q,g,i,b,n,m))) : {_ == if_value(ys,n,m,D.of(x),D.of(y)) : S.Value}
  if_step(root,calling(k),kind(n,27n),Cmp.is_ge(sign(n,9n)),x,y,ls,m,call_value(ys,n,m),{==},behind_call(root,k,xs,ys,r,p,h,q,g,i,b,n,m))

def behind_block(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat,+x: Maybe<&2,Bool>,+v: S.Value,
        last: {Out.exact(query(k,record(xs,ys,r,p,h,q,g),L.link(n,5n),b,m)) == D.of(x) : S.Value},
        tail: {D.ends(root,branches(k),D.jump(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),0n),run(m)) == v : S.Value}) ->
  {D.ends(root,branches(k),D.at(D.head(block(k)),D.ready(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m)),run(m)) ==
   S.choose(L.both(policy(m),L.both(policy(m),S.bit(kind(n,11n)),S.bit(clear(n,25n))),S.bit(Cmp.is_ge(sign(n,5n)))),D.of(x),v) : S.Value}:
  +ls = loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))
  +want = S.choose(L.both(policy(m),L.both(policy(m),S.bit(kind(n,11n)),S.bit(clear(n,25n))),S.bit(Cmp.is_ge(sign(n,5n)))),D.of(x),v)
  +start = D.at(D.head(block(k)),D.ready(ls),run(m))
  +path = D.pick(Bool.not(kind(n,11n)),D.jump(ls,0n),D.pick(Bool.not(clear(n,25n)),D.jump(ls,0n),
    D.pick(Cmp.is_lt(sign(n,5n)),D.jump(ls,0n),D.ret(False{},x,ls,1n))))
  %Equal.sym(S.Value,D.ends(root,branches(k),start,run(m)),D.ends(root,branches(k),path,run(m)),
    D.moved(root,branches(k),start,path,run(m),
      %D.once(query(k,record(xs,ys,r,p,h,q,g),L.link(n,5n),b,m),ls,x,run(m),last) :
        {P.path(start) == D.pick(Bool.not(kind(n,11n)),D.jump(ls,0n),D.pick(Bool.not(clear(n,25n)),D.jump(ls,0n),
          D.pick(Cmp.is_lt(sign(n,5n)),D.jump(ls,0n),_))) : W.Flow}
      blocks(root,k,xs,ys,r,p,h,q,g,i,b,n,m))) : {_ == want : S.Value}
  block_step(root,branches(k),kind(n,11n),clear(n,25n),sign(n,5n),x,ls,m,v,{==},tail)

def behind_halt(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Nat,+v: S.Value,
        tail: {D.ends(root,block(k),D.jump(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b)),0n),run(m)) == v : S.Value}) ->
  {D.ends(root,block(k),D.at(D.head(halting(k)),D.ready(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m)),run(m)) == S.choose(Q.stops(policy(m),D.row(n)),S.bit(True{}),v) : S.Value}:
  +ls = loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))
  +under : W.Locals = W.SetAt{6n,nodes(xs,p),W.SetAt{4n,W.Header{h,nodes(xs,p)},bottom(root,record(xs,ys,r,p,h,q,g),i,b)}}
  +yes = D.ret(False{},Some{True{}},ls,1n)
  +no = D.jump(ls,0n)
  +more = latest(kind(n,33n),kind(n,34n),kind(n,35n),yes,no)
  +start = D.at(D.head(halting(k)),D.ready(ls),run(m))
  +path = D.pick(clear(n,36n),more,D.pick(kind(n,3n),more,D.pick(Bool.not(kind(n,43n)),yes,more)))
  %Equal.sym(S.Value,D.ends(root,block(k),start,run(m)),D.ends(root,block(k),path,run(m)),
    D.moved(root,block(k),start,path,run(m),halts(k,Nat.add(p,Nat.mul(i,64n)),n,under,m))) :
    {_ == S.choose(Q.stops(policy(m),D.row(n)),S.bit(True{}),v) : S.Value}
  halt_step(root,block(k),clear(n,36n),kind(n,3n),kind(n,43n),kind(n,33n),kind(n,34n),kind(n,35n),ls,m,v,{==},tail)

# A nested call agrees with the source at every row.
def Agrees(+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
           +b: W.Locals,+f: Nat,+m: Nat) -> Type:
  @+j: Nat -> {Out.exact(query(k,record(xs,ys,r,p,h,q,g),j,b,m)) == value(f,xs,ys,j,m) : S.Value}

def reading(+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
            +b: W.Locals,+f: Nat,+m: Nat,+j: Nat,ih: Agrees(k,xs,ys,r,p,h,q,g,b,f,m)) ->
  {Out.exact(query(k,record(xs,ys,r,p,h,q,g),j,b,m)) == D.of(reply(f,xs,ys,j,m)) : S.Value}:
  +v = value(f,xs,ys,j,m)
  Equal.trans(S.Value,Out.exact(query(k,record(xs,ys,r,p,h,q,g),j,b,m)),v,D.of(reply(f,xs,ys,j,m)),ih(j),
    Equal.sym(S.Value,D.of(reply(f,xs,ys,j,m)),v,replies(f,xs,ys,j,m)))

def at_row(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+n: List<&2,Nat>,+f: Nat,+m: Nat,
           ia: Agrees(k,xs,ys,r,p,h,q,g,b,f,m),ib: Agrees(k,xs,ys,r,p,h,q,g,b,f,m),ic: Agrees(k,xs,ys,r,p,h,q,g,b,f,m)) ->
  {D.final(root,D.at(halting(k),D.ready(loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))),run(m)),run(m)) == Q.rest(f,policy(m),LR.record(xs,ys),D.row(n)) : S.Value}:
  +ls = loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))
  +j5 = L.link(n,5n)
  +j8 = L.link(n,8n)
  +j9 = L.link(n,9n)
  +x = reply(f,xs,ys,j5,m)
  +y = reply(f,xs,ys,j8,m)
  +z = reply(f,xs,ys,j9,m)
  +stop = Q.stops(policy(m),D.row(n))
  +done = D.final(root,D.at(halting(k),D.ready(ls),run(m)),run(m))
  %replies(f,xs,ys,j5,m) : {done == S.choose(stop,S.bit(True{}),block_value(ys,n,m,_,value(f,xs,ys,j8,m),value(f,xs,ys,j9,m))) : S.Value}
  %replies(f,xs,ys,j8,m) : {done == S.choose(stop,S.bit(True{}),block_value(ys,n,m,D.of(x),_,value(f,xs,ys,j9,m))) : S.Value}
  %replies(f,xs,ys,j9,m) : {done == S.choose(stop,S.bit(True{}),block_value(ys,n,m,D.of(x),D.of(y),_)) : S.Value}
  behind_halt(root,k,xs,ys,r,p,h,q,g,i,b,n,m,block_value(ys,n,m,D.of(x),D.of(y),D.of(z)),
    behind_block(root,k,xs,ys,r,p,h,q,g,i,b,n,m,x,if_value(ys,n,m,D.of(y),D.of(z)),reading(k,xs,ys,r,p,h,q,g,b,f,m,j5,ia),
      behind_if(root,k,xs,ys,r,p,h,q,g,i,b,n,m,y,z,reading(k,xs,ys,r,p,h,q,g,b,f,m,j8,ib),reading(k,xs,ys,r,p,h,q,g,b,f,m,j9,ic))))

def bounded(+root: Bool,+k: W.Code,+c: Cmp,+ls: W.Locals,+n: List<&2,Nat>,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,
            ok: {D.final(root,D.at(halting(k),D.ready(ls),run(m)),run(m)) == Q.rest(f,policy(m),LR.record(xs,ys),D.row(n)) : S.Value}) ->
  {D.final(root,D.at(halting(k),D.inside(c,D.ready(ls)),run(m)),run(m)) == Q.rest(f,policy(m),LR.record(xs,ys),S.within(Cmp.is_lt(c),D.row(n))) : S.Value}:
  match c:
    case LT{}: ok
    case EQ{}: D.nothing(root,run(m))
    case GT{}: D.nothing(root,run(m))

def guard_step(+root: Bool,+k: W.Code,+c: Cmp,+ls: W.Locals,+m: Nat,+v: S.Value,+saved: {W.get(ls,3n) == W.Saved{} : W.Slot},
               tail: {D.ends(root,loading(k),D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,loading(k),D.pick(Cmp.is_ge(c),D.jump(ls,0n),D.ret(False{},Some{False{}},ls,1n)),run(m)) ==
   S.choose(S.bit(Cmp.is_lt(c)),S.bit(False{}),v) : S.Value}:
  match c:
    case LT{}: D.recorded(root,loading(k),Some{False{}},ls,run(m),saved)
    case EQ{}: tail
    case GT{}: tail

# One call, given that its nested calls agree.
def level(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,
        +i: Nat,+b: W.Locals,+f: Nat,+m: Nat,ia: Agrees(k,xs,ys,r,p,h,q,g,b,f,m),ib: Agrees(k,xs,ys,r,p,h,q,g,b,f,m),ic: Agrees(k,xs,ys,r,p,h,q,g,b,f,m)) ->
  {D.see(root,D.at(linked(k),D.ready(args(root,record(xs,ys,r,p,h,q,g),i,b)),run(m))) == value(1n+f,xs,ys,i,m) : S.Value}:
  +a = bottom(root,record(xs,ys,r,p,h,q,g),i,b)
  +n = S.row_at(xs,i)
  +ls = loaded(xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g),i,b))
  +c = Nat.cmp(i,S.rows(xs))
  +v = Q.rest(f,policy(m),LR.record(xs,ys),S.within(Cmp.is_lt(c),D.row(n)))
  +open = D.at(D.head(D.main(linked(k))),D.ready(a),run(m))
  +path = D.pick(Cmp.is_ge(Z.compare(i,0n)),D.jump(a,0n),D.ret(False{},Some{False{}},a,1n))
  +f0 = D.at(D.before(loading(k)),D.ready(a),run(m))
  %Equal.sym(S.Value,D.see(root,D.at(linked(k),D.ready(args(root,record(xs,ys,r,p,h,q,g),i,b)),run(m))),D.final(root,D.at(D.main(linked(k)),D.ready(a),run(m)),run(m)),
    enters(root,k,xs,ys,r,p,h,q,g,i,b,m)) : {_ == value(1n+f,xs,ys,i,m) : S.Value}
  %Equal.sym(S.Value,D.ends(root,loading(k),open,run(m)),D.ends(root,loading(k),path,run(m)),
    D.moved(root,loading(k),open,path,run(m),guards(root,k,record(xs,ys,r,p,h,q,g),i,b,m))) : {_ == value(1n+f,xs,ys,i,m) : S.Value}
  guard_step(root,k,Z.compare(i,0n),a,m,v,{==},
    %Equal.sym(W.Flow,D.at(loading(k),D.ready(a),run(m)),D.at(halting(k),f0,run(m)),starts(root,k,xs,ys,r,p,h,q,g,i,b,m)) : {D.final(root,_,run(m)) == v : S.Value}
    %Equal.sym(S.Value,D.final(root,D.at(halting(k),f0,run(m)),run(m)),D.final(root,D.at(halting(k),D.inside(c,D.ready(ls)),run(m)),run(m)),
      D.go(root,halting(k),f0,D.inside(c,D.ready(ls)),run(m),loads(root,k,xs,ys,r,p,h,q,g,i,b,m))) : {_ == v : S.Value}
    bounded(root,k,c,ls,n,f,xs,ys,m,at_row(root,k,xs,ys,r,p,h,q,g,i,b,n,f,m,ia,ib,ic)))

def nested(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+i: Nat,+b: W.Locals,+m: Nat) ->
  {Out.exact(D.at(child(n),D.ready(args(False{},record(xs,ys,r,p,h,q,g),i,b)),run(m))) == value(n,xs,ys,i,m) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +f:
      level(False{},child(f),xs,ys,r,p,h,q,g,i,b,f,m,
        +j => nested(f,xs,ys,r,p,h,q,g,j,W.shared(b),m),+j => nested(f,xs,ys,r,p,h,q,g,j,W.shared(b),m),
        +j => nested(f,xs,ys,r,p,h,q,g,j,W.shared(b),m))

def T.execution(xs,ys,node,r,p,h,q,g,m):
  +xs = xs
  +ys = ys
  +i = node
  +r = r
  +p = p
  +h = h
  +q = q
  +g = g
  +m = m
  +f = S.rows(xs)
  +b : W.Locals = W.BaseLocals{}
  +source = User.rec(1n+f,policy(m),LR.record(xs,ys),S.word(i),G.EmptyEnv{})
  %Equal.sym(S.Value,source,value(1n+f,xs,ys,i,m),User.raw(1n+f,policy(m),LR.record(xs,ys),S.word(i),G.EmptyEnv{})) :
    {D.see(True{},D.at(linked(child(f)),D.ready(args(True{},record(xs,ys,r,p,h,q,g),i,b)),run(m))) == _ : S.Value}
  level(True{},child(f),xs,ys,r,p,h,q,g,i,b,f,m,
    +j => nested(f,xs,ys,r,p,h,q,g,j,W.shared(b),m),+j => nested(f,xs,ys,r,p,h,q,g,j,W.shared(b),m),
    +j => nested(f,xs,ys,r,p,h,q,g,j,W.shared(b),m))
