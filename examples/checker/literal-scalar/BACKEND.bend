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
import ./DepthCall.bend as D
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./LiteralCall.bend as LC
import ./FloatTree.bend as F
import ./FloatTreeResult.bend as FR
import ./FloatTreeCall.bend as FC
import ./LiteralScalar.bend as Sc
import ./NumericState.bend as NS
import ./NumericChoice.bend as NC
import ./PROOF.bend as User

# The code with the three queries left open.
def graft(c: W.Code,+k: W.Code,+q: W.Code,+u: W.Code) -> W.Code:
  match c:
    case W.End{}: W.End{}
    case W.Step{op,t}: W.Step{op,graft(t,k,q,u)}
    case W.Block{b,t}: W.Block{graft(b,k,q,u),graft(t,k,q,u)}
    case W.Loop{b,t}: W.Loop{b,graft(t,k,q,u)}
    case W.Call{+i,+n,b,t}: W.Call{i,n,Bool.pick(W.Code,W.same_index(i,T.check_literal_tree_index()),k,
      Bool.pick(W.Code,W.same_index(i,T.check_float_constant_tree_index()),q,
        Bool.pick(W.Code,W.same_index(i,W.Groups{49n,4n}),u,b))),graft(t,k,q,u)}
    case W.IfVoid{b,t}: W.IfVoid{b,graft(t,k,q,u)}
    case W.IfElse{x,y,t}: W.IfElse{graft(x,k,q,u),graft(y,k,q,u),graft(t,k,q,u)}
    case W.If32{x,y,t}: W.If32{graft(x,k,q,u),graft(y,k,q,u),graft(t,k,q,u)}
    case W.If64{x,y,t}: W.If64{graft(x,k,q,u),graft(y,k,q,u),graft(t,k,q,u)}

def code(+c: FC.Site,+k: W.Code,+q: W.Code) -> W.Code:
  graft(T.code(),k,q,FC.query(c))

def grafted(+x: FC.Table,+t: FC.Table,+y: FC.Table,+r: Nat,+m: Nat,+a: Nat,+b: Nat) ->
  {W.attached(T.code(),[W.Query{T.target562(),3n,a},W.Query{T.target570(),3n,b}],1n+S.rows(FC.rows(t))) ==
   code(FC.here(x,t,y,r,m),LC.child(a,1n+S.rows(FC.rows(t))),FC.child(b,t)) : W.Code}:
  {==}

def first(c: W.Code) -> W.Code:
  match c:
    case W.Call{_,_,b,_}: b
    case W.Step{_,t}: first(t)
    case W.Block{b,_}: first(b)
    case _: W.End{}

def run(+c: FC.Site) -> D.Run:
  D.With{FC.modulus(c),1n+S.rows(FC.ts(c)),2n,False{}}

def args(+c: FC.Site,+i: Nat) -> W.Locals:
  W.SetAt{0n,FC.record(c),W.SetAt{1n,W.Long{i},W.BaseLocals{}}}

def asks(+c: FC.Site,+i: Nat) -> W.Flow:
  D.at(first(T.code()),D.ready(args(c,i)),run(c))

# The literal parameter query compares the node, reads its kind and
# symbol, and then the flags of the symbol.
def flagged(+x: Nat) -> Bool:
  Nat.is_ne(B.masked(64n,x,256n),0n)

def inside(+q: Cmp,v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(q)),S.Fault{},S.choose(S.bit(Cmp.is_lt(q)),v,S.Fault{}))

def compiled(+o: Cmp,+q: Cmp,+k: Bool,+h: Bool,+z: Cmp,+x: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(o)),inside(q,S.choose(S.bit(k),S.choose(S.bit(h),inside(z,S.bit(flagged(x))),S.bit(False{})),S.bit(False{}))),S.bit(False{}))

def masked(+z: Cmp,+x: Nat,+p: S.Policy) -> S.Value:
  S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,S.within(Cmp.is_lt(z),S.word(x)),S.word(256n)),S.word(0n))

def symbol_link(+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>) -> Cmp:
  Nat.cmp(L.link(n,11n),S.rows(ys))

def symbol_flags(+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>) -> Nat:
  S.cell(S.row_at(ys,L.link(n,11n)),5n)

def looked(+o: Cmp,+q: Cmp,+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+p: S.Policy) -> S.Value:
  +v = S.within(Cmp.is_lt(q),S.Good{S.Row{n}})
  S.choose(S.bit(Cmp.is_lt(o)),S.bit(False{}),S.seq(v,L.both(p,L.both(p,L.equals(p,L.child(v,2n),17n),
    S.binary(S.SignedGe32{},p,S.member(v,11n),S.word(0n))),
    S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,S.apply(~S.column,S.table(ys),S.apply(~S.pair,L.child(v,11n),S.word(5n))),S.word(256n)),S.word(0n)))))

def owns(+k: Bool,+h: Bool,z: Cmp,+x: Nat,+m: Nat) ->
  {S.choose(S.bit(k),S.choose(S.bit(h),inside(z,S.bit(flagged(x))),S.bit(False{})),S.bit(False{})) ==
   L.both(S.Modulo{m},L.both(S.Modulo{m},S.bit(k),S.bit(h)),masked(z,x,S.Modulo{m})) : S.Value}:
  match k h z:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def kind(+n: List<&2,Nat>) -> Bool:
  Nat.is_eq(L.link(n,2n),17n)

def owner(+n: List<&2,Nat>) -> Bool:
  Cmp.is_ge(Z.compare32(S.cell(n,11n),0n))

def looks(o: Cmp,q: Cmp,+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+m: Nat) ->
  {compiled(o,q,kind(n),owner(n),symbol_link(ys,n),symbol_flags(ys,n)) == looked(o,q,ys,n,S.Modulo{m}) : S.Value}:
  match o q:
    case LT{} _: {==}
    case EQ{} LT{}: owns(kind(n),owner(n),symbol_link(ys,n),symbol_flags(ys,n),m)
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: owns(kind(n),owner(n),symbol_link(ys,n),symbol_flags(ys,n),m)
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def asked(+c: FC.Site,+i: Nat) -> {Out.exact(asks(c,i)) == Sc.named(FC.policy(c),FC.source(c),S.word(i)) : S.Value}:
  +n = S.row_at(FC.xs(c),i)
  +o = Z.compare(i,0n)
  +q = Nat.cmp(i,S.rows(FC.xs(c)))
  +ys = FC.ys(c)
  %Equal.sym(S.Value,compiled(o,q,kind(n),owner(n),symbol_link(ys,n),symbol_flags(ys,n)),looked(o,q,ys,n,FC.policy(c)),looks(o,q,ys,n,FC.modulus(c))) :
    {_ == Sc.named(FC.policy(c),FC.source(c),S.word(i)) : S.Value}
  {==}

# The parts of the emitted function.
def gate(+c: FC.Site,+k: W.Code,+q: W.Code) -> W.Code:
  D.head(D.main(code(c,k,q)))

def loading(+c: FC.Site,+k: W.Code,+q: W.Code) -> W.Code:
  D.next(D.main(code(c,k,q)))

def past(c: W.Code) -> W.Code:
  match c:
    case W.Call{_,_,_,t}: t
    case W.Step{_,t}: past(t)
    case _: W.End{}

def past_query(c: W.Code) -> W.Code:
  match c:
    case W.Call{W.Groups{49n,4n},_,_,t}: t
    case W.Call{_,_,_,t}: past_query(t)
    case W.Step{_,t}: past_query(t)
    case W.If64{_,_,t}: past_query(t)
    case W.IfVoid{_,t}: past_query(t)
    case _: W.End{}

def typed(+c: FC.Site,+k: W.Code,+q: W.Code) -> W.Code:
  past_query(loading(c,k,q))

def integral(+c: FC.Site,+k: W.Code,+q: W.Code) -> W.Code:
  D.head(D.from(typed(c,k,q)))

def trees(+c: FC.Site,+k: W.Code,+q: W.Code) -> W.Code:
  D.next(D.from(typed(c,k,q)))

def caller(+c: FC.Site,+i: Nat) -> W.Locals:
  W.SetAt{5n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,FC.record(c),W.BaseLocals{}}}}

def enters(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat) ->
  {D.see(True{},D.at(code(c,k,q),D.ready(W.SetAt{1n,W.Long{i},W.SetAt{0n,FC.record(c),W.BaseLocals{}}}),run(c))) ==
   D.ends(True{},loading(c,k,q),D.at(gate(c,k,q),D.ready(caller(c,i)),run(c)),run(c)) : S.Value}:
  P.observe(D.at(code(c,k,q),D.ready(W.SetAt{1n,W.Long{i},W.SetAt{0n,FC.record(c),W.BaseLocals{}}}),run(c)))

def gated(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat) ->
  {D.at(gate(c,k,q),D.ready(caller(c,i)),run(c)) == D.at(past(gate(c,k,q)),W.resume(asks(c,i),caller(c,i)),run(c)) : W.Flow}:
  {==}

# The first test answers at once if it holds.
def opened(r: Maybe<&2,Bool>,+ls: W.Locals) -> W.Flow:
  match r:
    case Some{True{}}: D.ret(False{},Some{True{}},ls,1n)
    case Some{False{}}: D.jump(ls,0n)
    case None{}: W.Trap{}

def opens(r: Maybe<&2,Bool>,+c: FC.Site,+k: W.Code,+q: W.Code,+ls: W.Locals) ->
  {P.path(D.at(past(gate(c,k,q)),D.pushed(r,ls),run(c))) == opened(r,ls) : W.Flow}:
  match r:
    case Some{True{}}: {==}
    case Some{False{}}: {==}
    case None{}: {==}

# The row of the node, and the locals after its type is read.
def fetched(+c: FC.Site,+i: Nat) -> W.Locals:
  W.SetAt{7n,FC.node_rows(c),W.SetAt{6n,FC.node_view(c),caller(c,i)}}

def loads(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat) ->
  {P.path(D.at(loading(c,k,q),D.ready(caller(c,i)),run(c))) ==
   D.inside(Nat.cmp(i,S.rows(FC.xs(c))),P.path(D.at(typed(c,k,q),W.resume(FC.typing(c,L.link(S.row_at(FC.xs(c),i),10n),caller(c,i)),fetched(c,i)),run(c)))) : W.Flow}:
  {==}

# The query for the type leaves a word. Two comparisons select the trees.
def after(c: W.Code) -> W.Code:
  match c:
    case W.Step{_,t}: after(t)
    case W.If32{_,_,t}: t
    case _: W.End{}

def other(c: W.Code) -> W.Code:
  match c:
    case W.If32{_,x,_}: x
    case _: W.End{}

def choice(+c: FC.Site,+k: W.Code,+q: W.Code) -> W.Code:
  after(trees(c,k,q))

def judge(+c: FC.Site,+k: W.Code,+q: W.Code) -> W.Code:
  D.next(other(choice(c,k,q)))

def picked(b: Bool,+w: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Flag{b},W.SetAt{8n,W.Long{w},W.SetAt{7n,W.Long{w},ls}}}

def judged(b: Bool,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Flag{b},ls}

def small(+w: Nat) -> Bool:
  Cmp.is_le(Z.compare(w,9n))

def large(+w: Nat) -> Bool:
  Cmp.is_ge(Z.compare(w,2n))

def words(+c: FC.Site,+k: W.Code,+q: W.Code,+w: Nat,+ls: W.Locals) ->
  {P.path(D.at(typed(c,k,q),FC.returned(Some{w},ls),run(c))) ==
   D.pick(large(w),P.path(D.at(trees(c,k,q),D.ready(picked(small(w),w,ls)),run(c))),
     P.path(D.at(trees(c,k,q),D.ready(picked(False{},w,ls)),run(c)))) : W.Flow}:
  {==}

def tree(+c: FC.Site,+k: W.Code,+i: Nat,+b: W.Locals) -> W.Flow:
  D.at(k,D.ready(FC.args(False{},FC.record(c),i,0n,W.shared(b))),run(c))

# An arm of a branch ends its own block.
def arm(+c: FC.Site,+f: W.Flow) -> W.Flow:
  W.leave(D.at(W.End{},f,run(c)))

def first_tree(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+w: Nat) ->
  {P.path(D.at(trees(c,k,q),D.ready(picked(True{},w,fetched(c,i))),run(c))) ==
   P.path(D.at(choice(c,k,q),arm(c,W.resume(tree(c,k,i,picked(True{},w,fetched(c,i))),picked(True{},w,fetched(c,i)))),run(c))) : W.Flow}:
  {==}

def no_tree(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+w: Nat) ->
  {P.path(D.at(trees(c,k,q),D.ready(picked(False{},w,fetched(c,i))),run(c))) ==
   P.path(D.at(choice(c,k,q),D.pushed(Some{False{}},picked(False{},w,fetched(c,i))),run(c))) : W.Flow}:
  {==}

def held(+c: FC.Site,+k: W.Code,+q: W.Code,+b: Bool,+ls: W.Locals) -> W.Flow:
  D.at(D.store(False{},0n),W.leave(D.at(judge(c,k,q),D.ready(judged(b,ls)),run(c))),run(c))

def chosen(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+u: Bool,+w: Nat) ->
  {P.path(D.at(choice(c,k,q),D.pushed(Some{False{}},picked(u,w,fetched(c,i))),run(c))) ==
   D.pick(Nat.is_eq(w,10n),P.path(held(c,k,q,True{},picked(u,w,fetched(c,i)))),P.path(held(c,k,q,Nat.is_eq(w,11n),picked(u,w,fetched(c,i))))) : W.Flow}:
  {==}

def second_tree(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+u: Bool,+w: Nat) ->
  {P.path(held(c,k,q,True{},picked(u,w,fetched(c,i)))) ==
   P.path(D.at(D.store(False{},0n),W.leave(arm(c,W.resume(tree(c,q,i,judged(True{},picked(u,w,fetched(c,i)))),judged(True{},picked(u,w,fetched(c,i)))))),run(c))) : W.Flow}:
  {==}

def last_no(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+u: Bool,+w: Nat) ->
  {P.path(held(c,k,q,False{},picked(u,w,fetched(c,i)))) ==
   P.path(D.at(D.store(False{},0n),D.pushed(Some{False{}},judged(False{},picked(u,w,fetched(c,i)))),run(c))) : W.Flow}:
  {==}

def whole(+c: FC.Site,+f: W.Flow) -> {D.final(True{},f,run(c)) == D.final(True{},P.path(f),run(c)) : S.Value}:
  +m = run(c)
  +n : Nat = 1n+S.rows(FC.ts(c))
  +g = P.path(W.leave(P.path(f)))
  +a = P.path(D.at(D.leave(m),W.leave(f),m))
  +b = P.path(D.at(D.leave(m),W.leave(P.path(f)),m))
  +x = P.path(D.at(D.leave(m),g,m))
  same = Equal.trans(W.Flow,a,x,b,P.exec_at(D.leave(m),W.leave(f),FC.modulus(c),n,g,P.leaving(f)),
    Equal.sym(W.Flow,b,x,P.exec_at(D.leave(m),W.leave(P.path(f)),FC.modulus(c),n,g,{==})))
  %same : {W.observe(a) == W.observe(_) : S.Value}
  {==}

def settles(r: Maybe<&2,Bool>,+c: FC.Site,+ls: W.Locals) -> {P.path(arm(c,D.pushed(r,ls))) == D.pushed(r,ls) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

def left(r: Maybe<&2,Bool>,+ls: W.Locals) -> {P.path(W.leave(D.pushed(r,ls))) == D.pushed(r,ls) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

# Whatever the query for a tree does, its answer is on the stack.
def armed(+c: FC.Site,+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Bool>,eq: {Out.exact(f) == D.of(r) : S.Value}) ->
  {P.path(arm(c,W.resume(f,ls))) == D.pushed(r,ls) : W.Flow}:
  Equal.trans(W.Flow,P.path(arm(c,W.resume(f,ls))),P.path(arm(c,D.pushed(r,ls))),D.pushed(r,ls),
    D.leaves(D.at(W.End{},W.resume(f,ls),run(c)),D.at(W.End{},D.pushed(r,ls),run(c)),D.answers(W.End{},f,ls,r,run(c),eq)),settles(r,c,ls))

def twice(+c: FC.Site,+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Bool>,eq: {Out.exact(f) == D.of(r) : S.Value}) ->
  {P.path(W.leave(arm(c,W.resume(f,ls)))) == D.pushed(r,ls) : W.Flow}:
  +a = arm(c,W.resume(f,ls))
  Equal.trans(W.Flow,P.path(W.leave(a)),P.path(W.leave(D.pushed(r,ls))),D.pushed(r,ls),P.leave(a,D.pushed(r,ls),armed(c,f,ls,r,eq)),left(r,ls))

def answered(r: Maybe<&2,Bool>,+c: FC.Site,+ls: W.Locals,frame: {W.get(ls,5n) == W.Saved{} : W.Slot}) ->
  {D.final(True{},D.at(D.store(False{},0n),D.pushed(r,ls),run(c)),run(c)) == D.of(r) : S.Value}:
  match r:
    case Some{+b}: D.closed(True{},b,ls,run(c),frame)
    case None{}: D.nothing(True{},run(c))

# The final answer after the code t, once the flow into it is known.
def through(+c: FC.Site,+t: W.Code,+f: W.Flow,+g: W.Flow,+want: S.Value,eq: {P.path(f) == g : W.Flow},
            ok: {D.final(True{},D.at(t,g,run(c)),run(c)) == want : S.Value}) ->
  {D.final(True{},P.path(D.at(t,f,run(c))),run(c)) == want : S.Value}:
  +x = D.at(t,f,run(c))
  +y = D.at(t,g,run(c))
  %Equal.sym(W.Flow,P.path(x),P.path(y),P.exec_at(t,f,FC.modulus(c),1n+S.rows(FC.ts(c)),g,eq)) : {D.final(True{},_,run(c)) == want : S.Value}
  %whole(c,y) : {_ == want : S.Value}
  ok

def Tree(+c: FC.Site,+k: W.Code,+i: Nat,+r: Maybe<&2,Bool>) -> Type:
  @+b: W.Locals -> {Out.exact(tree(c,k,i,b)) == D.of(r) : S.Value}

def second(v: Bool,+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+u: Bool,+w: Nat,+y: Maybe<&2,Bool>,ask: Tree(c,q,i,y)) ->
  {D.final(True{},P.path(held(c,k,q,v,picked(u,w,fetched(c,i)))),run(c)) == D.of(D.together(Some{v},y)) : S.Value}:
  match v:
    case True{}:
      +ls = judged(True{},picked(u,w,fetched(c,i)))
      +f = tree(c,q,i,ls)
      %Equal.sym(W.Flow,P.path(held(c,k,q,True{},picked(u,w,fetched(c,i)))),P.path(D.at(D.store(False{},0n),W.leave(arm(c,W.resume(f,ls))),run(c))),second_tree(c,k,q,i,u,w)) :
        {D.final(True{},_,run(c)) == D.of(y) : S.Value}
      through(c,D.store(False{},0n),W.leave(arm(c,W.resume(f,ls))),D.pushed(y,ls),D.of(y),twice(c,f,ls,y,ask(ls)),answered(y,c,ls,{==}))
    case False{}:
      +ls = judged(False{},picked(u,w,fetched(c,i)))
      +x = D.at(D.store(False{},0n),D.pushed(Some{False{}},ls),run(c))
      %Equal.sym(W.Flow,P.path(held(c,k,q,False{},picked(u,w,fetched(c,i)))),P.path(x),last_no(c,k,q,i,u,w)) :
        {D.final(True{},_,run(c)) == S.bit(False{}) : S.Value}
      %whole(c,x) : {_ == S.bit(False{}) : S.Value}
      answered(Some{False{}},c,ls,{==})

def joined(z: Maybe<&2,Bool>,v: Bool,y: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match z:
    case None{}: None{}
    case Some{True{}}: Some{True{}}
    case Some{False{}}: D.together(Some{v},y)

def compared(a: Bool,+b: Bool,+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+u: Bool,+w: Nat,+y: Maybe<&2,Bool>,ask: Tree(c,q,i,y)) ->
  {D.final(True{},D.pick(a,P.path(held(c,k,q,True{},picked(u,w,fetched(c,i)))),P.path(held(c,k,q,b,picked(u,w,fetched(c,i))))),run(c)) ==
   D.of(D.together(Some{Bool.or(a,b)},y)) : S.Value}:
  match a:
    case True{}: second(True{},c,k,q,i,u,w,y,ask)
    case False{}: second(b,c,k,q,i,u,w,y,ask)

def settled(z: Maybe<&2,Bool>,+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+u: Bool,+w: Nat,+y: Maybe<&2,Bool>,ask: Tree(c,q,i,y)) ->
  {D.final(True{},P.path(D.at(choice(c,k,q),D.pushed(z,picked(u,w,fetched(c,i))),run(c))),run(c)) ==
   D.of(joined(z,Bool.or(Nat.is_eq(w,10n),Nat.is_eq(w,11n)),y)) : S.Value}:
  match z:
    case None{}: D.nothing(True{},run(c))
    case Some{True{}}: D.closed(True{},True{},picked(u,w,fetched(c,i)),run(c),{==})
    case Some{False{}}:
      %Equal.sym(W.Flow,P.path(D.at(choice(c,k,q),D.pushed(Some{False{}},picked(u,w,fetched(c,i))),run(c))),
        D.pick(Nat.is_eq(w,10n),P.path(held(c,k,q,True{},picked(u,w,fetched(c,i)))),P.path(held(c,k,q,Nat.is_eq(w,11n),picked(u,w,fetched(c,i))))),chosen(c,k,q,i,u,w)) :
        {D.final(True{},_,run(c)) == D.of(D.together(Some{Bool.or(Nat.is_eq(w,10n),Nat.is_eq(w,11n))},y)) : S.Value}
      compared(Nat.is_eq(w,10n),Nat.is_eq(w,11n),c,k,q,i,u,w,y,ask)

def floats(+w: Nat) -> Bool:
  Bool.or(Nat.is_eq(w,10n),Nat.is_eq(w,11n))

def started(u: Bool,+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+w: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
            one: Tree(c,k,i,x),two: Tree(c,q,i,y)) ->
  {D.final(True{},P.path(D.at(trees(c,k,q),D.ready(picked(u,w,fetched(c,i))),run(c))),run(c)) ==
   D.of(joined(D.together(Some{u},x),floats(w),y)) : S.Value}:
  match u:
    case False{}:
      %Equal.sym(W.Flow,P.path(D.at(trees(c,k,q),D.ready(picked(False{},w,fetched(c,i))),run(c))),
        P.path(D.at(choice(c,k,q),D.pushed(Some{False{}},picked(False{},w,fetched(c,i))),run(c))),no_tree(c,k,q,i,w)) :
        {D.final(True{},_,run(c)) == D.of(joined(Some{False{}},floats(w),y)) : S.Value}
      settled(Some{False{}},c,k,q,i,False{},w,y,two)
    case True{}:
      +ls = picked(True{},w,fetched(c,i))
      +f = tree(c,k,i,ls)
      +t = choice(c,k,q)
      %Equal.sym(W.Flow,P.path(D.at(trees(c,k,q),D.ready(ls),run(c))),P.path(D.at(t,arm(c,W.resume(f,ls)),run(c))),first_tree(c,k,q,i,w)) :
        {D.final(True{},_,run(c)) == D.of(joined(x,floats(w),y)) : S.Value}
      through(c,t,arm(c,W.resume(f,ls)),D.pushed(x,ls),D.of(joined(x,floats(w),y)),armed(c,f,ls,x,one(ls)),
        %Equal.sym(S.Value,D.final(True{},D.at(t,D.pushed(x,ls),run(c)),run(c)),D.final(True{},P.path(D.at(t,D.pushed(x,ls),run(c))),run(c)),whole(c,D.at(t,D.pushed(x,ls),run(c)))) :
          {_ == D.of(joined(x,floats(w),y)) : S.Value}
        settled(x,c,k,q,i,True{},w,y,two))

# The answer from the type and those of the two trees.
def total(t: Maybe<&2,Nat>,x: Maybe<&2,Bool>,y: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match t:
    case None{}: None{}
    case Some{+w}: joined(D.together(Some{Bool.and(large(w),small(w))},x),floats(w),y)

def sized(a: Bool,+b: Bool,+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+w: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
          one: Tree(c,k,i,x),two: Tree(c,q,i,y)) ->
  {D.final(True{},D.pick(a,P.path(D.at(trees(c,k,q),D.ready(picked(b,w,fetched(c,i))),run(c))),
     P.path(D.at(trees(c,k,q),D.ready(picked(False{},w,fetched(c,i))),run(c)))),run(c)) ==
   D.of(joined(D.together(Some{Bool.and(a,b)},x),floats(w),y)) : S.Value}:
  match a:
    case True{}: started(b,c,k,q,i,w,x,y,one,two)
    case False{}: started(False{},c,k,q,i,w,x,y,one,two)

def by_type(t: Maybe<&2,Nat>,+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
            one: Tree(c,k,i,x),two: Tree(c,q,i,y)) ->
  {D.final(True{},P.path(D.at(typed(c,k,q),FC.returned(t,fetched(c,i)),run(c))),run(c)) == D.of(total(t,x,y)) : S.Value}:
  match t:
    case None{}: D.nothing(True{},run(c))
    case Some{+w}:
      +ls = fetched(c,i)
      %Equal.sym(W.Flow,P.path(D.at(typed(c,k,q),FC.returned(Some{w},ls),run(c))),
        D.pick(large(w),P.path(D.at(trees(c,k,q),D.ready(picked(small(w),w,ls)),run(c))),
          P.path(D.at(trees(c,k,q),D.ready(picked(False{},w,ls)),run(c)))),words(c,k,q,w,ls)) :
        {D.final(True{},_,run(c)) == D.of(total(Some{w},x,y)) : S.Value}
      sized(large(w),small(w),c,k,q,i,w,x,y,one,two)

# The source reaches the same answer.
def pair(a: Bool,+b: Bool,+p: S.Policy) -> {L.both(p,S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def one_of(a: Bool,+b: Bool,+p: S.Policy) -> {L.either(p,S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def merged(a: Bool,b: Bool,x: Maybe<&2,Bool>,y: Maybe<&2,Bool>,+p: S.Policy) ->
  {L.either(p,L.both(p,S.bit(a),D.of(x)),L.both(p,S.bit(b),D.of(y))) == D.of(joined(D.together(Some{a},x),b,y)) : S.Value}:
  match a b x y:
    case False{} False{} _ _: {==}
    case False{} True{} _ None{}: {==}
    case False{} True{} _ Some{_}: {==}
    case True{} _ None{} _: {==}
    case True{} _ Some{True{}} _: {==}
    case True{} False{} Some{False{}} _: {==}
    case True{} True{} Some{False{}} None{}: {==}
    case True{} True{} Some{False{}} Some{_}: {==}

def decides(t: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+p: S.Policy) ->
  {Sc.decided(p,FC.type_of(t),D.of(x),D.of(y)) == D.of(total(t,x,y)) : S.Value}:
  match t:
    case None{}: {==}
    case Some{+w}:
      +a = Bool.and(large(w),small(w))
      %Equal.sym(S.Value,L.both(p,S.bit(large(w)),S.bit(small(w))),S.bit(a),pair(large(w),small(w),p)) :
        {L.either(p,L.both(p,_,D.of(x)),L.both(p,L.either(p,S.bit(Nat.is_eq(w,10n)),S.bit(Nat.is_eq(w,11n))),D.of(y))) == D.of(total(Some{w},x,y)) : S.Value}
      %Equal.sym(S.Value,L.either(p,S.bit(Nat.is_eq(w,10n)),S.bit(Nat.is_eq(w,11n))),S.bit(floats(w)),one_of(Nat.is_eq(w,10n),Nat.is_eq(w,11n),p)) :
        {L.either(p,L.both(p,S.bit(a),D.of(x)),L.both(p,_,D.of(y))) == D.of(total(Some{w},x,y)) : S.Value}
      merged(a,floats(w),x,y,p)

# The answer of the first query.
def tests(+c: FC.Site,+i: Nat) -> S.Value:
  +n = S.row_at(FC.xs(c),i)
  +ys = FC.ys(c)
  compiled(Z.compare(i,0n),Nat.cmp(i,S.rows(FC.xs(c))),kind(n),owner(n),symbol_link(ys,n),symbol_flags(ys,n))

def bounded(+q: Cmp,+v: S.Value,ok: D.Binary(v)) -> D.Binary(inside(q,v)):
  D.either(S.bit(Cmp.is_ge(q)),S.Fault{},S.choose(S.bit(Cmp.is_lt(q)),v,S.Fault{}),Unit{},D.either(S.bit(Cmp.is_lt(q)),v,S.Fault{},ok,Unit{}))

def boolean(+o: Cmp,+q: Cmp,+k: Bool,+h: Bool,+z: Cmp,+x: Nat) -> D.Binary(compiled(o,q,k,h,z,x)):
  +a = inside(z,S.bit(flagged(x)))
  +b = S.choose(S.bit(h),a,S.bit(False{}))
  +d = S.choose(S.bit(k),b,S.bit(False{}))
  D.either(S.bit(Cmp.is_ge(o)),inside(q,d),S.bit(False{}),
    bounded(q,d,D.either(S.bit(k),b,S.bit(False{}),D.either(S.bit(h),a,S.bit(False{}),bounded(z,S.bit(flagged(x)),Unit{}),Unit{}),Unit{})),Unit{})

def tested(+c: FC.Site,+i: Nat) -> Maybe<&2,Bool>:
  S.predicate(tests(c,i))

def tests_of(+c: FC.Site,+i: Nat) -> {D.of(tested(c,i)) == tests(c,i) : S.Value}:
  +n = S.row_at(FC.xs(c),i)
  +ys = FC.ys(c)
  D.kept(tests(c,i),boolean(Z.compare(i,0n),Nat.cmp(i,S.rows(FC.xs(c))),kind(n),owner(n),symbol_link(ys,n),symbol_flags(ys,n)))

def asks_of(+c: FC.Site,+i: Nat) -> {Out.exact(asks(c,i)) == D.of(tested(c,i)) : S.Value}:
  %Equal.sym(S.Value,D.of(tested(c,i)),tests(c,i),tests_of(c,i)) : {Out.exact(asks(c,i)) == _ : S.Value}
  {==}

def names(+c: FC.Site,+i: Nat) -> {Sc.named(FC.policy(c),FC.source(c),S.word(i)) == D.of(tested(c,i)) : S.Value}:
  Equal.trans(S.Value,Sc.named(FC.policy(c),FC.source(c),S.word(i)),Out.exact(asks(c,i)),D.of(tested(c,i)),
    Equal.sym(S.Value,Out.exact(asks(c,i)),Sc.named(FC.policy(c),FC.source(c),S.word(i)),asked(c,i)),asks_of(c,i))

# What follows a name that is no literal parameter.
def Asks(+c: FC.Site) -> Type:
  FC.Asks(c)

def type_link(+c: FC.Site,+i: Nat) -> Nat:
  L.link(S.row_at(FC.xs(c),i),10n)

def found(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,asks: Asks(c),one: Tree(c,k,i,x),two: Tree(c,q,i,y)) ->
  {D.final(True{},P.path(D.at(typed(c,k,q),W.resume(FC.typing(c,type_link(c,i),caller(c,i)),fetched(c,i)),run(c))),run(c)) ==
   D.of(total(FC.resolved(c,type_link(c,i)),x,y)) : S.Value}:
  +id = type_link(c,i)
  +t = FC.resolved(c,id)
  +ls = fetched(c,i)
  +f = FC.typing(c,id,caller(c,i))
  +g = FC.returned(t,ls)
  +eq = Equal.trans(S.Value,Out.exact(f),FC.answer(c,id),FC.type_of(t),asks(id,caller(c,i)),Equal.sym(S.Value,FC.type_of(t),FC.answer(c,id),FC.resolves(c,id)))
  %Equal.sym(W.Flow,P.path(D.at(typed(c,k,q),W.resume(f,ls),run(c))),P.path(D.at(typed(c,k,q),g,run(c))),
    P.exec_at(typed(c,k,q),W.resume(f,ls),FC.modulus(c),1n+S.rows(FC.ts(c)),g,
      FC.returns(t,f,ls,%eq : Out.Returns(_,ls,W.EmptyStack{},P.path(W.resume(f,ls))) Out.resume(f,ls,W.EmptyStack{})))) :
    {D.final(True{},_,run(c)) == D.of(total(t,x,y)) : S.Value}
  by_type(t,c,k,q,i,x,y,one,two)

# The source reads the type only when the node is in range.
def read(+q: Cmp,t: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(q)),t,S.Fault{})

def rest(+c: FC.Site,+q: Cmp,+w: Nat,x: S.Value,y: S.Value) -> S.Value:
  Sc.decided(FC.policy(c),F.numeric(FC.policy(c),FC.source(c),S.widen32(S.within(Cmp.is_lt(q),S.word(w)))),x,y)

def ranged(q: Cmp,+c: FC.Site,+f: W.Flow,+w: Nat,+x: S.Value,+y: S.Value,
           ok: {D.final(True{},f,run(c)) == rest(c,LT{},w,x,y) : S.Value}) ->
  {D.final(True{},D.inside(q,f),run(c)) == rest(c,q,w,x,y) : S.Value}:
  match q:
    case LT{}: ok
    case EQ{}: D.nothing(True{},run(c))
    case GT{}: D.nothing(True{},run(c))

def named(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,asks: Asks(c),one: Tree(c,k,i,x),two: Tree(c,q,i,y)) ->
  {D.final(True{},D.at(loading(c,k,q),D.ready(caller(c,i)),run(c)),run(c)) ==
   Sc.decided(FC.policy(c),F.numeric(FC.policy(c),FC.source(c),Sc.typed(FC.source(c),S.word(i))),D.of(x),D.of(y)) : S.Value}:
  +p = FC.policy(c)
  +h = Nat.cmp(i,S.rows(FC.xs(c)))
  +id = type_link(c,i)
  +t = FC.resolved(c,id)
  +w = S.cell(S.row_at(FC.xs(c),i),10n)
  +f = D.at(loading(c,k,q),D.ready(caller(c,i)),run(c))
  +g = P.path(D.at(typed(c,k,q),W.resume(FC.typing(c,id,caller(c,i)),fetched(c,i)),run(c)))
  +want = rest(c,h,w,D.of(x),D.of(y))
  %Equal.sym(S.Value,D.final(True{},f,run(c)),D.final(True{},P.path(f),run(c)),whole(c,f)) : {_ == want : S.Value}
  %Equal.sym(W.Flow,P.path(f),D.inside(h,g),loads(c,k,q,i)) : {D.final(True{},_,run(c)) == want : S.Value}
  ranged(h,c,g,w,D.of(x),D.of(y),
    %Equal.sym(S.Value,F.numeric(p,FC.source(c),S.word(id)),FC.type_of(t),
      Equal.trans(S.Value,F.numeric(p,FC.source(c),S.word(id)),FC.answer(c,id),FC.type_of(t),NC.normal(FC.ts(c),id,p),
        Equal.sym(S.Value,FC.type_of(t),FC.answer(c,id),FC.resolves(c,id)))) :
      {D.final(True{},g,run(c)) == Sc.decided(p,_,D.of(x),D.of(y)) : S.Value}
    %Equal.sym(S.Value,Sc.decided(p,FC.type_of(t),D.of(x),D.of(y)),D.of(total(t,x,y)),decides(t,x,y,p)) :
      {D.final(True{},g,run(c)) == _ : S.Value}
    found(c,k,q,i,x,y,asks,one,two))

def opening(a: Maybe<&2,Bool>,+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+v: S.Value,
            ok: {D.final(True{},D.at(loading(c,k,q),D.ready(caller(c,i)),run(c)),run(c)) == v : S.Value}) ->
  {D.ends(True{},loading(c,k,q),opened(a,caller(c,i)),run(c)) == S.choose(D.of(a),S.bit(True{}),v) : S.Value}:
  match a:
    case None{}: D.fails(True{},loading(c,k,q),run(c))
    case Some{True{}}: D.recorded(True{},loading(c,k,q),Some{True{}},caller(c,i),run(c),{==})
    case Some{False{}}: ok

def main(+c: FC.Site,+k: W.Code,+q: W.Code,+i: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,types: Asks(c),one: Tree(c,k,i,x),two: Tree(c,q,i,y)) ->
  {D.see(True{},D.at(code(c,k,q),D.ready(W.SetAt{1n,W.Long{i},W.SetAt{0n,FC.record(c),W.BaseLocals{}}}),run(c))) ==
   Sc.value(False{},FC.policy(c),FC.source(c),S.word(i),D.of(x),D.of(y)) : S.Value}:
  +ls = caller(c,i)
  +a = tested(c,i)
  +rest = past(gate(c,k,q))
  +f = D.at(gate(c,k,q),D.ready(ls),run(c))
  +v = Sc.decided(FC.policy(c),F.numeric(FC.policy(c),FC.source(c),Sc.typed(FC.source(c),S.word(i))),D.of(x),D.of(y))
  %Equal.sym(S.Value,D.see(True{},D.at(code(c,k,q),D.ready(W.SetAt{1n,W.Long{i},W.SetAt{0n,FC.record(c),W.BaseLocals{}}}),run(c))),
    D.ends(True{},loading(c,k,q),f,run(c)),enters(c,k,q,i)) : {_ == Sc.value(False{},FC.policy(c),FC.source(c),S.word(i),D.of(x),D.of(y)) : S.Value}
  %Equal.sym(S.Value,Sc.named(FC.policy(c),FC.source(c),S.word(i)),D.of(a),names(c,i)) :
    {D.ends(True{},loading(c,k,q),f,run(c)) == S.choose(_,S.bit(True{}),v) : S.Value}
  %Equal.sym(S.Value,D.ends(True{},loading(c,k,q),f,run(c)),D.ends(True{},loading(c,k,q),opened(a,ls),run(c)),
    D.moved(True{},loading(c,k,q),f,opened(a,ls),run(c),
      Equal.trans(W.Flow,P.path(f),P.path(D.at(rest,D.pushed(a,ls),run(c))),opened(a,ls),
        %Equal.sym(W.Flow,f,D.at(rest,W.resume(asks(c,i),ls),run(c)),gated(c,k,q,i)) : {P.path(_) == P.path(D.at(rest,D.pushed(a,ls),run(c))) : W.Flow}
        D.answers(rest,asks(c,i),ls,a,run(c),asks_of(c,i)),opens(a,c,k,q,ls)))) :
    {_ == S.choose(D.of(a),S.bit(True{}),v) : S.Value}
  opening(a,c,k,q,i,v,named(c,k,q,i,x,y,types,one,two))

def policy(+m: Nat) -> S.Policy:
  S.Modulo{m}

def joint(+x: FC.Table,+t: FC.Table,+y: FC.Table,+r: Nat,+m: Nat,+i: Nat,+n: Nat) ->
  {D.see(True{},D.at(code(FC.here(x,t,y,r,m),LC.child(n,1n+S.rows(FC.rows(t))),FC.child(n,t)),
     D.ready(W.SetAt{1n,W.Long{i},W.SetAt{0n,FC.record(FC.here(x,t,y,r,m)),W.BaseLocals{}}}),run(FC.here(x,t,y,r,m)))) ==
   Sc.value(False{},policy(m),FR.record(FC.rows(x),FC.rows(t),FC.rows(y)),S.word(i),
     L.trial(False{},n,policy(m),FR.record(FC.rows(x),FC.rows(t),FC.rows(y)),S.word(i),S.word(0n)),
     F.trial(F.Check{False{},False{}},n,policy(m),FR.record(FC.rows(x),FC.rows(t),FC.rows(y)),S.word(i),S.word(0n))) : S.Value}:
  +c = FC.here(x,t,y,r,m)
  +u : LC.Use = LC.Per{m,1n+S.rows(FC.rows(t))}
  +o : LC.Other = LC.Beside{FC.rows(t),FC.data(t),FC.header(t)}
  +xs = FC.rows(x)
  +ts = FC.rows(t)
  +ys = FC.rows(y)
  +s = FR.record(xs,ts,ys)
  +k = LC.child(n,1n+S.rows(ts))
  +q = FC.child(n,t)
  +a = LC.reply(n,xs,ys,i,0n,u)
  +b = FC.reply(n,c,i,0n)
  +left = L.trial(False{},n,policy(m),s,S.word(i),S.word(0n))
  +right = F.trial(F.Check{False{},False{}},n,policy(m),s,S.word(i),S.word(0n))
  +all = D.see(True{},D.at(code(c,k,q),D.ready(W.SetAt{1n,W.Long{i},W.SetAt{0n,FC.record(c),W.BaseLocals{}}}),run(c)))
  %Equal.sym(S.Value,left,LC.value(n,xs,ys,i,0n,u),Sc.same(n,False{},policy(m),xs,ts,ys,S.word(i),S.word(0n))) :
    {all == Sc.value(False{},policy(m),s,S.word(i),_,right) : S.Value}
  %LC.replies(n,xs,ys,i,0n,u) : {all == Sc.value(False{},policy(m),s,S.word(i),_,right) : S.Value}
  %FC.replies(n,c,i,0n) : {all == Sc.value(False{},policy(m),s,S.word(i),D.of(a),_) : S.Value}
  main(c,k,q,i,a,b,+id => +ls => FC.asked(x,t,y,r,m,id,ls),
    +ls => Equal.trans(S.Value,Out.exact(tree(c,k,i,ls)),LC.value(n,xs,ys,i,0n,u),D.of(a),
      LC.nested(n,xs,ys,r,FC.data(x),FC.header(x),FC.data(y),FC.header(y),o,i,0n,W.shared(ls),u),
      Equal.sym(S.Value,D.of(a),LC.value(n,xs,ys,i,0n,u),LC.replies(n,xs,ys,i,0n,u))),
    +ls => Equal.trans(S.Value,Out.exact(tree(c,q,i,ls)),FC.value(n,c,i,0n),D.of(b),
      FC.inner(n,x,t,y,r,m,i,0n,W.shared(ls)),Equal.sym(S.Value,D.of(b),FC.value(n,c,i,0n),FC.replies(n,c,i,0n))))

def T.execution(xs,ts,ys,node,r,p,h,u,g,q,o,m):
  +x : FC.Table = FC.Of{xs,p,h}
  +t : FC.Table = FC.Of{ts,u,g}
  +y : FC.Table = FC.Of{ys,q,o}
  +i = S.bits64(node)
  +r = r
  +m = m
  +s = FR.record(FC.rows(x),FC.rows(t),FC.rows(y))
  +w = S.word(i)
  +n = S.after_known(S.rows(FC.rows(x)),66n)
  +c = FC.here(x,t,y,r,m)
  +all = D.see(True{},D.at(code(c,LC.child(n,1n+S.rows(FC.rows(t))),FC.child(n,t)),
    D.ready(W.SetAt{1n,W.Long{i},W.SetAt{0n,FC.record(c),W.BaseLocals{}}}),run(c)))
  %Equal.sym(S.Value,User.source(False{},policy(m),s,w),User.answer(False{},User.limit(w),policy(m),s,w,S.word(0n)),User.sourced(False{},policy(m),s,w)) :
    {all == _ : S.Value}
  %Equal.trans(Nat,n,66n,User.limit(w),Equal.sym(Nat,66n,n,LR.waited(S.rows(FC.rows(x)),66n)),LR.counted(i)) :
    {all == User.answer(False{},_,policy(m),s,w,S.word(0n)) : S.Value}
  joint(x,t,y,r,m,i,n)
