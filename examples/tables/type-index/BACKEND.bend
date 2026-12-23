import Base
import ./Bits.bend as B
import ./Bucket.bend as Bucket
import ./PROOF.bend as Source
import ./Capture.bend as Capture
import ./CodeSplit.bend as C
import ./MemoRows.bend as Rows
import ./Mix.bend as Mix
import ./Goose.bend as G
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeHash.bend as TypeHash
import ./TypeIndex.bend as I
import ./TypeIndexAfter.bend as F
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeIndexResize.bend as R
import ./TypeIndexStep.bend as E
import ./TypeLink.bend as T
import ./TypeLinkMachine.bend as M
import ./Wasm.bend as W

def load(+t: List<&2,List<&2,Nat>>, +u: W.Slot, +i: Nat, +r: Nat, +old: W.Slot, +tail: W.Locals, +st: W.State, +g: W.Slot, +d0: Nat, +h0: Nat, +m: Nat, +rest: W.Code) ->
  {X.checked(5n,W.Fork{Cmp.is_ge(Nat.cmp(i,S.rows(t))),W.Trap{},X.checked(1n,W.Fork{Cmp.is_lt(Nat.cmp(i,S.rows(t))),X.checked(15n,
     X.go(rest,W.Run{X.row(t,i,d0,h0,X.called(i,r,old,tail)),W.EmptyStack{},W.index_state(st,W.Entry{20n,5n,X.types(d0,h0,t),u},g)},m)),W.Trap{}})}) ==
   X.go(X.stage(0n,83n,X.hashing(Target.code()),rest),W.Run{X.called(i,r,old,tail),W.EmptyStack{},W.index_state(st,W.Entry{20n,5n,X.types(d0,h0,t),u},g)},m) : W.Flow}:
  {==}

def seeded(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +tail: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, +i: W.Instr, +rest: W.Code) ->
  {W.Fork{Bool.not(Nat.is_eq(k,5n)),
     X.go(W.Step{i,rest},W.Run{W.SetAt{9n,W.Pattern{Bucket.seed()},X.keys(k,e,c,f,d,tail)},W.EmptyStack{},W.index_state(st,fs,g)},m),
     X.go(W.Step{i,rest},W.Run{W.SetAt{8n,W.Limit{True{},0n},W.SetAt{9n,W.Pattern{Bucket.seed()},X.keys(k,e,c,f,d,tail)}},W.EmptyStack{},W.index_state(st,fs,g)},m)} ==
   X.go(X.stage(0n,3n,X.mixing(Target.code()),W.Step{i,rest}),W.Run{X.keys(k,e,c,f,d,tail),W.EmptyStack{},W.index_state(st,fs,g)},m) : W.Flow}:
  {==}

def round_kind(+k: Nat, +ls: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, +rest: W.Code, seed: {W.Pattern{Bucket.seed()} == W.get(ls,9n) : W.Slot}, same: {W.Long{k} == W.get(ls,4n) : W.Slot}) ->
  {X.go(rest,X.ready(st,fs,g,W.Long{Mix.start(64n,Bucket.prime(),29n,Bucket.seed(),k)},X.shifted(X.times(S.seeded(64n,Bucket.seed(),k)),ls)),m) ==
   X.go(X.stage(3n,11n,X.mixing(Target.code()),rest),W.Run{ls,W.EmptyStack{},W.index_state(st,fs,g)},m) : W.Flow}:
  %seed : {X.go(rest,X.ready(st,fs,g,W.Long{Mix.start(64n,Bucket.prime(),29n,Bucket.seed(),k)},X.shifted(X.times(S.seeded(64n,Bucket.seed(),k)),ls)),m) ==
    X.go(X.stage(4n,10n,X.mixing(Target.code()),rest),W.index_flow(W.push(_,ls,W.EmptyStack{},W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
  %same : {X.go(rest,X.ready(st,fs,g,W.Long{Mix.start(64n,Bucket.prime(),29n,Bucket.seed(),k)},X.shifted(X.times(S.seeded(64n,Bucket.seed(),k)),ls)),m) ==
    X.go(X.stage(5n,9n,X.mixing(Target.code()),rest),W.index_flow(W.push(_,ls,X.top(W.Pattern{Bucket.seed()}),W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
  {==}

def round_edge(+h: Nat, +x: Nat, +ls: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, +rest: W.Code, same: {W.Long{x} == W.get(ls,5n) : W.Slot}) ->
  {X.go(rest,X.ready(st,fs,g,W.Long{X.mix(h,x)},X.shifted(X.times(B.exclusive(64n,h,x)),ls)),m) ==
   X.go(X.stage(14n,10n,X.mixing(Target.code()),rest),X.ready(st,fs,g,W.Long{h},ls),m) : W.Flow}:
  %same : {X.go(rest,X.ready(st,fs,g,W.Long{X.mix(h,x)},X.shifted(X.times(B.exclusive(64n,h,x)),ls)),m) ==
    X.go(X.stage(15n,9n,X.mixing(Target.code()),rest),W.index_flow(W.push(_,ls,X.top(W.Long{h}),W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
  {==}

def round_count(+h: Nat, +x: Nat, +ls: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, +rest: W.Code, same: {W.Long{x} == W.get(ls,6n) : W.Slot}) ->
  {X.go(rest,X.ready(st,fs,g,W.Long{X.mix(h,x)},X.shifted(X.times(B.exclusive(64n,h,x)),ls)),m) ==
   X.go(X.stage(24n,10n,X.mixing(Target.code()),rest),X.ready(st,fs,g,W.Long{h},ls),m) : W.Flow}:
  %same : {X.go(rest,X.ready(st,fs,g,W.Long{X.mix(h,x)},X.shifted(X.times(B.exclusive(64n,h,x)),ls)),m) ==
    X.go(X.stage(25n,9n,X.mixing(Target.code()),rest),W.index_flow(W.push(_,ls,X.top(W.Long{h}),W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
  {==}

def round_flags(+h: Nat, +x: Nat, +ls: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, +rest: W.Code, same: {W.Long{x} == W.get(ls,7n) : W.Slot}) ->
  {X.go(rest,X.ready(st,fs,g,W.Long{X.mix(h,x)},X.shifted(X.times(B.exclusive(64n,h,x)),ls)),m) ==
   X.go(X.stage(34n,10n,X.mixing(Target.code()),rest),X.ready(st,fs,g,W.Long{h},ls),m) : W.Flow}:
  %same : {X.go(rest,X.ready(st,fs,g,W.Long{X.mix(h,x)},X.shifted(X.times(B.exclusive(64n,h,x)),ls)),m) ==
    X.go(X.stage(35n,9n,X.mixing(Target.code()),rest),W.index_flow(W.push(_,ls,X.top(W.Long{h}),W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
  {==}

def round_plain(+h: Nat, +x: Nat, +ls: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, same: {W.Long{x} == W.get(ls,8n) : W.Slot}) ->
  {W.Jump{0n,X.halved(B.exclusive(64n,h,x),ls),W.index_state(st,fs,g)} ==
   X.go(X.stage(44n,14n,X.mixing(Target.code()),W.End{}),X.ready(st,fs,g,W.Long{h},ls),m) : W.Flow}:
  %same : {W.Jump{0n,X.halved(B.exclusive(64n,h,x),ls),W.index_state(st,fs,g)} ==
    X.go(X.stage(45n,13n,X.mixing(Target.code()),W.End{}),W.index_flow(W.push(_,ls,X.top(W.Long{h}),W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
  {==}

def round_array(+h: Nat, +ls: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, same: {W.Limit{True{},0n} == W.get(ls,8n) : W.Slot}) ->
  {W.Jump{0n,X.halved(B.xor_negative(h,0n),ls),W.index_state(st,fs,g)} ==
   X.go(X.stage(44n,14n,X.mixing(Target.code()),W.End{}),X.ready(st,fs,g,W.Long{h},ls),m) : W.Flow}:
  %same : {W.Jump{0n,X.halved(B.xor_negative(h,0n),ls),W.index_state(st,fs,g)} ==
    X.go(X.stage(45n,13n,X.mixing(Target.code()),W.End{}),W.index_flow(W.push(_,ls,X.top(W.Long{h}),W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
  {==}

# The four fields that both kinds of types hash alike.
def folded(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +ls: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, +rest: W.Code,
    seed: {W.Pattern{Bucket.seed()} == W.get(ls,9n) : W.Slot}, kind: {W.Long{k} == W.get(ls,4n) : W.Slot}, edge: {W.Long{e} == W.get(ls,5n) : W.Slot},
    count: {W.Long{c} == W.get(ls,6n) : W.Slot}, flags: {W.Long{f} == W.get(ls,7n) : W.Slot}) ->
  {X.go(rest,X.ready(st,fs,g,W.Long{TypeHash.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) ==
   X.go(X.stage(3n,41n,X.mixing(Target.code()),rest),W.Run{ls,W.EmptyStack{},W.index_state(st,fs,g)},m) : W.Flow}:
  +h1 = Mix.start(64n,Bucket.prime(),29n,Bucket.seed(),k)
  +l1 = X.shifted(X.times(S.seeded(64n,Bucket.seed(),k)),ls)
  +h2 = X.mix(h1,e)
  +l2 = X.shifted(X.times(B.exclusive(64n,h1,e)),l1)
  +h3 = X.mix(h2,c)
  +l3 = X.shifted(X.times(B.exclusive(64n,h2,c)),l2)
  %round_kind(k,ls,st,fs,g,m,X.stage(14n,30n,X.mixing(Target.code()),rest),seed,kind) : {X.go(rest,X.ready(st,fs,g,W.Long{TypeHash.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) == _ : W.Flow}
  %round_edge(h1,e,l1,st,fs,g,m,X.stage(24n,20n,X.mixing(Target.code()),rest),edge) : {X.go(rest,X.ready(st,fs,g,W.Long{TypeHash.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) == _ : W.Flow}
  %round_count(h2,c,l2,st,fs,g,m,X.stage(34n,10n,X.mixing(Target.code()),rest),count) : {X.go(rest,X.ready(st,fs,g,W.Long{TypeHash.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) == _ : W.Flow}
  %round_flags(h3,f,l3,st,fs,g,m,rest,flags) : {X.go(rest,X.ready(st,fs,g,W.Long{TypeHash.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) == _ : W.Flow}
  {==}

def mixed(+t: List<&2,List<&2,Nat>>, +i: Nat, +d0: Nat, +h0: Nat, +tail: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat) ->
  {X.either(t,i,W.Jump{0n,X.after_plain(t,i,X.row(t,i,d0,h0,tail)),W.index_state(st,fs,g)},W.Jump{0n,X.after_array(t,i,X.row(t,i,d0,h0,tail)),W.index_state(st,fs,g)}) ==
   X.go(X.mixing(Target.code()),W.Run{X.row(t,i,d0,h0,tail),W.EmptyStack{},W.index_state(st,fs,g)},m) : W.Flow}:
  +old = X.row(t,i,d0,h0,tail)
  +k = X.part(t,i,0n)
  +e = X.part(t,i,1n)
  +c = X.part(t,i,2n)
  +f = X.part(t,i,5n)
  +d = X.part(t,i,3n)
  +h = X.shared(t,i)
  +left : W.Locals = X.seeds(old)
  +right : W.Locals = W.SetAt{8n,W.Limit{True{},0n},X.seeds(old)}
  +goal = X.either(t,i,W.Jump{0n,X.after_plain(t,i,old),W.index_state(st,fs,g)},W.Jump{0n,X.after_array(t,i,old),W.index_state(st,fs,g)})
  +rounds = X.stage(3n,41n,X.mixing(Target.code()),X.stage(44n,14n,X.mixing(Target.code()),W.End{}))
  %seeded(k,e,c,f,d,W.SetAt{14n,W.Record{Nat.add(d0,Nat.mul(i,180n)),0n,X.loaded(t,i)},W.SetAt{5n,W.Rows{d0,180n,X.identity(),t},W.SetAt{14n,X.types(d0,h0,t),tail}}},
      st,fs,g,m,W.Get{9n},X.stage(4n,54n,X.mixing(Target.code()),W.End{})) :
    {goal == _ : W.Flow}
  %folded(k,e,c,f,left,st,fs,g,m,X.stage(44n,14n,X.mixing(Target.code()),W.End{}),{==},{==},{==},{==},{==}) :
    {goal == X.either(t,i,_,X.go(rounds,W.Run{right,W.EmptyStack{},W.index_state(st,fs,g)},m)) : W.Flow}
  %folded(k,e,c,f,right,st,fs,g,m,X.stage(44n,14n,X.mixing(Target.code()),W.End{}),{==},{==},{==},{==},{==}) :
    {goal == X.either(t,i,X.go(X.stage(44n,14n,X.mixing(Target.code()),W.End{}),X.ready(st,fs,g,W.Long{h},X.trailing(t,i,left)),m),_) : W.Flow}
  %round_plain(h,d,X.trailing(t,i,left),st,fs,g,m,{==}) :
    {goal == X.either(t,i,_,X.go(X.stage(44n,14n,X.mixing(Target.code()),W.End{}),X.ready(st,fs,g,W.Long{h},X.trailing(t,i,right)),m)) : W.Flow}
  %round_array(h,X.trailing(t,i,right),st,fs,g,m,{==}) :
    {goal == X.either(t,i,W.Jump{0n,X.after_plain(t,i,old),W.index_state(st,fs,g)},_) : W.Flow}
  {==}

def hashed(+t: List<&2,List<&2,Nat>>, +u: W.Slot, +i: Nat, +r: Nat, +old: W.Slot, +tail: W.Locals, +st: W.State, +g: W.Slot, +d0: Nat, +h0: Nat, +m: Nat) ->
  {X.inside(i,t,X.either(t,i,
     W.Jump{0n,W.SetAt{1n,W.Long{X.result(X.plain(t,i))},X.after_plain(t,i,X.row(t,i,d0,h0,X.called(i,r,old,tail)))},W.index_state(st,W.Entry{20n,5n,X.types(d0,h0,t),u},g)},
     W.Jump{0n,W.SetAt{1n,W.Long{X.result(X.array(t,i))},X.after_array(t,i,X.row(t,i,d0,h0,X.called(i,r,old,tail)))},W.index_state(st,W.Entry{20n,5n,X.types(d0,h0,t),u},g)})) ==
   X.go(X.hashing(Target.code()),W.Run{X.called(i,r,old,tail),W.EmptyStack{},W.index_state(st,W.Entry{20n,5n,X.types(d0,h0,t),u},g)},m) : W.Flow}:
  +fs : W.Slot = W.Entry{20n,5n,X.types(d0,h0,t),u}
  +ls = X.row(t,i,d0,h0,X.called(i,r,old,tail))
  +goal = X.inside(i,t,X.either(t,i,
     W.Jump{0n,W.SetAt{1n,W.Long{X.result(X.plain(t,i))},X.after_plain(t,i,ls)},W.index_state(st,fs,g)},
     W.Jump{0n,W.SetAt{1n,W.Long{X.result(X.array(t,i))},X.after_array(t,i,ls)},W.index_state(st,fs,g)}))
  %load(t,u,i,r,old,tail,st,g,d0,h0,m,W.Block{X.mixing(Target.code()),C.after(84n,X.hashing(Target.code()))}) : {goal == _ : W.Flow}
  %mixed(t,i,d0,h0,X.called(i,r,old,tail),st,fs,g,m) :
    {goal == X.inside(i,t,X.go(C.after(84n,X.hashing(Target.code())),W.restore(W.EmptyStack{},W.leave(_)),m)) : W.Flow}
  {==}

def opened(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +rest: W.Code) ->
  {X.checked(8n,W.Fork{Bool.not(Cmp.is_lt(Z.compare(n,S.rows(t)))),
     W.Jump{1n,W.SetAt{11n,X.types(d0,h0,t),W.index_locals(W.Mutable{r,0n,old},x,y)},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},
     X.checked(11n,X.go(rest,W.Run{X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,8n,[S.Ones{64n}]}})},m))}) ==
   X.go(X.stage(0n,77n,X.append(Target.code()),rest),W.Run{W.index_locals(W.Mutable{r,0n,old},x,y),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m) : W.Flow}:
  {==}

# Copy the new row behind the others and publish the length.
def Stored(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +h: Nat, +ls: W.Locals, +rest: W.Code) -> Type:
  {X.publishing(b,h,X.go(rest,W.Run{X.published(n,b,h,ls),W.Push{W.Long{n},W.Push{W.Mutable{r,0n,old},W.EmptyStack{}}},
      W.index_state(X.frame(),X.fields(t,a,X.behind(b,h),n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,16n,[S.Scalar{h},S.Ones{64n}]}})},m)) ==
   X.go(X.stage(78n,68n,X.append(Target.code()),rest),W.Run{ls,W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,8n,[S.Ones{64n}]}})},m) : W.Flow}

def stored_plain(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +h: Nat, +rest: W.Code) ->
  Stored(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,h,W.SetAt{1n,W.Long{h},X.after_plain(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))},rest):
  {==}

def stored_array(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +h: Nat, +rest: W.Code) ->
  Stored(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,h,W.SetAt{1n,W.Long{h},X.after_array(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))},rest):
  {==}

def Closed(+body: W.Code, +c: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +h: Nat, +ls: W.Locals) -> Type:
  {X.counted(X.nested(body,a,c,n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2) ==
   X.turned(X.go(W.Call{W.Groups{52n,1n},2n,body,C.after(147n,X.append(Target.code()))},W.Run{X.published(n,b,h,ls),W.Push{W.Long{n},W.Push{W.Mutable{r,0n,old},W.EmptyStack{}}},
      W.index_state(X.frame(),X.fields(t,a,c,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,16n,[S.Scalar{h},S.Ones{64n}]}})},m)) : W.IndexTurn}

def closed_plain(+body: W.Code, +c: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +h: Nat) ->
  Closed(body,c,t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,h,W.SetAt{1n,W.Long{h},X.after_plain(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))}):
  {==}

def closed_array(+body: W.Code, +c: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +h: Nat) ->
  Closed(body,c,t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,h,W.SetAt{1n,W.Long{h},X.after_array(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))}):
  {==}

def hash_equal(n: Nat) -> {True{} == Nat.is_eq(n,n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+n: hash_equal(n)

def single(b: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) -> {1n == S.rows(W.index_behind(b,cells)) : Nat}:
  match b:
    case Nil{}: {==}
    case x <> b: single(b,cells)

def one_more(n: Nat) -> {1n+n == Nat.add(n,1n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+n: Equal.cong(Nat,Nat,+x => 1n+x,1n+n,Nat.add(n,1n),one_more(n))

# The reservation always covers exactly the new row.
def fits_now(+b: List<&2,List<&2,Nat>>, +h: Nat) -> {True{} == X.current(b,h) : Bool}:
  %single(b,X.cells(h)) : {True{} == Bool.and(Bool.and(Nat.is_eq(S.rows(b),S.rows(b)),Nat.is_eq(S.rows(b),S.rows(b))),Bool.and(Nat.is_eq(S.rows(b),S.rows(b)),Nat.is_eq(1n,_))) : Bool}
  %hash_equal(S.rows(b)) : {True{} == Bool.and(Bool.and(_,_),Bool.and(_,True{})) : Bool}
  {==}

def fits_next(+b: List<&2,List<&2,Nat>>, +h: Nat) -> {True{} == X.longer(b,h) : Bool}:
  %single(b,X.cells(h)) : {True{} == Nat.is_eq(1n+S.rows(b),Nat.add(S.rows(b),_)) : Bool}
  %one_more(S.rows(b)) : {True{} == Nat.is_eq(1n+S.rows(b),_) : Bool}
  hash_equal(S.rows(b))

def rest_plain(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2) ==
   X.turned(X.go(C.after(78n,X.append(Target.code())),W.Run{W.SetAt{1n,W.Long{X.result(X.plain(t,n))},X.after_plain(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,8n,[S.Ones{64n}]}})},m)) : W.IndexTurn}:
  +h = X.result(X.plain(t,n))
  +c = X.behind(b,h)
  +goal = X.counted(X.nested(Target.callee180(),a,c,n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2)
  %stored_plain(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,h,C.after(146n,X.append(Target.code()))) : {goal == X.turned(_) : W.IndexTurn}
  +end = X.turned(X.go(C.after(146n,X.append(Target.code())),W.Run{X.published(n,b,h,W.SetAt{1n,W.Long{X.result(X.plain(t,n))},X.after_plain(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))}),W.Push{W.Long{n},W.Push{W.Mutable{r,0n,old},W.EmptyStack{}}},
      W.index_state(X.frame(),X.fields(t,a,c,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,16n,[S.Scalar{h},S.Ones{64n}]}})},m))
  %fits_now(b,h) : {goal == Bool.pick(W.IndexTurn,_,Bool.pick(W.IndexTurn,X.longer(b,h),end,W.BadIndex{}),W.BadIndex{}) : W.IndexTurn}
  %fits_next(b,h) : {goal == Bool.pick(W.IndexTurn,_,end,W.BadIndex{}) : W.IndexTurn}
  closed_plain(Target.callee180(),c,t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,h)

def rest_array(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2) ==
   X.turned(X.go(C.after(78n,X.append(Target.code())),W.Run{W.SetAt{1n,W.Long{X.result(X.array(t,n))},X.after_array(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,8n,[S.Ones{64n}]}})},m)) : W.IndexTurn}:
  +h = X.result(X.array(t,n))
  +c = X.behind(b,h)
  +goal = X.counted(X.nested(Target.callee180(),a,c,n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2)
  %stored_array(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,h,C.after(146n,X.append(Target.code()))) : {goal == X.turned(_) : W.IndexTurn}
  +end = X.turned(X.go(C.after(146n,X.append(Target.code())),W.Run{X.published(n,b,h,W.SetAt{1n,W.Long{X.result(X.array(t,n))},X.after_array(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))}),W.Push{W.Long{n},W.Push{W.Mutable{r,0n,old},W.EmptyStack{}}},
      W.index_state(X.frame(),X.fields(t,a,c,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,16n,[S.Scalar{h},S.Ones{64n}]}})},m))
  %fits_now(b,h) : {goal == Bool.pick(W.IndexTurn,_,Bool.pick(W.IndexTurn,X.longer(b,h),end,W.BadIndex{}),W.BadIndex{}) : W.IndexTurn}
  %fits_next(b,h) : {goal == Bool.pick(W.IndexTurn,_,end,W.BadIndex{}) : W.IndexTurn}
  closed_array(Target.callee180(),c,t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,h)

# The code of the hash stays opaque while the visit runs up to it.
def enter(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +inner: W.Code, +rest: W.Code) ->
  {X.guarded(t,n,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},X.turned(X.go(rest,W.restore(W.EmptyStack{},W.leave(X.go(inner,W.Run{X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,8n,[S.Ones{64n}]}})},m))),m))) ==
   X.turned(X.go(X.stage(0n,77n,X.append(Target.code()),W.Block{inner,rest}),W.Run{W.index_locals(W.Mutable{r,0n,old},x,y),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m)) : W.IndexTurn}:
  %opened(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,W.Block{inner,rest}) : {X.guarded(t,n,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},X.turned(X.go(rest,W.restore(W.EmptyStack{},W.leave(X.go(inner,W.Run{X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Enlarge{W.Filled{16n,8n,[S.Ones{64n}]}})},m))),m))) == X.turned(_) : W.IndexTurn}
  {==}

def chosen(+t: List<&2,List<&2,Nat>>, +n: Nat, +leave: W.IndexTurn, +lp: W.Locals, +la: W.Locals, +st: W.State, +m: Nat, +i: W.Instr, +rest: W.Code, +f: W.Flow,
    +one: W.IndexTurn, +two: W.IndexTurn,
    hash: {X.inside(n,t,X.either(t,n,W.Jump{0n,lp,st},W.Jump{0n,la,st})) == f : W.Flow},
    plain: {one == X.turned(X.go(W.Step{i,rest},W.Run{lp,W.EmptyStack{},st},m)) : W.IndexTurn},
    array: {two == X.turned(X.go(W.Step{i,rest},W.Run{la,W.EmptyStack{},st},m)) : W.IndexTurn}) ->
  {X.visited(t,n,leave,one,two) == X.guarded(t,n,leave,X.turned(X.go(W.Step{i,rest},W.restore(W.EmptyStack{},W.leave(f)),m))) : W.IndexTurn}:
  %hash : {X.visited(t,n,leave,one,two) == X.guarded(t,n,leave,X.turned(X.go(W.Step{i,rest},W.restore(W.EmptyStack{},W.leave(_)),m))) : W.IndexTurn}
  %plain : {X.visited(t,n,leave,one,two) == X.visited(t,n,leave,_,X.turned(X.go(W.Step{i,rest},W.Run{la,W.EmptyStack{},st},m))) : W.IndexTurn}
  %array : {X.visited(t,n,leave,one,two) == X.visited(t,n,leave,one,_) : W.IndexTurn}
  {==}

def appended(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.visited(t,n,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),
     X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2)) ==
   W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},x,y,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) : W.IndexTurn}:
  +leave : W.IndexTurn = W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)}
  +rest = C.after(78n,X.append(Target.code()))
  +one = X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2)
  +two = X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2)
  +fs : W.Slot = X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2)
  +g : W.Slot = W.Enlarge{W.Filled{16n,8n,[S.Ones{64n}]}}
  +f = X.go(X.hashing(Target.code()),W.Run{X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old),W.EmptyStack{},W.index_state(X.frame(),fs,g)},m)
  Equal.trans(W.IndexTurn,X.visited(t,n,leave,one,two),X.guarded(t,n,leave,X.turned(X.go(rest,W.restore(W.EmptyStack{},W.leave(f)),m))),
      X.turned(X.go(X.stage(0n,77n,X.append(Target.code()),W.Block{X.hashing(Target.code()),rest}),W.Run{W.index_locals(W.Mutable{r,0n,old},x,y),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m)),
    chosen(t,n,leave,W.SetAt{1n,W.Long{X.result(X.plain(t,n))},X.after_plain(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))},W.SetAt{1n,W.Long{X.result(X.array(t,n))},X.after_array(t,n,X.row(t,n,d0,h0,X.begun(t,b,n,x,y,r,d0,h0,d2,h2,old)))},W.index_state(X.frame(),fs,g),m,W.Get{1n},C.after(79n,X.append(Target.code())),f,one,two,
      hashed(t,W.Entry{68n,16n,X.grown(68n,d1,h1,a),W.Entry{72n,17n,X.grown(72n,d2,h2,b),W.Entry{76n,18n,W.Long{n},W.Unknown{}}}},n,r,old,X.opened(t,b,n,d0,h0,d2,h2,W.index_locals(W.Mutable{r,0n,old},x,y)),X.frame(),g,d0,h0,m),
      rest_plain(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m),rest_array(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m)),
    enter(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,X.hashing(Target.code()),rest))

def doubled(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +y: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Long{y},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) ==
   Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t))))),
     W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Long{y}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Long{y}}) : W.IndexTurn}:
  {==}

def exit_relinked(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +y: Nat, +r: Nat,
             +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Long{y},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) ==
   Bool.pick(W.IndexTurn,Cmp.is_ge(Z.compare(x,y)),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Long{y}},
     X.again(X.both(X.nested(Target.callee180(),a,b,x,r,d1,h1,d2,h2,m)),
       X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,x,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,x,r,d1,h1,d2,h2,m)),
         n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,x,1n)},W.Long{y})) : W.IndexTurn}:
  {==}

def wipe(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +x: Nat, +rest: W.Code) ->
  {X.checked(12n,W.Fork{Cmp.is_lt(Z.compare(x,0n)),W.Trap{},X.checked(5n,
     X.all(rest,W.Run{X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{})),W.Push{W.Flag{True{}},W.EmptyStack{}},W.index_state(X.frame(),X.fields(t,Nil{},b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit))}) ==
   X.all(X.stage(42n,72n,X.rebuild(Target.code()),rest),W.Run{X.start(r,old,W.Long{x},W.Unknown{}),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit) : W.Flow}:
  {==}

def size(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +x: Nat, +rest: W.Code) ->
  {X.checked(1n,W.Fork{Z.high(32n,x),W.Trap{},
     X.all(rest,W.Run{X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}))),W.Push{W.Flag{Nat.is_gt(B.low(32n,x),0n)},W.EmptyStack{}},W.index_state(X.frame(),X.fields(t,Nil{},b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit)}) ==
   X.all(X.stage(114n,11n,X.rebuild(Target.code()),rest),W.Run{X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{})),W.Push{W.Flag{True{}},W.EmptyStack{}},W.index_state(X.frame(),X.fields(t,Nil{},b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit) : W.Flow}:
  {==}

def refill(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +x: Nat, +rest: W.Code, +more: Bool) ->
  {W.Fork{more,X.refilled(X.missing(x),B.low(32n,x),X.filled(X.missing(x),Target.code(),X.missing(x),X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}))),m),
     X.all(rest,W.Run{X.relinking(n,X.missing(x),X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{})))),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}))),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit)),W.Trap{}} ==
   X.all(X.stage(125n,21n,X.rebuild(Target.code()),rest),W.Run{X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}))),W.Push{W.Flag{more},W.EmptyStack{}},W.index_state(X.frame(),X.fields(t,Nil{},b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit) : W.Flow}:
  {==}

def row(+j: Nat, +k: Nat, +a: List<&2,List<&2,Nat>>, +x: Nat, +d1: Nat, +h1: Nat, +tail: W.Locals, +m: Nat) ->
  {W.index_fill_turn(1n+j,X.copy(Target.code()),19n,X.copying(k,X.sized(x,X.wiped(a,x,d1,h1,tail))),68n,16n,X.frame(),X.filler(),m) == W.IndexRow{[S.Ones{64n},S.Ones{64n}]} : W.IndexFill}:
  {==}

# Keep the cells opaque. Unfolding -1 would build 2^64 - 1.
def onward(+j: Nat, +cells: List<&2,S.Cell>, +step: W.IndexFill, +later: S.Value,
           one: {step == W.IndexRow{cells} : W.IndexFill}, rest: {later == S.table(S.repeated_cells(j,cells)) : S.Value}) ->
  {W.index_fill_next(step,later) == S.table(S.repeated_cells(1n+j,cells)) : S.Value}:
  %Equal.sym(W.IndexFill,step,W.IndexRow{cells},one) : {W.index_fill_next(_,later) == S.table(S.repeated_cells(1n+j,cells)) : S.Value}
  %Equal.sym(S.Value,later,S.table(S.repeated_cells(j,cells)),rest) :
    {W.index_fill_next(W.IndexRow{cells},_) == S.table(S.repeated_cells(1n+j,cells)) : S.Value}
  {==}

def fill(left: Nat, +k: Nat, +a: List<&2,List<&2,Nat>>, +x: Nat, +d1: Nat, +h1: Nat, +tail: W.Locals, +m: Nat, +cells: List<&2,S.Cell>,
         +same: {W.IndexRow{[S.Ones{64n},S.Ones{64n}]} == W.IndexRow{cells} : W.IndexFill}) ->
  {X.filled(left,Target.code(),k,X.sized(x,X.wiped(a,x,d1,h1,tail)),m) == S.table(S.repeated_cells(left,cells)) : S.Value}:
  match left:
    case 0n: {==}
    case 1n+j:
      +j = j
      +step = W.index_fill_turn(1n+j,X.copy(Target.code()),19n,X.copying(k,X.sized(x,X.wiped(a,x,d1,h1,tail))),68n,16n,X.frame(),X.filler(),m)
      onward(j,cells,step,X.filled(j,Target.code(),k,X.sized(x,X.wiped(a,x,d1,h1,tail)),m),
        Equal.trans(W.IndexFill,step,W.IndexRow{[S.Ones{64n},S.Ones{64n}]},W.IndexRow{cells},row(j,k,a,x,d1,h1,tail,m),same),fill(j,k,a,x,d1,h1,tail,m,cells,same))

def left(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +p: Nat, +at: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat,
      +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, +tail: W.Locals, +m: Nat, +limit: Nat) ->
  {M.resumed(Target.callee180(),W.Jump{0n,M.frame(i,k,W.Long{p},at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)}},m,limit) ==
   M.ending(a,ys,i,k,S.Good{S.Pair{S.Word{p},S.Word{at}}}) : S.Value}:
  Equal.sym(S.Value,M.ending(a,ys,i,k,S.Good{S.Pair{S.Word{p},S.Word{at}}}),
   M.resumed(Target.callee180(),W.Jump{0n,M.frame(i,k,W.Long{p},at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)}},m,limit),
   T.ends_row(a,ys,i,k,p,at))

def running(n: Nat, +i: Nat, +k: Nat, p: W.Slot, +at: Nat, +r: Nat, +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, tail: W.Locals,
            +a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat, +limit: Nat) -> S.Value:
  +n = n
  M.resumed(Target.callee180(),W.rounds_by(~W.scheduled,n,M.body(Target.callee180()),W.scheduled(n,M.body(Target.callee180()),
    M.frame(i,k,p,at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)},m),m),m,limit)

def loop(n: Nat, +i: Nat, +k: Nat, +p: Nat, +at: Nat, +r: Nat, +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, +tail: W.Locals,
         +a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat, +limit: Nat) ->
  {running(n,i,k,W.Long{p},at,r,old,x,y,z,w,tail,a,ys,d0,h0,d1,h1,m,limit) ==
   M.ending(a,ys,i,k,S.trail_from(1n+n,ys,0n,True{},i,S.Word{p},at)) : S.Value}:
  match n:
    case 0n:
      M.same(Z.compare(at,0n),Z.compare(at,i),Nat.cmp(at,S.rows(ys)),
        T.closed(a,ys,i,k,S.Word{p},at),S.Fault{},a,ys,i,k,S.Good{S.Pair{S.Word{p},S.Word{at}}},S.Fault{},
        left(a,ys,i,k,p,at,r,d0,h0,d1,h1,old,x,y,z,w,tail,m,limit),{==})
    case 1n+j:
      +j = j
      +next = S.cell(S.row_at(ys,at),0n)
      +head : W.Slot = M.table(72n,d1,h1,ys)
      +row : W.Slot = W.Rows{d1,16n,W.SliceAt{72n,M.columns()},ys}
      +after : W.Locals = W.SetAt{5n,W.Long{next},W.SetAt{6n,row,W.SetAt{2n,head,W.SetAt{4n,W.Long{at},M.frame(i,k,W.Long{p},at,r,old,x,y,z,w,tail)}}}}
      M.same(Z.compare(at,0n),Z.compare(at,i),Nat.cmp(at,S.rows(ys)),
        T.closed(a,ys,i,k,S.Word{p},at),running(j,i,k,W.Long{at},next,r,old,head,row,z,w,after,a,ys,d0,h0,d1,h1,m,limit),
        a,ys,i,k,S.Good{S.Pair{S.Word{p},S.Word{at}}},S.trail_from(1n+j,ys,0n,True{},i,S.Word{at},next),
        left(a,ys,i,k,p,at,r,d0,h0,d1,h1,old,x,y,z,w,tail,m,limit),
        loop(j,i,k,at,next,r,old,head,row,z,w,after,a,ys,d0,h0,d1,h1,m,limit))

def link_entered(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +at: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat,
      +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, +tail: W.Locals, +m: Nat, +limit: Nat) ->
  {M.resumed(Target.callee180(),W.Jump{0n,M.frame(i,k,W.Limit{True{},0n},at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)}},m,limit) ==
   M.ending(a,ys,i,k,S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}}) : S.Value}:
  Equal.sym(S.Value,M.ending(a,ys,i,k,S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}}),
   M.resumed(Target.callee180(),W.Jump{0n,M.frame(i,k,W.Limit{True{},0n},at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)}},m,limit),
   T.ends_none(a,ys,i,k,at))

# The first visit has no previous row. Its index is the constant -1.
def search(n: Nat, +i: Nat, +k: Nat, +at: Nat, +r: Nat, +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, +tail: W.Locals,
         +a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat, +limit: Nat) ->
  {running(n,i,k,W.Limit{True{},0n},at,r,old,x,y,z,w,tail,a,ys,d0,h0,d1,h1,m,limit) ==
   M.ending(a,ys,i,k,S.trail_from(1n+n,ys,0n,True{},i,S.Limit{True{},0n},at)) : S.Value}:
  match n:
    case 0n:
      M.same(Z.compare(at,0n),Z.compare(at,i),Nat.cmp(at,S.rows(ys)),
        T.closed(a,ys,i,k,S.Limit{True{},0n},at),S.Fault{},a,ys,i,k,S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}},S.Fault{},
        link_entered(a,ys,i,k,at,r,d0,h0,d1,h1,old,x,y,z,w,tail,m,limit),{==})
    case 1n+j:
      +j = j
      +next = S.cell(S.row_at(ys,at),0n)
      +head : W.Slot = M.table(72n,d1,h1,ys)
      +row : W.Slot = W.Rows{d1,16n,W.SliceAt{72n,M.columns()},ys}
      +after : W.Locals = W.SetAt{5n,W.Long{next},W.SetAt{6n,row,W.SetAt{2n,head,W.SetAt{4n,W.Long{at},M.frame(i,k,W.Limit{True{},0n},at,r,old,x,y,z,w,tail)}}}}
      M.same(Z.compare(at,0n),Z.compare(at,i),Nat.cmp(at,S.rows(ys)),
        T.closed(a,ys,i,k,S.Limit{True{},0n},at),running(j,i,k,W.Long{at},next,r,old,head,row,z,w,after,a,ys,d0,h0,d1,h1,m,limit),
        a,ys,i,k,S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}},S.trail_from(1n+j,ys,0n,True{},i,S.Word{at},next),
        link_entered(a,ys,i,k,at,r,d0,h0,d1,h1,old,x,y,z,w,tail,m,limit),
        loop(j,i,k,at,next,r,old,head,row,z,w,after,a,ys,d0,h0,d1,h1,m,limit))

# The locals when the search starts. The values left by the code before
# it are only read back through the first nine slots.
def entry(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat) -> W.Locals:
  +old = M.fields(a,b,d0,h0,d1,h1)
  +head : W.Slot = M.table(68n,d0,h0,a)
  +row : W.Slot = W.Rows{d0,16n,W.SliceAt{68n,M.columns()},a}
  +links : W.Slot = M.table(72n,d1,h1,b)
  +link : W.Slot = W.Rows{d1,16n,W.SliceAt{72n,M.columns()},b}
  W.SetAt{5n,W.Long{S.cell(S.row_at(a,k),0n)},W.SetAt{6n,W.Long{k},W.SetAt{5n,row,W.SetAt{2n,head,W.SetAt{4n,W.Limit{True{},0n},
  W.SetAt{4n,W.Long{S.cell(S.row_at(a,k),1n)},W.SetAt{4n,row,W.SetAt{2n,head,W.SetAt{4n,W.Limit{True{},0n},
  W.SetAt{2n,W.Existing{i,W.RowData{16n,W.SliceAt{72n,M.columns()}},0n},W.SetAt{5n,W.Long{i},W.SetAt{4n,link,W.SetAt{2n,links,
  W.SetAt{3n,W.Long{k},W.SetAt{2n,head,W.SetAt{3n,link,W.SetAt{2n,links,W.SetAt{1n,W.Long{i},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}}}}}}}}}}}}}}

def scan(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) -> W.Flow:
  +n = S.rows(b)
  W.rounds_by(~W.scheduled,n,M.body(Target.callee180()),W.scheduled(n,M.body(Target.callee180()),
    M.frame(i,k,W.Limit{True{},0n},S.cell(S.row_at(a,k),0n),r,M.fields(a,b,d0,h0,d1,h1),M.table(68n,d0,h0,a),W.Long{k},W.Unknown{},W.Unknown{},
      entry(a,b,i,k,r,d0,h0,d1,h1)),W.Editing{W.Saved{},M.fields(a,S.replaced(b,i,0n,S.all_ones(b)),d0,h0,d1,h1)},m),m)

def gap(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) -> S.Value:
  +limit : Nat = 1n+S.rows(b)
  M.resumed(Target.callee180(),M.drive(W.End{},scan(a,b,i,O.bucket(a,b,i),r,d0,h0,d1,h1,m),m,limit),m,limit)

def split(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) ->
  {X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m) ==
   T.inserted(a,b,i,S.all_ones(b),Nat.cmp(i,S.rows(b)),gap(a,b,i,r,d0,h0,d1,h1,m)) : S.Value}:
  {==}

def bounded(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +n: Nat, same: {S.rows(ys) == n : Nat}) ->
  {M.ending(a,ys,i,k,S.trail_from(1n+n,ys,0n,True{},i,S.Limit{True{},0n},S.cell(S.row_at(a,k),0n))) == T.search(a,ys,i,k) : S.Value}:
  %same : {M.ending(a,ys,i,k,S.trail_from(1n+_,ys,0n,True{},i,S.Limit{True{},0n},S.cell(S.row_at(a,k),0n))) == T.search(a,ys,i,k) : S.Value}
  {==}

def found(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) ->
  {gap(a,b,i,r,d0,h0,d1,h1,m) == T.search(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i)) : S.Value}:
  +k = O.bucket(a,b,i)
  +ys = S.replaced(b,i,0n,S.all_ones(b))
  +at = S.cell(S.row_at(a,k),0n)
  +limit : Nat = 1n+S.rows(b)
  +flow = scan(a,b,i,k,r,d0,h0,d1,h1,m)
  %Equal.sym(W.Flow,M.drive(W.End{},flow,m,limit),flow,M.finished(flow,m,limit)) :
    {M.resumed(Target.callee180(),_,m,limit) == T.search(a,ys,i,k) : S.Value}
  %Equal.sym(S.Value,M.resumed(Target.callee180(),flow,m,limit),
    M.ending(a,ys,i,k,S.trail_from(1n+S.rows(b),ys,0n,True{},i,S.Limit{True{},0n},at)),
    search(S.rows(b),i,k,at,r,M.fields(a,b,d0,h0,d1,h1),M.table(68n,d0,h0,a),W.Long{k},W.Unknown{},W.Unknown{},
      entry(a,b,i,k,r,d0,h0,d1,h1),a,ys,d0,h0,d1,h1,m,limit)) : {_ == T.search(a,ys,i,k) : S.Value}
  bounded(a,ys,i,k,S.rows(b),Rows.length(b,i,0n,S.all_ones(b)))

def linked(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) ->
  {X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m) ==
   T.inserted(a,b,i,S.all_ones(b),Nat.cmp(i,S.rows(b)),T.search(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i))) : S.Value}:
  +minus = S.all_ones(b)
  +c = Nat.cmp(i,S.rows(b))
  %found(a,b,i,r,d0,h0,d1,h1,m) : {X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m) == T.inserted(a,b,i,minus,c,_) : S.Value}
  split(a,b,i,r,d0,h0,d1,h1,m)

def called(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat) ->
  {T.source(S.Good{O.owner(a,b)},S.word(i),S.Modulo{m}) ==
   T.inserted(a,b,i,S.all_ones(b),Nat.cmp(i,S.rows(b)),T.search(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i))) : S.Value}:
  T.opened(a,b,i,S.all_ones(b),S.word(S.difference(64n,S.rows(a),1n)),{==})

# The optimized callee and the source of type_link give one result.
def call_nested(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) ->
  {T.source(K.pair(S.Table{a},S.Table{b}),S.word(i),S.Modulo{m}) == X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m) : S.Value}:
  +end = T.inserted(a,b,i,S.all_ones(b),Nat.cmp(i,S.rows(b)),T.search(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i)))
  Equal.trans(S.Value,T.source(K.pair(S.Table{a},S.Table{b}),S.word(i),S.Modulo{m}),end,X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m),
    called(a,b,i,m),Equal.sym(S.Value,X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m),end,linked(a,b,i,r,d0,h0,d1,h1,m)))

def turns(k: Nat, body: W.Code, r: Nat, old: W.Slot, m: Nat, turn: W.IndexTurn) -> W.IndexTurn:
  W.index_turns(k,turn,body,W.Mutable{r,0n,old},32n,m)

def stops(+k: Nat, +body: W.Code, +r: Nat, +old: W.Slot, +m: Nat) -> {W.BadIndex{} == turns(k,body,r,old,m,W.BadIndex{}) : W.IndexTurn}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

def leaves(+k: Nat, +body: W.Code, +r: Nat, +old: W.Slot, +m: Nat, +fs: W.Slot, +x: W.Slot, +y: W.Slot) ->
  {W.LeaveIndex{fs,x,y} == turns(k,body,r,old,m,W.LeaveIndex{fs,x,y}) : W.IndexTurn}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

# One more visit. The body stays opaque.
def call_again(+k: Nat, +body: W.Code, +r: Nat, +old: W.Slot, +m: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +y: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat) ->
  {turns(k,body,r,old,m,W.index_visit(body,W.Mutable{r,0n,old},W.Long{x},W.Long{y},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)) ==
   turns(1n+k,body,r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Long{y}}) : W.IndexTurn}:
  {==}

def call_sorted(c: Cmp, o: Cmp, array: Bool, +leave: W.IndexTurn, +one: W.IndexTurn, +two: W.IndexTurn, +left: S.Value, +s1: S.Value, +s2: S.Value, -h: W.IndexTurn -> S.Value,
           ends: {h(leave) == left : S.Value}, bad: {h(W.BadIndex{}) == S.Fault{} : S.Value}, first: {h(one) == s1 : S.Value}, second: {h(two) == s2 : S.Value}) ->
  {h(Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(c)),leave,Bool.pick(W.IndexTurn,Cmp.is_ge(o),W.BadIndex{},Bool.pick(W.IndexTurn,Cmp.is_lt(o),
     Bool.pick(W.IndexTurn,Bool.not(array),one,two),W.BadIndex{})))) ==
   S.choose(S.bit(Cmp.is_lt(c)),S.within(Cmp.is_lt(o),S.choose(S.bit(Bool.not(array)),s1,s2)),left) : S.Value}:
  match c o array:
    case EQ{} _ _: ends
    case GT{} _ _: ends
    case LT{} LT{} False{}: first
    case LT{} LT{} True{}: second
    case LT{} EQ{} _: bad
    case LT{} GT{} _: bad

def call_ends(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat) ->
  {X.finished(Target.code(),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y},r,old,m,limit) == K.full(t,n,S.Table{a},S.Table{b}) : S.Value}:
  {==}

def call_stopped(+k: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat) -> {X.finished(Target.code(),turns(k,X.append(Target.code()),r,old,m,W.BadIndex{}),r,old,m,limit) == S.Fault{} : S.Value}:
  %stops(k,X.append(Target.code()),r,old,m) : {X.finished(Target.code(),_,r,old,m,limit) == S.Fault{} : S.Value}
  {==}

def call_ended(+k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat) ->
  {X.finished(Target.code(),turns(k,X.append(Target.code()),r,old,m,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y}),r,old,m,limit) == K.full(t,n,S.Table{a},S.Table{b}) : S.Value}:
  %leaves(k,X.append(Target.code()),r,old,m,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y) : {X.finished(Target.code(),_,r,old,m,limit) == K.full(t,n,S.Table{a},S.Table{b}) : S.Value}
  call_ends(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,limit)

def call_more(+j: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +value: S.Value,
    next: {X.finished(Target.code(),turns(j,X.append(Target.code()),r,old,m,W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},W.Long{n},W.Long{16n},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,limit) == value : S.Value}) ->
  {X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{n},W.Long{16n}}),r,old,m,limit) == value : S.Value}:
  %call_again(j,X.append(Target.code()),r,old,m,t,a,b,n,n,16n,d0,h0,d1,h1,d2,h2) : {X.finished(Target.code(),_,r,old,m,limit) == value : S.Value}
  next

# The append loop, from the visit with k more visits to go.
def adds(k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat) ->
  {X.finished(Target.code(),turns(k,X.append(Target.code()),r,old,m,W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},x,y,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,limit) == I.adds(False{},1n+k,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  match k:
    case 0n:
      %appended(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m) : {X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,_),r,old,m,limit) == I.adds(False{},1n,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
      %Equal.sym(S.Value,S.chain(I.added(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},0n,S.Modulo{m},r)),
         S.within(Nat.is_lt(n,S.rows(t)),S.choose(S.bit(Bool.not(Nat.is_eq(X.part(t,n,0n),5n))),E.step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},+r => I.adds(False{},0n,S.Modulo{m},r)),E.step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},+r => I.adds(False{},0n,S.Modulo{m},r)))),E.added(t,n,a,b,m,+r => I.adds(False{},0n,S.Modulo{m},r))) :
        {X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,X.visited(t,n,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2))),r,old,m,limit) ==
         S.choose(S.bit(Cmp.is_lt(Z.compare(n,S.rows(t)))),_,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
      call_sorted(Z.compare(n,S.rows(t)),Nat.cmp(n,S.rows(t)),Nat.is_eq(X.part(t,n,0n),5n),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},
        X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),K.full(t,n,S.Table{a},S.Table{b}),E.step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},+r => I.adds(False{},0n,S.Modulo{m},r)),E.step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},+r => I.adds(False{},0n,S.Modulo{m},r)),v => X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,v),r,old,m,limit),
        call_ended(0n,t,a,b,n,W.index_long(x),W.index_long(y),r,d0,h0,d1,h1,d2,h2,old,m,limit),call_stopped(0n,r,d0,h0,d1,h1,d2,h2,old,m,limit),
        F.after(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),a,X.behind(b,X.result(X.plain(t,n))),n,S.Modulo{m},
        call_nested(a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},d0,h0,d1,h1,d2,h2,
        v => X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,v),r,old,m,limit),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},0n,S.Modulo{m},r)),call_stopped(0n,r,d0,h0,d1,h1,d2,h2,old,m,limit),+a => +b => {==}),
        F.after(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),a,X.behind(b,X.result(X.array(t,n))),n,S.Modulo{m},
        call_nested(a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},d0,h0,d1,h1,d2,h2,
        v => X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,v),r,old,m,limit),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},0n,S.Modulo{m},r)),call_stopped(0n,r,d0,h0,d1,h1,d2,h2,old,m,limit),+a => +b => {==}))

    case 1n+j:
      +j = j
      %appended(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m) : {X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,_),r,old,m,limit) == I.adds(False{},1n+1n+j,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
      %Equal.sym(S.Value,S.chain(I.added(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+j,S.Modulo{m},r)),
         S.within(Nat.is_lt(n,S.rows(t)),S.choose(S.bit(Bool.not(Nat.is_eq(X.part(t,n,0n),5n))),E.step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},+r => I.adds(False{},1n+j,S.Modulo{m},r)),E.step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},+r => I.adds(False{},1n+j,S.Modulo{m},r)))),E.added(t,n,a,b,m,+r => I.adds(False{},1n+j,S.Modulo{m},r))) :
        {X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,X.visited(t,n,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2))),r,old,m,limit) ==
         S.choose(S.bit(Cmp.is_lt(Z.compare(n,S.rows(t)))),_,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
      call_sorted(Z.compare(n,S.rows(t)),Nat.cmp(n,S.rows(t)),Nat.is_eq(X.part(t,n,0n),5n),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},
        X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),K.full(t,n,S.Table{a},S.Table{b}),E.step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},+r => I.adds(False{},1n+j,S.Modulo{m},r)),E.step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},+r => I.adds(False{},1n+j,S.Modulo{m},r)),v => X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,v),r,old,m,limit),
        call_ended(1n+j,t,a,b,n,W.index_long(x),W.index_long(y),r,d0,h0,d1,h1,d2,h2,old,m,limit),call_stopped(1n+j,r,d0,h0,d1,h1,d2,h2,old,m,limit),
        F.after(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),a,X.behind(b,X.result(X.plain(t,n))),n,S.Modulo{m},
        call_nested(a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},d0,h0,d1,h1,d2,h2,
        v => X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,v),r,old,m,limit),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},1n+j,S.Modulo{m},r)),call_stopped(1n+j,r,d0,h0,d1,h1,d2,h2,old,m,limit),+a => +b => call_more(j,t,a,b,S.sum(64n,n,1n),r,d0,h0,d1,h1,d2,h2,old,m,limit,I.adds(False{},1n+j,S.Modulo{m},K.full(t,S.sum(64n,n,1n),S.Table{a},S.Table{b})),adds(j,t,a,b,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},r,d0,h0,d1,h1,d2,h2,old,m,limit))),
        F.after(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),a,X.behind(b,X.result(X.array(t,n))),n,S.Modulo{m},
        call_nested(a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},d0,h0,d1,h1,d2,h2,
        v => X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,v),r,old,m,limit),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},1n+j,S.Modulo{m},r)),call_stopped(1n+j,r,d0,h0,d1,h1,d2,h2,old,m,limit),+a => +b => call_more(j,t,a,b,S.sum(64n,n,1n),r,d0,h0,d1,h1,d2,h2,old,m,limit,I.adds(False{},1n+j,S.Modulo{m},K.full(t,S.sum(64n,n,1n),S.Table{a},S.Table{b})),adds(j,t,a,b,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},r,d0,h0,d1,h1,d2,h2,old,m,limit))))

def idle(f: W.Flow, +m: Nat, +limit: Nat) -> {f == X.all(W.End{},f,m,limit) : W.Flow}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Fork{b,l,r}: {==}
    case W.Trap{}: {==}

# Enter a loop whose body starts like that of the append loop.
def looped(+rest: W.Code, +next: W.Code, +first: W.IndexTurn, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +k: Nat,
    same: {W.index_visit(X.scanning(rest),W.Mutable{r,0n,old},W.index_long(x),W.index_long(y),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) == first : W.IndexTurn}) ->
  {X.all(next,X.left(turns(k,X.scanning(rest),r,old,m,first),r,old),m,1n+k) ==
   X.all(W.Block{W.Loop{X.scanning(rest),W.End{}},next},X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y},r,old),m,1n+k) : W.Flow}:
  %same : {X.all(next,X.left(turns(k,X.scanning(rest),r,old,m,_),r,old),m,1n+k) ==
    X.all(W.Block{W.Loop{X.scanning(rest),W.End{}},next},X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y},r,old),m,1n+k) : W.Flow}
  +turn = turns(k,X.scanning(rest),r,old,m,W.index_visit(X.scanning(rest),W.Mutable{r,0n,old},W.index_long(x),W.index_long(y),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m))
  %idle(W.index_left(turn,W.Mutable{r,0n,old},32n),m,1n+k) : {X.all(next,X.left(turn,r,old),m,1n+k) == X.all(next,W.restore(W.EmptyStack{},W.leave(_)),m,1n+k) : W.Flow}
  {==}

def last_loop() -> {W.Block{W.Loop{X.scanning(C.after(2n,X.append(Target.code()))),W.End{}},C.after(3n,X.main(Target.code()))} == C.after(2n,X.main(Target.code())) : W.Code}:
  {==}

def append_code() -> {X.append(Target.code()) == X.scanning(C.after(2n,X.append(Target.code()))) : W.Code}:
  {==}

# Both states leave the relink loop in the same way.
def twice(+c: W.Code, turn: W.IndexTurn, +r: Nat, +old: W.Slot, +m: Nat, +limit: Nat) ->
  {X.all(c,X.left(turn,r,old),m,limit) == X.all(c,W.restore(W.EmptyStack{},W.leave(X.left(turn,r,old))),m,limit) : W.Flow}:
  match turn:
    case W.LeaveIndex{fs,x,y}: {==}
    case W.AgainIndex{fs,x,y}: {==}
    case W.BadIndex{}: {==}

def appends(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.linked(Target.code(),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y},r,old,m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  +limit : Nat = 1n+S.rows(t)
  +turn : W.IndexTurn = W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y}
  +rest = C.after(2n,X.append(Target.code()))
  +next = C.after(3n,X.main(Target.code()))
  +visit = W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},W.index_long(x),W.index_long(y),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)
  %twice(C.after(2n,X.main(Target.code())),turn,r,old,m,limit) : {X.ending(Target.code(),_,m,limit) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %last_loop() : {X.ending(Target.code(),X.all(_,X.left(turn,r,old),m,limit),m,limit) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %looped(rest,next,visit,t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,S.rows(t),
     %append_code() : {W.index_visit(_,W.Mutable{r,0n,old},W.index_long(x),W.index_long(y),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) == visit : W.IndexTurn} {==}) :
    {X.ending(Target.code(),_,m,limit) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %append_code() : {X.ending(Target.code(),X.all(next,X.left(turns(S.rows(t),_,r,old,m,visit),r,old),m,limit),m,limit) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  adds(S.rows(t),t,a,b,n,W.index_long(x),W.index_long(y),r,d0,h0,d1,h1,d2,h2,old,m,limit)

def relink_stopped(+k: Nat, +t: List<&2,List<&2,Nat>>, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) -> {X.linked(Target.code(),turns(k,X.relink(Target.code()),r,old,m,W.BadIndex{}),r,old,m,1n+S.rows(t)) == S.Fault{} : S.Value}:
  %stops(k,X.relink(Target.code()),r,old,m) : {X.linked(Target.code(),_,r,old,m,1n+S.rows(t)) == S.Fault{} : S.Value}
  {==}

def relink_ended(+k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.linked(Target.code(),turns(k,X.relink(Target.code()),r,old,m,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y}),r,old,m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  %leaves(k,X.relink(Target.code()),r,old,m,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y) : {X.linked(Target.code(),_,r,old,m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  appends(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m)

def relink_sorted(c: Cmp, +leave: W.IndexTurn, +next: W.IndexTurn, v: S.Value, +stay: S.Atom, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, -h: W.IndexTurn -> S.Value,
           ends: {h(leave) == g(S.Good{stay}) : S.Value}, more: {h(next) == S.chain(v,+x => S.chain(f(x),g)) : S.Value}) ->
  {h(Bool.pick(W.IndexTurn,Cmp.is_ge(c),leave,next)) == S.chain(S.choose(S.bit(Cmp.is_lt(c)),S.chain(v,f),S.Good{stay}),g) : S.Value}:
  match c:
    case LT{}:
      %Equal.sym(S.Value,S.chain(S.chain(v,f),g),S.chain(v,+x => S.chain(f(x),g)),E.flat(v,f,g)) : {h(next) == _ : S.Value}
      more
    case EQ{}: ends
    case GT{}: ends

def relink_more(+j: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +i: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +value: S.Value,
    next: {X.linked(Target.code(),turns(j,X.relink(Target.code()),r,old,m,W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{i},W.Long{q},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,limit) == value : S.Value}) ->
  {X.linked(Target.code(),turns(1n+j,X.relink(Target.code()),r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}}),r,old,m,limit) == value : S.Value}:
  %call_again(j,X.relink(Target.code()),r,old,m,t,a,b,n,i,q,d0,h0,d1,h1,d2,h2) : {X.linked(Target.code(),_,r,old,m,limit) == value : S.Value}
  next

# The relink loop, from the visit with k more visits to go.
def relinks(k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +i: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.linked(Target.code(),turns(k,X.relink(Target.code()),r,old,m,W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{i},W.Long{q},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,1n+S.rows(t)) ==
   S.chain(I.relinks(False{},1n+k,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i),S.word(q)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  match k:
    case 0n:
      %Equal.sym(W.IndexTurn,W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{i},W.Long{q},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m),
          Bool.pick(W.IndexTurn,Cmp.is_ge(Z.compare(i,q)),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}},X.again(X.both(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,i,1n)},W.Long{q})),exit_relinked(t,a,b,n,i,q,r,d0,h0,d1,h1,d2,h2,old,m)) :
        {X.linked(Target.code(),turns(0n,X.relink(Target.code()),r,old,m,_),r,old,m,1n+S.rows(t)) == S.chain(I.relinks(False{},1n,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i),S.word(q)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
      relink_sorted(Z.compare(i,q),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}},
        X.again(X.both(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,i,1n)},W.Long{q}),
        I.link(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i)),I.record(t,S.Table{a},S.Table{b},S.Word{n}),+r => S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},0n,S.Modulo{m},r,i,S.word(q))),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r),
        v => X.linked(Target.code(),turns(0n,X.relink(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),relink_ended(0n,t,a,b,n,W.Long{i},W.Long{q},r,d0,h0,d1,h1,d2,h2,old,m),
        F.after(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m),a,b,i,S.Modulo{m},call_nested(a,b,i,r,d1,h1,d2,h2,m),t,n,n,W.Long{S.sum(64n,i,1n)},W.Long{q},d0,h0,d1,h1,d2,h2,
          v => X.linked(Target.code(),turns(0n,X.relink(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),+r => S.chain(S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},0n,S.Modulo{m},r,i,S.word(q))),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),relink_stopped(0n,t,r,d0,h0,d1,h1,d2,h2,old,m),+a => +b => {==}))
    case 1n+j:
      +j = j
      %Equal.sym(W.IndexTurn,W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{i},W.Long{q},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m),
          Bool.pick(W.IndexTurn,Cmp.is_ge(Z.compare(i,q)),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}},X.again(X.both(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,i,1n)},W.Long{q})),exit_relinked(t,a,b,n,i,q,r,d0,h0,d1,h1,d2,h2,old,m)) :
        {X.linked(Target.code(),turns(1n+j,X.relink(Target.code()),r,old,m,_),r,old,m,1n+S.rows(t)) == S.chain(I.relinks(False{},1n+1n+j,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i),S.word(q)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
      relink_sorted(Z.compare(i,q),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}},
        X.again(X.both(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,i,1n)},W.Long{q}),
        I.link(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i)),I.record(t,S.Table{a},S.Table{b},S.Word{n}),+r => S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},1n+j,S.Modulo{m},r,i,S.word(q))),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r),
        v => X.linked(Target.code(),turns(1n+j,X.relink(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),relink_ended(1n+j,t,a,b,n,W.Long{i},W.Long{q},r,d0,h0,d1,h1,d2,h2,old,m),
        F.after(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m),a,b,i,S.Modulo{m},call_nested(a,b,i,r,d1,h1,d2,h2,m),t,n,n,W.Long{S.sum(64n,i,1n)},W.Long{q},d0,h0,d1,h1,d2,h2,
          v => X.linked(Target.code(),turns(1n+j,X.relink(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),+r => S.chain(S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},1n+j,S.Modulo{m},r,i,S.word(q))),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),relink_stopped(1n+j,t,r,d0,h0,d1,h1,d2,h2,old,m),+a => +b => relink_more(j,t,a,b,n,S.sum(64n,i,1n),q,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),S.chain(I.relinks(False{},1n+j,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(S.sum(64n,i,1n)),S.word(q)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),relinks(j,t,a,b,n,S.sum(64n,i,1n),q,r,d0,h0,d1,h1,d2,h2,old,m))))

# The code between the doubling loop and the relink loop.
def middle(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +rest: W.Code) ->
  {X.resized(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.all(rest,W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit)) ==
   X.all(X.stage(42n,104n,X.rebuild(Target.code()),rest),X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},r,old),m,limit) : W.Flow}:
  +goal = X.resized(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.all(rest,W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit))
  %wipe(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,limit,x,X.stage(114n,32n,X.rebuild(Target.code()),rest)) : {goal == _ : W.Flow}
  %size(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,limit,x,X.stage(125n,21n,X.rebuild(Target.code()),rest)) :
    {goal == X.checked(12n,W.Fork{Cmp.is_lt(Z.compare(x,0n)),W.Trap{},X.checked(5n,_)}) : W.Flow}
  %refill(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,limit,x,rest,Nat.is_gt(B.low(32n,x),0n)) :
    {goal == X.checked(12n,W.Fork{Cmp.is_lt(Z.compare(x,0n)),W.Trap{},X.checked(5n,X.checked(1n,W.Fork{Z.high(32n,x),W.Trap{},_}))}) : W.Flow}
  {==}

def passing(+x: Nat, +fill: S.Value, +f: W.Flow, +m: Nat, +limit: Nat) ->
  {X.appending(Target.code(),X.resized(x,fill,f),m,limit) == R.checks(x,fill,X.appending(Target.code(),f,m,limit)) : S.Value}:
  {==}

def comparing(rest: W.Code) -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Get{4n},W.Step{W.GeS64{},rest}}}

def relink_loop() -> {W.Block{W.Loop{comparing(C.after(3n,X.relink(Target.code()))),W.End{}},W.End{}} == C.after(146n,X.rebuild(Target.code())) : W.Code}:
  {==}

def relink_code() -> {X.relink(Target.code()) == comparing(C.after(3n,X.relink(Target.code()))) : W.Code}:
  {==}

def relooped(+rest: W.Code, +first: W.IndexTurn, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +c: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +k: Nat,
    same: {W.index_visit(comparing(rest),W.Mutable{r,0n,old},W.Long{0n},W.Long{n},X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),32n,m) == first : W.IndexTurn}) ->
  {X.left(turns(k,comparing(rest),r,old,m,first),r,old) ==
   X.all(W.Block{W.Loop{comparing(rest),W.End{}},W.End{}},W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+k) : W.Flow}:
  +turn = turns(k,comparing(rest),r,old,m,W.index_visit(comparing(rest),W.Mutable{r,0n,old},W.Long{0n},W.Long{n},X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),32n,m))
  %same : {X.left(turns(k,comparing(rest),r,old,m,_),r,old) ==
   X.all(W.Block{W.Loop{comparing(rest),W.End{}},W.End{}},W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+k) : W.Flow}
  %idle(W.restore(W.EmptyStack{},W.leave(X.all(W.End{},W.index_left(turn,W.Mutable{r,0n,old},32n),m,1n+k))),m,1n+k) : {X.left(turn,r,old) == _ : W.Flow}
  %idle(W.index_left(turn,W.Mutable{r,0n,old},32n),m,1n+k) : {X.left(turn,r,old) == W.restore(W.EmptyStack{},W.leave(_)) : W.Flow}
  {==}

# Relink every old row into the new buckets c, then append the others.
def rebuild_relinked(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +c: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.appending(Target.code(),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t)) ==
   S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  +visit = W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{0n},W.Long{n},X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),32n,m)
  +limit : Nat = 1n+S.rows(t)
  %relink_loop() : {X.appending(Target.code(),X.all(_,W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit),m,limit) == S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %relooped(C.after(3n,X.relink(Target.code())),visit,t,a,b,c,n,x,r,d0,h0,d1,h1,d2,h2,old,m,S.rows(t),%relink_code() : {W.index_visit(_,W.Mutable{r,0n,old},W.Long{0n},W.Long{n},X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),32n,m) == visit : W.IndexTurn} {==}) :
    {X.appending(Target.code(),_,m,limit) == S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %relink_code() : {X.appending(Target.code(),X.left(turns(S.rows(t),_,r,old,m,visit),r,old),m,limit) == S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  relinks(S.rows(t),t,c,b,n,0n,n,r,d0,h0,d1,h1,d2,h2,old,m)

def filled_in(ok: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +c: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +m: Nat, -g: @+v:S.Value -> S.Value) ->
  {S.within(ok,S.chain(I.relinks(False{},k,S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),g)) ==
   S.chain(S.chain(S.update(S.within(ok,S.table(c)),K.full(t,n,S.Table{Nil{}},S.Table{b}),16n), +r => S.bind(S.member(r,18n), +limit => I.relinks(False{},k,S.Modulo{m},r,S.word(0n),limit))),g) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def source(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +k: Nat, +m: Nat, -g: @+v:S.Value -> S.Value) ->
  {S.within(S.enlarges(0n,x),S.chain(I.relinks(False{},k,S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(S.shortfall(0n,x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),g)) ==
   S.chain(I.filling(False{},k,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),g) : S.Value}:
  filled_in(S.enlarges(0n,x),t,a,b,S.repeated_cells(S.shortfall(0n,x),[S.Ones{64n},S.Ones{64n}]),n,k,m,g)

def middle_code() -> {X.stage(42n,104n,X.rebuild(Target.code()),C.after(146n,X.rebuild(Target.code()))) == C.after(42n,X.rebuild(Target.code())) : W.Code}:
  {==}

# Everything behind the doubling loop.
def rebuilds(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.sizing(Target.code(),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},r,old,m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  %middle_code() : {X.appending(Target.code(),X.all(_,X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},r,old),m,1n+S.rows(t)),m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %middle(t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),C.after(146n,X.rebuild(Target.code()))) : {X.appending(Target.code(),_,m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,X.appending(Target.code(),X.resized(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t))),m,1n+S.rows(t)),
     R.checks(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.appending(Target.code(),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t))),passing(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t))) : {_ == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),S.table(S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])),fill(X.missing(x),X.missing(x),a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}),m,[S.Ones{64n},S.Ones{64n}],{==})) :
    {R.checks(x,_,X.appending(Target.code(),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(_),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t))) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,X.appending(Target.code(),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}]),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t)),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),rebuild_relinked(t,a,b,S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}]),n,x,r,d0,h0,d1,h1,d2,h2,old,m)) :
    {R.checks(x,S.table(S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])),_) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,R.checks(x,S.table(S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),S.within(S.enlarges(0n,x),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),R.allowed(x,[S.Ones{64n},S.Ones{64n}],S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)))) :
    {_ == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,S.within(S.enlarges(0n,x),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),S.within(S.enlarges(0n,x),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(S.shortfall(0n,x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),
     R.exact(x,size => S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(S.shortfall(0n,size),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)))) : {_ == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  source(t,a,b,n,x,1n+S.rows(t),m,+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))

def visited(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) == Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t))))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}}) : W.IndexTurn}:
  {==}

def size_again(+k: Nat, +body: W.Code, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {turns(k,body,r,old,m,W.index_visit(body,W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)) == turns(1n+k,body,r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}}) : W.IndexTurn}:
  {==}

def size_more(+j: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +value: S.Value, next: {X.sizing(Target.code(),turns(j,X.double(Target.code()),r,old,m,W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,1n+S.rows(t)) == value : S.Value}) ->
  {X.sizing(Target.code(),turns(1n+j,X.double(Target.code()),r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}}),r,old,m,1n+S.rows(t)) == value : S.Value}:
  %size_again(j,X.double(Target.code()),t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m) : {X.sizing(Target.code(),_,r,old,m,1n+S.rows(t)) == value : S.Value}
  next

def size_ended(+k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.sizing(Target.code(),turns(k,X.double(Target.code()),r,old,m,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}}),r,old,m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  %leaves(k,X.double(Target.code()),r,old,m,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}) : {X.sizing(Target.code(),_,r,old,m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  rebuilds(t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m)

def size_sorted(c: Cmp, +leave: W.IndexTurn, +next: W.IndexTurn, +double: S.Value, +x: Nat, -f: @+v:S.Value -> S.Value, -h: W.IndexTurn -> S.Value,
           ends: {h(leave) == f(S.word(x)) : S.Value}, more: {h(next) == S.bind(double,f) : S.Value}) ->
  {h(Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(c)),leave,next)) == S.bind(S.choose(S.bit(Cmp.is_lt(c)),double,S.word(x)),f) : S.Value}:
  match c:
    case LT{}: more
    case EQ{}: ends
    case GT{}: ends

# The doubling loop, from the visit with k more visits to go.
def sizes(k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.sizing(Target.code(),turns(k,X.double(Target.code()),r,old,m,W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,1n+S.rows(t)) == S.bind(I.sizes(1n+k,S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}:
  match k:
    case 0n:
      %Equal.sym(W.IndexTurn,W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m),Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t))))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}}),visited(t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m)) :
        {X.sizing(Target.code(),turns(0n,X.double(Target.code()),r,old,m,_),r,old,m,1n+S.rows(t)) == S.bind(I.sizes(1n,S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
      size_sorted(Z.compare(x,S.multiply(64n,2n,S.rows(t))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}},I.sizes(0n,S.Modulo{m},S.table(t),S.word(B.low(64n,B.shift(1n,x)))),x,+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),
        v => X.sizing(Target.code(),turns(0n,X.double(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),size_ended(0n,t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m),{==})
    case 1n+j:
      +j = j
      %Equal.sym(W.IndexTurn,W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m),Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t))))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}}),visited(t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m)) :
        {X.sizing(Target.code(),turns(1n+j,X.double(Target.code()),r,old,m,_),r,old,m,1n+S.rows(t)) == S.bind(I.sizes(1n+1n+j,S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
      size_sorted(Z.compare(x,S.multiply(64n,2n,S.rows(t))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}},I.sizes(1n+j,S.Modulo{m},S.table(t),S.word(B.low(64n,B.shift(1n,x)))),x,+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),
        v => X.sizing(Target.code(),turns(1n+j,X.double(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),size_ended(1n+j,t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m),size_more(j,t,a,b,n,B.low(64n,B.shift(1n,x)),r,d0,h0,d1,h1,d2,h2,old,m,S.bind(I.sizes(1n+j,S.Modulo{m},S.table(t),S.word(B.low(64n,B.shift(1n,x)))),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),sizes(j,t,a,b,n,B.low(64n,B.shift(1n,x)),r,d0,h0,d1,h1,d2,h2,old,m)))

def prologue(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +main: W.Code) ->
  {X.ending(Target.code(),X.all(main,W.Run{W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit),m,limit) ==
   W.index_observe(X.all(C.take(20n,Target.code(),W.Block{main,C.after(21n,Target.code())}),W.Run{W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}},W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit)) : S.Value}:
  {==}

# The visit starts with the comparison of the two lengths.
def test(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +one: W.Code, +two: W.Code) ->
  {X.checked(8n,W.Fork{Bool.not(Nat.is_eq(n,S.rows(t))),X.all(W.Block{one,two},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})}}) ==
   X.all(W.Block{C.block(0n,X.main(Target.code())),W.Block{one,two}},W.Run{W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit) : W.Flow}:
  {==}

def short(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +one: W.Code, +two: W.Code) ->
  {X.checked(10n,W.Fork{Bool.not(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},
     X.all(W.Block{one,two},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit)}) ==
   X.all(X.stage(0n,41n,X.rebuild(Target.code()),W.Block{one,two}),W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit) : W.Flow}:
  {==}

def doubling(rest: W.Code) -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Const64{2n},W.Step{W.Get{0n},rest}}}

def double_code() -> {doubling(C.after(3n,X.double(Target.code()))) == X.double(Target.code()) : W.Code}:
  {==}

def rebuild_code() -> {X.stage(0n,41n,X.rebuild(Target.code()),W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))}) == X.rebuild(Target.code()) : W.Code}:
  {==}

def main_code() -> {W.Block{C.block(0n,X.main(Target.code())),W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))}} == X.main(Target.code()) : W.Code}:
  {==}

def whole_code() -> {C.take(20n,Target.code(),W.Block{X.main(Target.code()),C.after(21n,Target.code())}) == Target.code() : W.Code}:
  {==}

# Enter the doubling loop. The locals set on the way do not matter to it.
def whole_entered(+rest: W.Code, +next: W.Code, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +x: Nat, +k: Nat) ->
  {X.all(next,X.left(turns(k,doubling(rest),r,old,m,W.index_visit(doubling(rest),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old),m,1n+k) == X.all(W.Block{W.Loop{doubling(rest),W.End{}},next},W.Run{W.SetAt{3n,W.Long{x},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+k) : W.Flow}:
  +turn = turns(k,doubling(rest),r,old,m,W.index_visit(doubling(rest),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m))
  %idle(W.index_left(turn,W.Mutable{r,0n,old},32n),m,1n+k) : {X.all(next,X.left(turn,r,old),m,1n+k) == X.all(next,W.restore(W.EmptyStack{},W.leave(_)),m,1n+k) : W.Flow}
  {==}

def grows(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +x: Nat) ->
  {X.appending(Target.code(),X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{x},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)) == S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}:
  %whole_entered(C.after(3n,X.double(Target.code())),C.after(42n,X.rebuild(Target.code())),t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,x,S.rows(t)) : {X.appending(Target.code(),_,m,1n+S.rows(t)) == S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %Equal.sym(W.Code,doubling(C.after(3n,X.double(Target.code()))),X.double(Target.code()),double_code()) : {X.sizing(Target.code(),turns(S.rows(t),_,r,old,m,W.index_visit(_,W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,1n+S.rows(t)) == S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  sizes(S.rows(t),t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m)

# Enter the append loop past the rebuild.
def resumed(+rest: W.Code, +next: W.Code, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +k: Nat) ->
  {X.all(W.Block{W.Loop{X.scanning(rest),W.End{}},next},W.restore(W.EmptyStack{},W.leave(X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{},W.Unknown{}},r,old))),m,1n+k) == X.all(W.Block{W.Loop{X.scanning(rest),W.End{}},next},W.restore(W.EmptyStack{},W.leave(W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})})),m,1n+k) : W.Flow}:
  {==}

def stays(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) -> {X.appending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  %last_loop() : {X.ending(Target.code(),X.all(_,W.restore(W.EmptyStack{},W.leave(W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})})),m,1n+S.rows(t)),m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %resumed(C.after(2n,X.append(Target.code())),C.after(3n,X.main(Target.code())),t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,S.rows(t)) : {X.ending(Target.code(),_,m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %Equal.sym(W.Code,W.Block{W.Loop{X.scanning(C.after(2n,X.append(Target.code()))),W.End{}},C.after(3n,X.main(Target.code()))},C.after(2n,X.main(Target.code())),last_loop()) :
    {X.ending(Target.code(),X.all(_,W.restore(W.EmptyStack{},W.leave(X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{},W.Unknown{}},r,old))),m,1n+S.rows(t)),m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  appends(t,a,b,n,W.Unknown{},W.Unknown{},r,d0,h0,d1,h1,d2,h2,old,m)

def either(ok: Bool, +f: W.Flow, +g: W.Flow, +m: Nat, +limit: Nat) ->
  {X.appending(Target.code(),X.checked(10n,W.Fork{ok,f,g}),m,limit) == Bool.pick(S.Value,ok,X.appending(Target.code(),f,m,limit),X.appending(Target.code(),g,m,limit)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def whole_ends(ok: Bool, +f: W.Flow, +g: W.Flow, +m: Nat, +limit: Nat) ->
  {X.ending(Target.code(),X.checked(8n,W.Fork{ok,f,g}),m,limit) == Bool.pick(S.Value,ok,X.ending(Target.code(),f,m,limit),X.ending(Target.code(),g,m,limit)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

# Bring the two branches of the source into the order of the body.
def whole_nested(v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value) ->
  {S.bind(v,+x => S.chain(f(x),g)) == S.chain(S.bind(v,f),g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def branched(c: Cmp, +grow: S.Value, +stay: S.Value, +v: S.Value, +w: S.Value, -g: @+v:S.Value -> S.Value,
             first: {grow == S.chain(v,g) : S.Value}, second: {stay == S.chain(w,g) : S.Value}) ->
  {Bool.pick(S.Value,Bool.not(Cmp.is_lt(c)),stay,grow) == S.chain(S.choose(S.bit(Cmp.is_lt(c)),v,w),g) : S.Value}:
  match c:
    case LT{}: first
    case EQ{}: second
    case GT{}: second

def whole_equal(c: Bool, +go: S.Value, +stay: S.Value, +v: S.Value, +w: S.Value, first: {go == v : S.Value}, second: {stay == w : S.Value}) ->
  {Bool.pick(S.Value,Bool.not(c),go,stay) == S.choose(S.bit(c),w,v) : S.Value}:
  match c:
    case True{}: second
    case False{}: first

def synced(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.ending(Target.code(),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)) == S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  %rebuild_code() : {X.ending(Target.code(),X.all(W.Block{_,C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)) == S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %short(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))) : {X.appending(Target.code(),_,m,1n+S.rows(t)) == S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,X.appending(Target.code(),X.checked(10n,W.Fork{Bool.not(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))}),m,1n+S.rows(t)),Bool.pick(S.Value,Bool.not(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),X.appending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),X.appending(Target.code(),X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t))),either(Bool.not(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t))) : {_ == S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  branched(Z.compare(S.rows(a),S.rows(t)),X.appending(Target.code(),X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)),X.appending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b}),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r),
    Equal.trans(S.Value,X.appending(Target.code(),X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),S.chain(S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),grows(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,1024n),whole_nested(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),
    stays(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m))

def same(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) -> {X.ending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)) == K.full(t,n,S.Table{a},S.Table{b}) : S.Value}:
  {==}

def runs(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_observe(X.all(Target.code(),W.Run{W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}},W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))) == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}:
  %whole_code() : {W.index_observe(X.all(_,W.Run{W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}},W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))) == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %prologue(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),X.main(Target.code())) : {_ == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %main_code() : {X.ending(Target.code(),X.all(_,W.Run{W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)) == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %test(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))) : {X.ending(Target.code(),_,m,1n+S.rows(t)) == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %Equal.sym(S.Value,X.ending(Target.code(),X.checked(8n,W.Fork{Bool.not(Nat.is_eq(n,S.rows(t))),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})}}),m,1n+S.rows(t)),Bool.pick(S.Value,Bool.not(Nat.is_eq(n,S.rows(t))),X.ending(Target.code(),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)),X.ending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))),whole_ends(Bool.not(Nat.is_eq(n,S.rows(t))),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))) : {_ == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  whole_equal(Nat.is_eq(n,S.rows(t)),X.ending(Target.code(),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)),X.ending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),K.full(t,n,S.Table{a},S.Table{b}),synced(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m),same(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m))

def sourced(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) -> {S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) == I.whole(False{},S.Modulo{m},I.input(t,a,b,n)) : S.Value}:
  {==}

def execution(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.run_index(Target.code(),W.SetAt{0n,W.Mutable{r,0n,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2)},W.BaseLocals{}},m,t) == I.whole(False{},S.Modulo{m},I.input(t,a,b,n)) : S.Value}:
  Equal.trans(S.Value,W.run_index(Target.code(),W.SetAt{0n,W.Mutable{r,0n,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2)},W.BaseLocals{}},m,t),S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),I.whole(False{},S.Modulo{m},I.input(t,a,b,n)),runs(t,a,b,n,r,d0,h0,d1,h1,d2,h2,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),m),sourced(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m))

def Target.execution(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m):
  +t = p0
  +a = p1
  +b = p2
  +n = p3
  +r = record
  +m = m
  %Equal.sym(S.Value,G.eval(Capture.tree(),Capture.inputs(t,a,b,n),S.Modulo{m}),I.whole(False{},S.Modulo{m},I.input(t,a,b,n)),
      Source.sourced(False{},Capture.tree(),{==},t,a,b,n,S.Modulo{m})) :
    {W.run_index(Target.code(),Target.inputs(t,a,b,n,r,data0,header0,data1,header1,data2,header2),m,t) == _ : S.Value}
  execution(t,a,b,n,r,data0,header0,data1,header1,data2,header2,W.Unknown{},m)
