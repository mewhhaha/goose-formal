import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./CodeSplit.bend as C
import ./Hash.bend as H
import ./Mix.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeHash.bend as T
import ./TypeIndexMachine.bend as X
import ./Wasm.bend as W

def load(+t: List<&2,List<&2,Nat>>, +u: W.Slot, +i: Nat, +r: Nat, +old: W.Slot, +tail: W.Locals, +st: W.State, +g: W.Slot, +d0: Nat, +h0: Nat, +m: Nat, +rest: W.Code) ->
  {X.checked(5n,W.Fork{Cmp.is_ge(Nat.cmp(i,S.rows(t))),W.Trap{},X.checked(1n,W.Fork{Cmp.is_lt(Nat.cmp(i,S.rows(t))),X.checked(15n,
     X.go(rest,W.Run{X.row(t,i,d0,h0,X.called(i,r,old,tail)),W.EmptyStack{},W.index_state(st,W.Entry{20n,5n,X.types(d0,h0,t),u},g)},m)),W.Trap{}})}) ==
   X.go(X.stage(0n,83n,X.hashing(Target.code()),rest),W.Run{X.called(i,r,old,tail),W.EmptyStack{},W.index_state(st,W.Entry{20n,5n,X.types(d0,h0,t),u},g)},m) : W.Flow}:
  {==}

def seeded(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +tail: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, +i: W.Instr, +rest: W.Code) ->
  {W.Fork{Bool.not(Nat.is_eq(k,5n)),
     X.go(W.Step{i,rest},W.Run{W.SetAt{9n,W.Pattern{K.seed()},X.keys(k,e,c,f,d,tail)},W.EmptyStack{},W.index_state(st,fs,g)},m),
     X.go(W.Step{i,rest},W.Run{W.SetAt{8n,W.Limit{True{},0n},W.SetAt{9n,W.Pattern{K.seed()},X.keys(k,e,c,f,d,tail)}},W.EmptyStack{},W.index_state(st,fs,g)},m)} ==
   X.go(X.stage(0n,3n,X.mixing(Target.code()),W.Step{i,rest}),W.Run{X.keys(k,e,c,f,d,tail),W.EmptyStack{},W.index_state(st,fs,g)},m) : W.Flow}:
  {==}

def round_kind(+k: Nat, +ls: W.Locals, +st: W.State, +fs: W.Slot, +g: W.Slot, +m: Nat, +rest: W.Code, seed: {W.Pattern{K.seed()} == W.get(ls,9n) : W.Slot}, same: {W.Long{k} == W.get(ls,4n) : W.Slot}) ->
  {X.go(rest,X.ready(st,fs,g,W.Long{M.start(64n,K.prime(),29n,K.seed(),k)},X.shifted(X.times(S.seeded(64n,K.seed(),k)),ls)),m) ==
   X.go(X.stage(3n,11n,X.mixing(Target.code()),rest),W.Run{ls,W.EmptyStack{},W.index_state(st,fs,g)},m) : W.Flow}:
  %seed : {X.go(rest,X.ready(st,fs,g,W.Long{M.start(64n,K.prime(),29n,K.seed(),k)},X.shifted(X.times(S.seeded(64n,K.seed(),k)),ls)),m) ==
    X.go(X.stage(4n,10n,X.mixing(Target.code()),rest),W.index_flow(W.push(_,ls,W.EmptyStack{},W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
  %same : {X.go(rest,X.ready(st,fs,g,W.Long{M.start(64n,K.prime(),29n,K.seed(),k)},X.shifted(X.times(S.seeded(64n,K.seed(),k)),ls)),m) ==
    X.go(X.stage(5n,9n,X.mixing(Target.code()),rest),W.index_flow(W.push(_,ls,X.top(W.Pattern{K.seed()}),W.Editing{W.Saved{},fs}),st,g),m) : W.Flow}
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
    seed: {W.Pattern{K.seed()} == W.get(ls,9n) : W.Slot}, kind: {W.Long{k} == W.get(ls,4n) : W.Slot}, edge: {W.Long{e} == W.get(ls,5n) : W.Slot},
    count: {W.Long{c} == W.get(ls,6n) : W.Slot}, flags: {W.Long{f} == W.get(ls,7n) : W.Slot}) ->
  {X.go(rest,X.ready(st,fs,g,W.Long{T.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) ==
   X.go(X.stage(3n,41n,X.mixing(Target.code()),rest),W.Run{ls,W.EmptyStack{},W.index_state(st,fs,g)},m) : W.Flow}:
  +h1 = M.start(64n,K.prime(),29n,K.seed(),k)
  +l1 = X.shifted(X.times(S.seeded(64n,K.seed(),k)),ls)
  +h2 = X.mix(h1,e)
  +l2 = X.shifted(X.times(B.exclusive(64n,h1,e)),l1)
  +h3 = X.mix(h2,c)
  +l3 = X.shifted(X.times(B.exclusive(64n,h2,c)),l2)
  %round_kind(k,ls,st,fs,g,m,X.stage(14n,30n,X.mixing(Target.code()),rest),seed,kind) : {X.go(rest,X.ready(st,fs,g,W.Long{T.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) == _ : W.Flow}
  %round_edge(h1,e,l1,st,fs,g,m,X.stage(24n,20n,X.mixing(Target.code()),rest),edge) : {X.go(rest,X.ready(st,fs,g,W.Long{T.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) == _ : W.Flow}
  %round_count(h2,c,l2,st,fs,g,m,X.stage(34n,10n,X.mixing(Target.code()),rest),count) : {X.go(rest,X.ready(st,fs,g,W.Long{T.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) == _ : W.Flow}
  %round_flags(h3,f,l3,st,fs,g,m,rest,flags) : {X.go(rest,X.ready(st,fs,g,W.Long{T.prefix(k,e,c,f)},X.trail(k,e,c,f,ls)),m) == _ : W.Flow}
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

def equal(n: Nat) -> {True{} == Nat.is_eq(n,n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+n: equal(n)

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
  %equal(S.rows(b)) : {True{} == Bool.and(Bool.and(_,_),Bool.and(_,True{})) : Bool}
  {==}

def fits_next(+b: List<&2,List<&2,Nat>>, +h: Nat) -> {True{} == X.longer(b,h) : Bool}:
  %single(b,X.cells(h)) : {True{} == Nat.is_eq(1n+S.rows(b),Nat.add(S.rows(b),_)) : Bool}
  %one_more(S.rows(b)) : {True{} == Nat.is_eq(1n+S.rows(b),_) : Bool}
  equal(S.rows(b))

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
   W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},x,y,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),48n,m) : W.IndexTurn}:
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
