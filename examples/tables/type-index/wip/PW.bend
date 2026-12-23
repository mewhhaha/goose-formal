import Base
import ./CodeSplit.bend as C
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeIndex.bend as I
import ./TypeIndexAfter.bend as F
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeIndexStep.bend as E
import ./TypeLink.bend as T
import ./Wasm.bend as W
import ./PA.bend as A
import ./PB.bend as D
import ./PN.bend as N
import ./PL.bend as L
import ./PK.bend as J
import ./PD.bend as Y
import ./PE.bend as U
import ./PT.bend as H
import ./PZ.bend as Q
import ./PF.bend as V
import ./TypeIndexResize.bend as R
import ./Bits.bend as B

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
def entered(+rest: W.Code, +next: W.Code, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +x: Nat, +k: Nat) ->
  {X.all(next,X.left(L.turns(k,doubling(rest),r,old,m,W.index_visit(doubling(rest),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old),m,1n+k) == X.all(W.Block{W.Loop{doubling(rest),W.End{}},next},W.Run{W.SetAt{3n,W.Long{x},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+k) : W.Flow}:
  +turn = L.turns(k,doubling(rest),r,old,m,W.index_visit(doubling(rest),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m))
  %J.idle(W.index_left(turn,W.Mutable{r,0n,old},32n),m,1n+k) : {X.all(next,X.left(turn,r,old),m,1n+k) == X.all(next,W.restore(W.EmptyStack{},W.leave(_)),m,1n+k) : W.Flow}
  {==}

def grows(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +x: Nat) ->
  {X.appending(Target.code(),X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{x},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)) == S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}:
  %entered(C.after(3n,X.double(Target.code())),C.after(42n,X.rebuild(Target.code())),t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,x,S.rows(t)) : {X.appending(Target.code(),_,m,1n+S.rows(t)) == S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %Equal.sym(W.Code,doubling(C.after(3n,X.double(Target.code()))),X.double(Target.code()),double_code()) : {X.sizing(Target.code(),L.turns(S.rows(t),_,r,old,m,W.index_visit(_,W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,1n+S.rows(t)) == S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  U.sizes(S.rows(t),t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m)

# Enter the append loop past the rebuild.
def resumed(+rest: W.Code, +next: W.Code, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +k: Nat) ->
  {X.all(W.Block{W.Loop{X.scanning(rest),W.End{}},next},W.restore(W.EmptyStack{},W.leave(X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{},W.Unknown{}},r,old))),m,1n+k) == X.all(W.Block{W.Loop{X.scanning(rest),W.End{}},next},W.restore(W.EmptyStack{},W.leave(W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})})),m,1n+k) : W.Flow}:
  {==}

def stays(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) -> {X.appending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  %J.last_loop() : {X.ending(Target.code(),X.all(_,W.restore(W.EmptyStack{},W.leave(W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})})),m,1n+S.rows(t)),m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %resumed(C.after(2n,X.append(Target.code())),C.after(3n,X.main(Target.code())),t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,S.rows(t)) : {X.ending(Target.code(),_,m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %Equal.sym(W.Code,W.Block{W.Loop{X.scanning(C.after(2n,X.append(Target.code()))),W.End{}},C.after(3n,X.main(Target.code()))},C.after(2n,X.main(Target.code())),J.last_loop()) :
    {X.ending(Target.code(),X.all(_,W.restore(W.EmptyStack{},W.leave(X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{},W.Unknown{}},r,old))),m,1n+S.rows(t)),m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  J.appends(t,a,b,n,W.Unknown{},W.Unknown{},r,d0,h0,d1,h1,d2,h2,old,m)

def either(ok: Bool, +f: W.Flow, +g: W.Flow, +m: Nat, +limit: Nat) ->
  {X.appending(Target.code(),X.checked(10n,W.Fork{ok,f,g}),m,limit) == Bool.pick(S.Value,ok,X.appending(Target.code(),f,m,limit),X.appending(Target.code(),g,m,limit)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def ends(ok: Bool, +f: W.Flow, +g: W.Flow, +m: Nat, +limit: Nat) ->
  {X.ending(Target.code(),X.checked(8n,W.Fork{ok,f,g}),m,limit) == Bool.pick(S.Value,ok,X.ending(Target.code(),f,m,limit),X.ending(Target.code(),g,m,limit)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

# Bring the two branches of the source into the order of the body.
def nested(v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value) ->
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

def equal(c: Bool, +go: S.Value, +stay: S.Value, +v: S.Value, +w: S.Value, first: {go == v : S.Value}, second: {stay == w : S.Value}) ->
  {Bool.pick(S.Value,Bool.not(c),go,stay) == S.choose(S.bit(c),w,v) : S.Value}:
  match c:
    case True{}: second
    case False{}: first

def synced(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.ending(Target.code(),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)) == S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  %rebuild_code() : {X.ending(Target.code(),X.all(W.Block{_,C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)) == S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %H.short(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))) : {X.appending(Target.code(),_,m,1n+S.rows(t)) == S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,X.appending(Target.code(),X.checked(10n,W.Fork{Bool.not(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))}),m,1n+S.rows(t)),Bool.pick(S.Value,Bool.not(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),X.appending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),X.appending(Target.code(),X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t))),either(Bool.not(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t))) : {_ == S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  branched(Z.compare(S.rows(a),S.rows(t)),X.appending(Target.code(),X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)),X.appending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b}),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r),
    Equal.trans(S.Value,X.appending(Target.code(),X.all(W.Block{W.Loop{doubling(C.after(3n,X.double(Target.code()))),W.End{}},C.after(42n,X.rebuild(Target.code()))},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),S.chain(S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),grows(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,1024n),nested(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),
    stays(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m))

def same(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) -> {X.ending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)) == K.full(t,n,S.Table{a},S.Table{b}) : S.Value}:
  {==}

def runs(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_observe(X.all(Target.code(),W.Run{W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}},W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))) == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}:
  %whole_code() : {W.index_observe(X.all(_,W.Run{W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}},W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))) == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %H.prologue(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),X.main(Target.code())) : {_ == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %main_code() : {X.ending(Target.code(),X.all(_,W.Run{W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)) == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %H.test(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))) : {X.ending(Target.code(),_,m,1n+S.rows(t)) == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  %Equal.sym(S.Value,X.ending(Target.code(),X.checked(8n,W.Fork{Bool.not(Nat.is_eq(n,S.rows(t))),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})}}),m,1n+S.rows(t)),Bool.pick(S.Value,Bool.not(Nat.is_eq(n,S.rows(t))),X.ending(Target.code(),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)),X.ending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))),ends(Bool.not(Nat.is_eq(n,S.rows(t))),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t))) : {_ == S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
  equal(Nat.is_eq(n,S.rows(t)),X.ending(Target.code(),X.all(W.Block{X.rebuild(Target.code()),C.after(2n,X.main(Target.code()))},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),m,1n+S.rows(t)),X.ending(Target.code(),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,1n+S.rows(t)),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),K.full(t,n,S.Table{a},S.Table{b}),synced(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m),same(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m))

def sourced(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) -> {S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) == I.whole(False{},S.Modulo{m},I.input(t,a,b,n)) : S.Value}:
  {==}

def execution(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.run_index(Target.code(),W.SetAt{0n,W.Mutable{r,0n,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2)},W.BaseLocals{}},m,t) == I.whole(False{},S.Modulo{m},I.input(t,a,b,n)) : S.Value}:
  Equal.trans(S.Value,W.run_index(Target.code(),W.SetAt{0n,W.Mutable{r,0n,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2)},W.BaseLocals{}},m,t),S.choose(S.bit(Nat.is_eq(n,S.rows(t))),K.full(t,n,S.Table{a},S.Table{b}),S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bind(I.sizes(1n+S.rows(t),S.Modulo{m},S.table(t),S.word(1024n)),+size => I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size)),K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),I.whole(False{},S.Modulo{m},I.input(t,a,b,n)),runs(t,a,b,n,r,d0,h0,d1,h1,d2,h2,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),m),sourced(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m))
