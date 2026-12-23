import Base
import ./Bits.bend as B
import ./Capture.bend as Capture
import ./CodeSplit.bend as C
import ./Goose.bend as G
import ./PROOF.bend as Source
import ./Semantics.bend as S
import ./Target.bend as Target
import ./TypeFind.bend as F
import ./TypeHash.bend as T
import ./TypeIndex.bend as I
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeSyncCode.bend as Code
import ./TypeSyncMachine.bend as Y
import ./TypeSyncShape.bend as H
import ./Wasm.bend as W

def all(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  W.dispatch(~W.rebuilt_advance,~W.nested,~W.rebuilt_call,code,f,m,limit,limit,48n)

def ending(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  W.rebuilt_answer(all(code,f,m,limit))

# The five numbers behind the record.
def numbers(k: Nat, e: Nat, c: Nat, f: Nat, d: Nat, tail: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{d},W.SetAt{4n,W.Long{f},W.SetAt{3n,W.Long{c},W.SetAt{2n,W.Long{e},W.SetAt{1n,W.Long{k},tail}}}}}

# What the caller does with the result v of the update.
def resumed(+rest: W.Code, +next: W.Code, v: S.Value, ls: W.Locals, +fields: W.Slot, +m: Nat, +limit: Nat) -> S.Value:
  ending(next,W.restore(W.EmptyStack{},W.leave(all(rest,W.rebuilt_done(v,ls,fields),m,limit))),m,limit)

def rest() -> W.Code:
  C.after(2n,C.body(Target.code()))

def next() -> W.Code:
  C.after(1n,Target.code())

def scope(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +r: Nat, +old: W.Slot) -> W.Locals:
  numbers(k,e,c,f,d,W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}})

def called(+rest: W.Code, +callee: W.Code, +next: W.Code, +r: Nat, +fields: W.Slot, +m: Nat, +limit: Nat, +i: W.Immediate,
           +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) ->
  {resumed(rest,next,W.run_index(callee,W.SetAt{0n,W.Mutable{r,0n,fields},W.BaseLocals{}},m,W.rebuilt_extent(fields)),scope(k,e,c,f,d,r,fields),fields,m,limit) ==
   ending(W.Block{W.Step{W.Get{0n},W.Call{i,1n,callee,rest}},next},W.Run{scope(k,e,c,f,d,r,fields),W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},fields,W.Unknown{})},m,limit) : S.Value}:
  {==}

def head_code() -> {W.Block{W.Step{W.Get{0n},W.Call{W.Groups{53n,1n},1n,Code.code(),rest()}},next()} == Target.code() : W.Code}:
  {==}

def behind() -> W.Code:
  C.after(23n,rest())

def ready(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +old: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) -> W.Locals:
  W.SetAt{7n,W.Rows{d1,16n,W.Growable{68n,X.pair()},a},W.SetAt{9n,X.grown(68n,d1,h1,a),scope(k,e,c,f,d,r,old)}}

def bounded(o: Cmp, +cell: Nat, +ls: W.Locals, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +m: Nat, +limit: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(o)),S.Fault{},S.choose(S.bit(Cmp.is_lt(o)),
     ending(W.Step{W.Get{6n},W.End{}},W.leave(all(W.Step{W.Set{6n},W.Step{W.Br{0n},W.End{}}},
       W.push(Bool.pick(W.Slot,Cmp.is_lt(o),W.Long{cell},W.Unknown{}),ls,W.EmptyStack{},
         W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})),m,limit)),m,limit),S.Fault{})) ==
   S.apply(~S.pair,S.within(Cmp.is_lt(o),S.word(cell)),H.full(t,n,a,b)) : S.Value}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def looked(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +old: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +h: Nat, +m: Nat, +limit: Nat) ->
  {ending(next(),W.restore(W.EmptyStack{},W.leave(all(behind(),W.Run{ready(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d),W.Push{W.Long{h},W.EmptyStack{}},
     W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})},m,limit))),m,limit) ==
   F.answer(S.Modulo{m},S.word(h),H.full(t,n,a,b)) : S.Value}:
  +i = B.masked(64n,h,S.difference(64n,S.rows(a),1n))
  bounded(Nat.cmp(i,S.rows(a)),S.cell(S.row_at(a,i),0n),W.SetAt{8n,W.Long{i},W.SetAt{9n,X.grown(68n,d1,h1,a),ready(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d)}},
    t,a,b,n,d0,h0,d1,h1,d2,h2,m,limit)

def finished(+rest: W.Code, +next: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  ending(next,W.restore(W.EmptyStack{},W.leave(all(rest,f,m,limit))),m,limit)

# The code up to the hash call, followed by any code.
def asking(+tail: W.Code) -> W.Code:
  C.take(22n,rest(),W.Call{W.Groups{50n,1n},5n,Target.callee178(),tail})

# The hash of a type that is not an array, and of an array.
def plain(+m: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) -> S.Value:
  T.final(S.Modulo{m},T.prefix(k,e,c,f),d)

def array(+m: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat) -> S.Value:
  T.finish(S.Modulo{m},T.prefix(k,e,c,f),S.boundary(True{},0n))

def hashes(+i: W.Instr, +rest: W.Code, +j: W.Instr, +next: W.Code, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +old: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat, +limit: Nat) ->
  {S.choose(S.bit(Bool.not(Nat.is_eq(k,5n))),
     finished(W.Step{i,rest},W.Step{j,next},W.Run{ready(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d),W.Push{W.Long{W.rebuilt_word(plain(m,k,e,c,f,d))},W.EmptyStack{}},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})},m,limit),
     finished(W.Step{i,rest},W.Step{j,next},W.Run{ready(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d),W.Push{W.Long{W.rebuilt_word(array(m,k,e,c,f))},W.EmptyStack{}},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})},m,limit)) ==
   finished(asking(W.Step{i,rest}),W.Step{j,next},W.Run{scope(k,e,c,f,d,r,old),W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})},m,limit) : S.Value}:
  {==}

def key(+m: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) -> S.Value:
  Source.key(S.Modulo{m},S.Word{k},S.Word{e},S.Word{c},S.Word{f},S.Word{d})

def same_code() -> {asking(behind()) == rest() : W.Code}:
  {==}

def keyed(+m: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) ->
  {S.choose(S.bit(Bool.not(Nat.is_eq(k,5n))),S.word(W.rebuilt_word(plain(m,k,e,c,f,d))),S.word(W.rebuilt_word(array(m,k,e,c,f)))) == key(m,k,e,c,f,d) : S.Value}:
  T.select(S.Modulo{m},T.prefix(k,e,c,f),Nat.is_eq(k,5n),d,0n)

def joined(array: Bool, +x: Nat, +y: Nat, +l: S.Value, +r: S.Value, +h: S.Value, +s: S.Value, +m: Nat,
    same: {S.choose(S.bit(Bool.not(array)),S.word(x),S.word(y)) == h : S.Value},
    left: {l == F.answer(S.Modulo{m},S.word(x),s) : S.Value}, right: {r == F.answer(S.Modulo{m},S.word(y),s) : S.Value}) ->
  {S.choose(S.bit(Bool.not(array)),l,r) == F.answer(S.Modulo{m},h,s) : S.Value}:
  match array:
    case True{}: %same : {r == F.answer(S.Modulo{m},_,s) : S.Value} right
    case False{}: %same : {l == F.answer(S.Modulo{m},_,s) : S.Value} left

# The code behind the update, for the record that it left.
def tail(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +old: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat, +limit: Nat) ->
  {finished(asking(behind()),next(),W.Run{scope(k,e,c,f,d,r,old),W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})},m,limit) ==
   F.answer(S.Modulo{m},key(m,k,e,c,f,d),H.full(t,n,a,b)) : S.Value}:
  +x = W.rebuilt_word(plain(m,k,e,c,f,d))
  +y = W.rebuilt_word(array(m,k,e,c,f))
  %hashes(W.Get{0n},C.after(24n,rest()),W.Get{6n},W.End{},t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d,m,limit) :
    {_ == F.answer(S.Modulo{m},key(m,k,e,c,f,d),H.full(t,n,a,b)) : S.Value}
  joined(Nat.is_eq(k,5n),x,y,
    ending(next(),W.restore(W.EmptyStack{},W.leave(all(behind(),W.Run{ready(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d),W.Push{W.Long{x},W.EmptyStack{}},
      W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})},m,limit))),m,limit),
    ending(next(),W.restore(W.EmptyStack{},W.leave(all(behind(),W.Run{ready(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d),W.Push{W.Long{y},W.EmptyStack{}},
      W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})},m,limit))),m,limit),
    key(m,k,e,c,f,d),H.full(t,n,a,b),m,keyed(m,k,e,c,f,d),
    looked(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d,x,m,limit),looked(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d,y,m,limit))

def after(ok: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +old: W.Slot, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat, +limit: Nat,
    +a0: List<&2,List<&2,Nat>>, +b0: List<&2,List<&2,Nat>>, +n0: Nat) ->
  {resumed(rest(),next(),H.ends(ok,H.full(t,n,a,b)),scope(k,e,c,f,d,r,old),X.fields(t,a0,b0,n0,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),m,limit) ==
   S.chain(H.ends(ok,H.full(t,n,a,b)), +s => F.answer(S.Modulo{m},key(m,k,e,c,f,d),s)) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}: tail(t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d,m,limit)

def continued(+ok: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +old: W.Slot, +r: Nat, +v: S.Value,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat, +limit: Nat,
    +a0: List<&2,List<&2,Nat>>, +b0: List<&2,List<&2,Nat>>, +n0: Nat, same: {H.ends(ok,H.full(t,n,a,b)) == v : S.Value}) ->
  {resumed(rest(),next(),v,scope(k,e,c,f,d,r,old),X.fields(t,a0,b0,n0,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),m,limit) ==
   S.chain(v, +s => F.answer(S.Modulo{m},key(m,k,e,c,f,d),s)) : S.Value}:
  %same : {resumed(rest(),next(),_,scope(k,e,c,f,d,r,old),X.fields(t,a0,b0,n0,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),m,limit) ==
    S.chain(_, +s => F.answer(S.Modulo{m},key(m,k,e,c,f,d),s)) : S.Value}
  after(ok,t,a,b,n,old,r,d0,h0,d1,h1,d2,h2,k,e,c,f,d,m,limit,a0,b0,n0)

def shaped(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +old: W.Slot, +r: Nat, +v: S.Value,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat, +limit: Nat, shape: H.Shaped(t,v)) ->
  {resumed(rest(),next(),v,scope(k,e,c,f,d,r,old),X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),m,limit) ==
   S.chain(v, +s => F.answer(S.Modulo{m},key(m,k,e,c,f,d),s)) : S.Value}:
  (ok,(n1,(a1,(b1,same)))) = shape
  continued(ok,t,a1,b1,n1,old,r,v,d0,h0,d1,h1,d2,h2,k,e,c,f,d,m,limit,a,b,n,same)

# Join the update and the code behind it. No code is known here, so nothing runs.
def composed(+code: W.Code, +callee: W.Code, +rest: W.Code, +next: W.Code, +r: Nat, +fs: W.Slot, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat,
    +v: S.Value, +goal: S.Value, +m: Nat, +limit: Nat, +t: List<&2,List<&2,Nat>>, size: {t == W.rebuilt_extent(fs) : List<&2,List<&2,Nat>>},
    head: {W.Block{W.Step{W.Get{0n},W.Call{W.Groups{53n,1n},1n,callee,rest}},next} == code : W.Code},
    ran: {W.run_index(callee,W.SetAt{0n,W.Mutable{r,0n,fs},W.BaseLocals{}},m,t) == v : S.Value},
    left: {resumed(rest,next,v,scope(k,e,c,f,d,r,fs),fs,m,limit) == goal : S.Value}) ->
  {ending(code,W.Run{scope(k,e,c,f,d,r,fs),W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},fs,W.Unknown{})},m,limit) == goal : S.Value}:
  %head : {ending(_,W.Run{scope(k,e,c,f,d,r,fs),W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},fs,W.Unknown{})},m,limit) == goal : S.Value}
  %called(rest,callee,next,r,fs,m,limit,W.Groups{53n,1n},k,e,c,f,d) : {_ == goal : S.Value}
  %size : {resumed(rest,next,W.run_index(callee,W.SetAt{0n,W.Mutable{r,0n,fs},W.BaseLocals{}},m,_),scope(k,e,c,f,d,r,fs),fs,m,limit) == goal : S.Value}
  %Equal.sym(S.Value,W.run_index(callee,W.SetAt{0n,W.Mutable{r,0n,fs},W.BaseLocals{}},m,t),v,ran) :
    {resumed(rest,next,_,scope(k,e,c,f,d,r,fs),fs,m,limit) == goal : S.Value}
  left

def runs(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat, +limit: Nat) ->
  {ending(Target.code(),W.Run{scope(k,e,c,f,d,r,X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2)),W.EmptyStack{},
     W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2),W.Unknown{})},m,limit) ==
   S.chain(I.whole(False{},S.Modulo{m},I.input(t,a,b,n)), +s => F.answer(S.Modulo{m},key(m,k,e,c,f,d),s)) : S.Value}:
  +fs = X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2)
  +v = I.whole(False{},S.Modulo{m},I.input(t,a,b,n))
  composed(Target.code(),Code.code(),rest(),next(),r,fs,k,e,c,f,d,v,S.chain(v, +s => F.answer(S.Modulo{m},key(m,k,e,c,f,d),s)),m,limit,t,{==},head_code(),
    Y.execution(t,a,b,n,r,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2,W.Unknown{},m),
    shaped(t,a,b,n,fs,r,v,d0,h0,d1,h1,d2,h2,k,e,c,f,d,m,limit,H.whole(t,a,b,n,m)))

# The hash is not computed when both sides are joined.
def closing(+run: S.Value, +h: S.Value, +goal: S.Value, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +m: Nat,
    left: {run == S.chain(I.whole(False{},S.Modulo{m},I.input(t,a,b,n)), +s => F.answer(S.Modulo{m},h,s)) : S.Value}, right: {F.finding(False{},S.Modulo{m},h,I.input(t,a,b,n)) == goal : S.Value}) ->
  {run == goal : S.Value}:
  %right : {run == _ : S.Value}
  left

def ending_by(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat, +budget: Nat) -> S.Value:
  W.rebuilt_answer(W.dispatch(~W.rebuilt_advance,~W.nested,~W.rebuilt_call,code,f,m,limit,limit,budget))

def started(+code: W.Code, +ls: W.Locals, +t: List<&2,List<&2,Nat>>, +r: Nat, +fs: W.Slot, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat,
    +goal: S.Value, +m: Nat, budget: {48n == W.allowance(code) : Nat}, args: {scope(k,e,c,f,d,r,fs) == ls : W.Locals},
    ran: {ending(code,W.Run{scope(k,e,c,f,d,r,fs),W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},fs,W.Unknown{})},m,1n+S.rows(t)) == goal : S.Value}) ->
  {W.run_rebuilt(code,ls,m,t) == goal : S.Value}:
  %args : {W.run_rebuilt(code,_,m,t) == goal : S.Value}
  %budget : {ending_by(code,
    W.Run{scope(k,e,c,f,d,r,fs),W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},fs,W.Unknown{})},m,1n+S.rows(t),_) == goal : S.Value}
  ran

def source(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat) ->
  {F.finding(False{},S.Modulo{m},Source.key(S.Modulo{m},S.Word{S.bits64(k)},S.Word{S.bits64(e)},S.Word{S.bits64(c)},S.Word{S.bits64(f)},S.Word{S.bits64(d)}),I.input(t,a,b,n)) ==
   G.eval(Capture.tree(),Capture.inputs(t,a,b,n,k,e,c,f,d),S.Modulo{m}) : S.Value}:
  Source.sourced(False{},Capture.tree(),{==},t,a,b,n,k,e,c,f,d,S.Modulo{m})

def arguments(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat) ->
  {scope(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d),r,X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2)) == Target.inputs(t,a,b,n,k,e,c,f,d,r,d0,h0,d1,h1,d2,h2) : W.Locals}:
  {==}

def budget() -> {48n == W.allowance(Target.code()) : Nat}:
  {==}

def Target.execution(p0,p1,p2,p3,p4,p5,p6,p7,p8,record,data0,header0,data1,header1,data2,header2,m):
  +t = p0
  +a = p1
  +b = p2
  +n = p3
  +k = p4
  +e = p5
  +c = p6
  +f = p7
  +d = p8
  +r = record
  +m = m
  +d0 = data0
  +h0 = header0
  +d1 = data1
  +h1 = header1
  +d2 = data2
  +h2 = header2
  +fs = X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2)
  +k1 = S.bits64(k)
  +e1 = S.bits64(e)
  +c1 = S.bits64(c)
  +f1 = S.bits64(f)
  +d3 = S.bits64(d)
  +goal = G.eval(Capture.tree(),Capture.inputs(t,a,b,n,k,e,c,f,d),S.Modulo{m})
  started(Target.code(),Target.inputs(t,a,b,n,k,e,c,f,d,r,d0,h0,d1,h1,d2,h2),t,r,fs,k1,e1,c1,f1,d3,goal,m,budget(),
    arguments(t,a,b,n,k,e,c,f,d,r,d0,h0,d1,h1,d2,h2),
    closing(ending(Target.code(),W.Run{scope(k1,e1,c1,f1,d3,r,fs),W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},fs,W.Unknown{})},m,1n+S.rows(t)),
      Source.key(S.Modulo{m},S.Word{k1},S.Word{e1},S.Word{c1},S.Word{f1},S.Word{d3}),goal,t,a,b,n,m,
      runs(t,a,b,n,r,d0,h0,d1,h1,d2,h2,k1,e1,c1,f1,d3,m,1n+S.rows(t)),source(t,a,b,n,k,e,c,f,d,m)))
