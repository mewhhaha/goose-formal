import Base
import ./Target.bend as T
import ./Wasm.bend as W
import ./Goose.bend as G
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./Store.bend as D
import ./Memory.bend as M

# One inline key row and one existing live_holder_words slot. Only
# column 5 is read. The source Boolean is represented by byte 0 or 1.
def keys(v: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,0n,0n,0n,v]]

def receiver(v: Nat,w: Nat) -> W.Slot:
  k : W.Slot = W.Rows{64n,21n,W.ReadOnly{W.Column{20n,5n,W.Boolean{},W.Unknown{}}},keys(v)}
  ys : W.Slot = W.Rows{88n,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},[[w]]}
  W.Record{128n,0n,W.Cell{1320n,W.Inline{k},W.Cell{1856n,W.Inline{ys},W.Unknown{}}}}

def borrow(r: W.Slot,w: Nat,i: Nat) -> W.Flow:
  ls : W.Locals = W.SetAt{1n,W.Long{i},W.SetAt{0n,r,W.BaseLocals{}}}
  F.path(W.exec(T.borrow(),W.Run{ls,W.EmptyStack{},W.Revising{W.Saved{},[[w]],0n,W.Unknown{}}},0n))

def bound(v: Nat,+w: Nat,i: Nat) -> W.Flow:
  borrow(receiver(v,w),w,i)

def locals(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,_,_}: ls
    case _: W.BaseLocals{}

def address(+v: Nat,+w: Nat) ->
  {W.get(locals(bound(v,w,0n)),4n) ==
    W.row_pointer(64n,21n,W.Column{20n,5n,W.Boolean{},W.Unknown{}},keys(v),0n) : W.Slot}:
  {==}

def past() -> {bound(0n,0n,1n) == W.Trap{} : W.Flow}:
  {==}

# Separate windows. Supply word = 0 and group_bit = 1 at the summary
# assignment, keeping the actual receiver and address from bound.
def supplied(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}:
      W.Run{W.SetAt{14n,W.Long{1n},W.SetAt{12n,W.Long{0n},ls}},W.EmptyStack{},st}
    case _: W.Trap{}

def reload(f: W.Flow) -> W.Flow:
  F.path(W.exec(T.flag(),f,0n))

def changed(op: W.Code,v: Nat,w: Nat) -> W.Flow:
  F.path(W.exec(op,supplied(bound(v,w,0n)),0n))

def seen(f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},W.Revising{W.Saved{},rows,0n,W.Unknown{}}}:
      S.Good{S.Pair{S.Bit{b},S.Table{rows}}}
    case _: S.Fault{}

# The address in local 4 was produced by the borrow quote. The two
# summary windows overwrite locals 3, 15 and 16, leaving local 4 alone.
def stays(+v: Nat,+op: W.Code,+w: Nat) -> Type:
  {W.get(locals(changed(op,v,w)),4n) == W.get(locals(bound(v,w,0n)),4n) : W.Slot}

def setaddress(+v: Nat) -> stays(v,T.mark(),0n): {==}
def clearaddress(+v: Nat) -> stays(v,T.clear(),1n): {==}

# Independent physical frame. A write strictly after a selected live
# byte preserves that byte, including for an arbitrary intervening gap.
def read(at: Nat,post: Maybe<&2,List<&2,Nat>>) -> S.Value:
  match post:
    case Some{mem}: S.word(W.byte(mem,at))
    case None{}: S.Fault{}

def atbyte(prefix: List<&2,Nat>,+v: Nat,rest: List<&2,Nat>) ->
  {W.byte(M.append(prefix,v <> rest),S.count(prefix)) == v : Nat}:
  match prefix:
    case Nil{}: {==}
    case x <> xs: atbyte(xs,v,rest)

def apart(+prefix: List<&2,Nat>,+v: Nat,+gap: List<&2,Nat>,+old: List<&2,Nat>,
          +data: List<&2,Nat>,+tail: List<&2,Nat>,
          width: {True{} == Nat.is_eq(S.count(data),S.count(old)) : Bool}) ->
  {read(S.count(prefix),D.put_block(Nat.add(S.count(prefix),1n+S.count(gap)),data,
     M.append(prefix,v <> M.append(gap,M.append(old,tail))))) == S.word(v) : S.Value}:
  +prior = M.append(gap,M.append(old,tail))
  +later = M.append(S.concat(gap,data),tail)
  %Equal.sym(Maybe<&2,List<&2,Nat>>,
    D.put_block(Nat.add(S.count(prefix),1n+S.count(gap)),data,M.append(prefix,v <> prior)),
    Some{M.append(prefix,v <> later)},
    D.block_offset(prefix,1n+S.count(gap),data,v <> prior,v <> later,
      %D.block_at(gap,data,old,tail,width) :
        {D.keep(v,D.put_block(S.count(gap),data,prior)) == D.keep(v,_) : Maybe<&2,List<&2,Nat>>}
      {==})) : {read(S.count(prefix),_) == S.word(v) : S.Value}
  %atbyte(prefix,v,later) : {S.word(W.byte(M.append(prefix,v <> later),S.count(prefix))) == S.word(_) : S.Value}
  {==}

# The concrete words 0 through 3 have seven high zero bytes.
def word(v: Nat) -> List<&2,Nat>:
  v <> S.zero_rows(7n)

def flat(v: Nat,w: Nat) -> List<&2,Nat>:
  M.append(S.zero_rows(84n),v <> 0n <> 0n <> 0n <> word(w))

def physical(+v: Nat,+old: Nat,+new: Nat) ->
  {read(84n,D.put_block(88n,word(new),flat(v,old))) == S.word(v) : S.Value}:
  apart(S.zero_rows(84n),v,S.zero_rows(3n),word(old),word(new),Nil{},{==})

def observed(v: Nat,old: Nat,+new: Nat) -> S.Value:
  byte = read(84n,D.put_block(88n,word(new),flat(v,old)))
  S.apply(~S.pair,S.binary(S.Ne{},S.Exact{},byte,S.word(0n)),S.table([[new]]))

def snapshot(+v: Nat,+old: Nat,+new: Nat) ->
  {S.Good{S.Pair{S.Bit{Nat.is_ne(v,0n)},S.Table{[[new]]}}} == observed(v,old,new) : S.Value}:
  %Equal.sym(S.Value,read(84n,D.put_block(88n,word(new),flat(v,old))),S.word(v),physical(v,old,new)) :
    {S.Good{S.Pair{S.Bit{Nat.is_ne(v,0n)},S.Table{[[new]]}}} ==
     S.apply(~S.pair,S.binary(S.Ne{},S.Exact{},_,S.word(0n)),S.table([[new]])) : S.Value}
  {==}

def marked(+v: Nat) ->
  {seen(reload(changed(T.mark(),v,0n))) == observed(v,0n,1n) : S.Value}:
  snapshot(v,0n,1n)

def cleared(+v: Nat) ->
  {seen(reload(changed(T.clear(),v,1n))) == observed(v,1n,0n) : S.Value}:
  snapshot(v,1n,0n)

# Overlap control in flat memory only. The old true flag would be stale.
def overlap() ->
  {read(84n,D.put_block(80n,word(0n),flat(1n,1n))) == S.word(0n) : S.Value}:
  {==}

def record(v: Nat,w: Nat) -> S.Value:
  S.Good{S.Field{60n,S.Table{keys(v)},S.Field{89n,S.Table{[[w]]},S.EmptyRecord{}}}}

def scalar(expr: G.Expr,r: S.Value) -> S.Value:
  G.execute(expr,G.Bind{1n,S.word(0n),G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{})

# Read global from the *updated* record. W.revision_result observes
# the stack and writable table here, at the end of a fragment.
def source(expr: G.Expr,+v: Nat,+old: Nat) -> S.Value:
  +initial = record(v,old)
  +post = S.update(S.set_word([[old]],0n,0n,scalar(expr,initial)),initial,89n)
  S.apply(~S.pair,scalar(T.key(),post),post)

def result(op: W.Code,+v: Nat,+old: Nat) -> S.Value:
  W.revision_result(reload(changed(op,v,old)),89n,record(v,old))

def prior(+v: Nat,+old: Nat) ->
  {W.revision_result(reload(bound(v,old,0n)),89n,record(v,old)) ==
    S.apply(~S.pair,scalar(T.key(),record(v,old)),record(v,old)) : S.Value}:
  {==}

def setmatch(+v: Nat) ->
  {result(T.mark(),v,0n) == source(T.setword(),v,0n) : S.Value}:
  {==}

def clearmatch(+v: Nat) ->
  {result(T.clear(),v,1n) == source(T.clearword(),v,1n) : S.Value}:
  {==}

# Control for a stale Boolean. The independently written flat bytes
# must disagree with keeping an old true flag on the overlapping path.
def stale() ->
  {S.binary(S.Eq{},S.Exact{},read(84n,D.put_block(80n,word(0n),flat(1n,1n))),S.word(1n))
   == S.bit(False{}) : S.Value}:
  {==}

# Independent one-word contract controls. The holder data write
# leading to this summary assignment is outside both quotes.
def staleset() ->
  {S.bitmap_valid([[1n]],[[0n]],0n) == False{} : Bool}:
  {==}

def staleclear() ->
  {S.bitmap_valid([[0n]],[[1n]],0n) == False{} : Bool}:
  {==}

# Lines 2543–2545 on the selected clear path. Use one writable inline
# table throughout. The key and summary have distinct read-only backing.
def holder(v: Nat,w: Nat,at: Nat) -> W.Slot:
  k : W.Slot = W.Rows{64n,21n,W.ReadOnly{W.Column{20n,5n,W.Boolean{},W.Unknown{}}},keys(v)}
  +cols : W.Slot = W.Column{0n,0n,W.Word{},W.Unknown{}}
  data : W.Slot = W.Rows{88n,8n,cols,[[w]]}
  summary : W.Slot = W.Rows{96n,8n,W.ReadOnly{cols},[[1n]]}
  W.Record{128n,at,W.Cell{1320n,W.Inline{k},W.Cell{1832n,W.Inline{data},W.Cell{1856n,W.Inline{summary},W.Unknown{}}}}}

# Keep local 4 and the very same Revising state from the borrow.
# Supply word = 0 and bit = 1 across the unproved intervening gap.
def erase(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{saved,W.EmptyStack{},st}:
      ready : W.Locals = W.SetAt{13n,W.Long{1n},W.SetAt{12n,W.Long{0n},saved}}
      F.path(W.exec(T.erase(),W.Run{ready,W.EmptyStack{},st},0n))
    case _: W.Trap{}

def erased(v: Nat,+w: Nat) -> W.Flow:
  erase(borrow(holder(v,w,0n),w,0n))

# Normal form after the store. Keep even the shadowed locals and old
# descriptor. Reads of the payload must use the current Revising rows.
def saved(+v: Nat,+w: Nat,+next: Nat) -> W.Flow:
  +cols : W.Slot = W.Column{0n,0n,W.Word{},W.Unknown{}}
  args : W.Locals = W.SetAt{1n,W.Long{0n},W.SetAt{0n,holder(v,w,0n),W.BaseLocals{}}}
  +flag : W.Slot = W.Column{20n,5n,W.Boolean{},W.Unknown{}}
  keyslice : W.Slot = W.Rows{64n,21n,W.ReadOnly{flag},keys(v)}
  ptr = W.row_pointer(64n,21n,flag,keys(v),0n)
  start : W.Locals = W.SetAt{4n,ptr,W.SetAt{12n,keyslice,W.SetAt{4n,holder(v,w,1320n),args}}}
  ready : W.Locals = W.SetAt{13n,W.Long{1n},W.SetAt{12n,W.Long{0n},start}}
  header : W.Locals = W.SetAt{15n,W.Rows{88n,8n,cols,[[w]]},W.SetAt{3n,holder(v,w,1832n),ready}}
  addr : W.Slot = W.Existing{0n,W.RowData{8n,cols},0n}
  ls : W.Locals = W.SetAt{15n,W.Long{next},W.SetAt{3n,addr,header}}
  W.Run{ls,W.EmptyStack{},W.Revising{W.Saved{},[[next]],0n,W.Unknown{}}}

def otherbit(+v: Nat) -> {saved(v,3n,2n) == erased(v,3n) : W.Flow}: {==}
def lastbit(+v: Nat) -> {saved(v,1n,0n) == erased(v,1n) : W.Flow}: {==}

def projected(v: Nat,w: Nat,s: Nat) -> S.Value:
  S.Good{S.Field{60n,S.Table{keys(v)},S.Field{88n,S.Table{[[w]]},S.Field{89n,S.Table{[[s]]},S.EmptyRecord{}}}}}

def holderrecord(v: Nat,w: Nat) -> S.Value:
  projected(v,w,1n)

def erasedrecord(v: Nat,+w: Nat) -> S.Value:
  +initial = holderrecord(v,w)
  S.update(S.set_word([[w]],0n,0n,scalar(T.erasebit(),initial)),initial,88n)

# Observe the br_if at 6406 before the optional second store. Jump 0
# skips the summary. Fallthrough enters the summary at byte 6408.
def decision(f: W.Flow) -> S.Value:
  match f:
    case W.Jump{0n,_,W.Revising{W.Saved{},xs,0n,W.Unknown{}}}:
      S.Good{S.Pair{S.Bit{False{}},S.Table{xs}}}
    case W.Run{_,W.EmptyStack{},W.Revising{W.Saved{},xs,0n,W.Unknown{}}}:
      S.Good{S.Pair{S.Bit{True{}},S.Table{xs}}}
    case _: S.Fault{}

def testword(f: W.Flow) -> S.Value:
  decision(F.path(W.exec(T.retest(),f,0n)))

def sourceother(+v: Nat) -> {holderrecord(v,2n) == erasedrecord(v,3n) : S.Value}: {==}
def sourcelast(+v: Nat) -> {holderrecord(v,0n) == erasedrecord(v,1n) : S.Value}: {==}

def wanted(+post: S.Value) -> S.Value:
  S.apply(~S.pair,scalar(T.isempty(),post),S.member(post,88n))

def remaining(v: Nat) ->
  {testword(saved(v,3n,2n)) == S.Good{S.Pair{S.Bit{False{}},S.Table{[[2n]]}}} : S.Value}: {==}

def empty(v: Nat) ->
  {testword(saved(v,1n,0n)) == S.Good{S.Pair{S.Bit{True{}},S.Table{[[0n]]}}} : S.Value}: {==}

def skip(+v: Nat) ->
  {testword(erased(v,3n)) == wanted(erasedrecord(v,3n)) : S.Value}:
  %otherbit(v) : {testword(_) == wanted(erasedrecord(v,3n)) : S.Value}
  %sourceother(v) : {testword(saved(v,3n,2n)) == wanted(_) : S.Value}
  remaining(v)

def fallthrough(+v: Nat) ->
  {testword(erased(v,1n)) == wanted(erasedrecord(v,1n)) : S.Value}:
  %lastbit(v) : {testword(_) == wanted(erasedrecord(v,1n)) : S.Value}
  %sourcelast(v) : {testword(saved(v,1n,0n)) == wanted(_) : S.Value}
  empty(v)

def staleguard(+v: Nat) ->
  {S.binary(S.Ne{},S.Exact{},scalar(T.isempty(),holderrecord(v,1n)),S.first(wanted(erasedrecord(v,1n))))
    == S.bit(True{}) : S.Value}:
  %sourcelast(v) : {S.binary(S.Ne{},S.Exact{},scalar(T.isempty(),holderrecord(v,1n)),S.first(wanted(_)))
    == S.bit(True{}) : S.Value}
  {==}

# Execute the entire original block, including its branch target, only
# with a surviving bit. No rebinding or state substitution on this path.
def survived(f: W.Flow) -> W.Flow:
  F.path(W.exec(T.guarded(),f,0n))

def stillbound(+v: Nat) ->
  {W.get(locals(survived(erased(v,3n))),4n) ==
    W.row_pointer(64n,21n,W.Column{20n,5n,W.Boolean{},W.Unknown{}},keys(v),0n) : W.Slot}:
  %otherbit(v) : {W.get(locals(survived(_)),4n) ==
    W.row_pointer(64n,21n,W.Column{20n,5n,W.Boolean{},W.Unknown{}},keys(v),0n) : W.Slot}
  {==}

def observedholder(+v: Nat) -> S.Value:
  W.revision_result(reload(survived(erased(v,3n))),88n,holderrecord(v,3n))

def survivor(+v: Nat) ->
  {S.apply(~S.pair,S.bit(Nat.is_ne(v,0n)),holderrecord(v,2n)) == observedholder(v) : S.Value}:
  %otherbit(v) : {S.apply(~S.pair,S.bit(Nat.is_ne(v,0n)),holderrecord(v,2n)) ==
    W.revision_result(reload(survived(_)),88n,holderrecord(v,3n)) : S.Value}
  {==}

def flagged(+post: S.Value) -> S.Value:
  S.apply(~S.pair,scalar(T.key(),post),post)

def readback(+v: Nat) ->
  {observedholder(v) == flagged(erasedrecord(v,3n)) : S.Value}:
  %survivor(v) : {_ == flagged(erasedrecord(v,3n)) : S.Value}
  %sourceother(v) : {S.apply(~S.pair,S.bit(Nat.is_ne(v,0n)),holderrecord(v,2n)) == flagged(_) : S.Value}
  {==}

# Independent flat bytes. Replacing [88,96) preserves both byte 84
# and [96,104), as well as everything following the summary.
def bothwords(+v: Nat,+tail: List<&2,Nat>) ->
  {D.put_block(88n,word(2n),M.append(flat(v,3n),M.append(word(1n),tail))) ==
    Some{M.append(flat(v,2n),M.append(word(1n),tail))} : Maybe<&2,List<&2,Nat>>}: {==}

# For these two words bothwords proves all seven high bytes are zero.
def frombytes(post: Maybe<&2,List<&2,Nat>>) -> S.Value:
  match post:
    case Some{+mem}: flagged(projected(W.byte(mem,84n),W.byte(mem,88n),W.byte(mem,96n)))
    case None{}: S.Fault{}

def framed(+v: Nat,+tail: List<&2,Nat>) ->
  {observedholder(v) ==
    frombytes(D.put_block(88n,word(2n),M.append(flat(v,3n),M.append(word(1n),tail)))) : S.Value}:
  %survivor(v) : {_ == frombytes(D.put_block(88n,word(2n),M.append(flat(v,3n),M.append(word(1n),tail)))) : S.Value}
  %Equal.sym(Maybe<&2,List<&2,Nat>>,D.put_block(88n,word(2n),M.append(flat(v,3n),M.append(word(1n),tail))),
    Some{M.append(flat(v,2n),M.append(word(1n),tail))},bothwords(v,tail)) :
    {S.apply(~S.pair,S.bit(Nat.is_ne(v,0n)),holderrecord(v,2n)) == frombytes(_) : S.Value}
  {==}

def validholder(+r: S.Value) -> S.Value:
  S.bitmap(S.member(r,88n),S.member(r,89n),S.word(0n))

def retained(+v: Nat) ->
  {S.apply(~S.pair,validholder(holderrecord(v,3n)),validholder(S.second(observedholder(v)))) ==
   S.Good{S.Pair{S.Bit{True{}},S.Bit{True{}}}} : S.Value}:
  %survivor(v) : {S.apply(~S.pair,validholder(holderrecord(v,3n)),validholder(S.second(_))) ==
    S.Good{S.Pair{S.Bit{True{}},S.Bit{True{}}}} : S.Value}
  {==}

def earlyclear(+v: Nat) ->
  {validholder(S.update(S.table([[0n]]),S.second(observedholder(v)),89n)) == S.bit(False{}) : S.Value}:
  %survivor(v) : {validholder(S.update(S.table([[0n]]),S.second(_),89n)) == S.bit(False{}) : S.Value}
  {==}
