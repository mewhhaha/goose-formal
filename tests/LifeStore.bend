import Base
import ./Target.bend as T
import ./LifeKeyFrame.bend as H
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Store.bend as D
import ./Memory.bend as M

# One writable data word, one read-only summary, no change of table role.
# Execute the word and mask quotes after the borrow. Code in the gaps is
# outside this fragment. Do not inject a value into local 14 at the guard.
def run(code: W.Code,f: W.Flow) -> W.Flow:
  F.path(W.exec(code,f,0n))

# Reuse a checked state without reducing the preceding executions again.
def advance(+op: W.Code,+before: W.Flow,+normal: W.Flow,+post: W.Flow,
            at: {normal == before : W.Flow}, step: {post == run(op,normal) : W.Flow}) ->
  {post == run(op,before) : W.Flow}:
  %at : {post == run(op,_) : W.Flow}
  step

def compute(v: Nat) -> W.Flow:
  run(T.masks(),run(T.wordindex(),H.borrow(H.holder(v,1n,0n),1n,0n)))

def cols() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Unknown{}}

def ready(+v: Nat) -> W.Locals:
  args : W.Locals = W.SetAt{1n,W.Long{0n},W.SetAt{0n,H.holder(v,1n,0n),W.BaseLocals{}}}
  +flag : W.Slot = W.Column{20n,5n,W.Boolean{},W.Unknown{}}
  keyslice : W.Slot = W.Rows{64n,21n,W.ReadOnly{flag},H.keys(v)}
  ptr = W.row_pointer(64n,21n,flag,H.keys(v),0n)
  start : W.Locals = W.SetAt{4n,ptr,W.SetAt{12n,keyslice,W.SetAt{4n,H.holder(v,1n,1320n),args}}}
  W.SetAt{14n,W.Shifted64{1n,0n},W.SetAt{13n,W.Shifted64{1n,0n},W.SetAt{12n,W.Long{0n},start}}}

def state(w: Nat) -> W.State:
  W.Revising{W.Saved{},[[w]],0n,W.Unknown{}}

def computed(+v: Nat) ->
  {W.Run{ready(v),W.EmptyStack{},state(1n)} == compute(v) : W.Flow}: {==}

def header(v: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{15n,W.Rows{88n,8n,cols(),[[1n]]},W.SetAt{3n,H.holder(v,1n,1832n),ls}}

def after(+v: Nat) -> W.Locals:
  addr : W.Slot = W.Existing{0n,W.RowData{8n,cols()},0n}
  W.SetAt{15n,W.Long{0n},W.SetAt{3n,addr,header(v,ready(v))}}

def stored(+v: Nat) ->
  {W.Run{after(v),W.EmptyStack{},state(0n)} == run(T.erase(),compute(v)) : W.Flow}:
  %computed(v) : {W.Run{after(v),W.EmptyStack{},state(0n)} == run(T.erase(),_) : W.Flow}
  {==}

def reload(v: Nat) -> W.Flow:
  run(T.datahead(),run(T.erase(),compute(v)))

def opened(+v: Nat) -> W.Flow:
  W.Run{header(v,after(v)),W.EmptyStack{},state(0n)}

def datahead(+v: Nat) ->
  {opened(v) == reload(v) : W.Flow}:
  %stored(v) : {opened(v) == run(T.datahead(),_) : W.Flow}
  {==}

# Fallthrough retains the entire current state with the zero data row.
def zero(+v: Nat) ->
  {opened(v) == run(T.guardtail(),opened(v)) : W.Flow}: {==}

def retested(+v: Nat) ->
  {opened(v) == run(T.guardtail(),reload(v)) : W.Flow}:
  advance(T.guardtail(),reload(v),opened(v),opened(v),datahead(v),zero(v))

def summary() -> W.Slot:
  W.row_pointer(96n,8n,cols(),[[1n]],0n)

def current(+v: Nat) -> W.Locals:
  rows : W.Slot = W.Rows{96n,8n,W.ReadOnly{cols()},[[1n]]}
  W.SetAt{15n,rows,W.SetAt{3n,H.holder(v,1n,1856n),header(v,after(v))}}

def summaryhead(+v: Nat) ->
  {W.Run{current(v),W.EmptyStack{},state(0n)} == run(T.summaryhead(),run(T.guardtail(),reload(v))) : W.Flow}:
  advance(T.summaryhead(),run(T.guardtail(),reload(v)),opened(v),
    W.Run{current(v),W.EmptyStack{},state(0n)},retested(v),{==})

def prepared(+v: Nat) -> W.Flow:
  ls : W.Locals = W.SetAt{15n,W.Long{0n},W.SetAt{3n,summary(),W.SetAt{16n,W.Long{0n},current(v)}}}
  W.Run{ls,W.Push{W.Long{0n},W.Push{summary(),W.EmptyStack{}}},state(0n)}

# The selected instructions stop just before i64.store at byte 6515.
def pending(+v: Nat) ->
  {prepared(v) == run(T.prestore(),run(T.summaryhead(),run(T.guardtail(),reload(v)))) : W.Flow}:
  advance(T.prestore(),run(T.summaryhead(),run(T.guardtail(),reload(v))),
    W.Run{current(v),W.EmptyStack{},state(0n)},prepared(v),summaryhead(v),{==})

# Why removing ReadOnly is insufficient. Equal scalar row indices in
# two distinct payloads lose their base under the single-table profile.
def unkeyed(+w: Nat) ->
  {W.match_address(state(w),88n,8n,cols(),[[0n]],0n) ==
   W.match_address(state(w),96n,8n,cols(),[[1n]],0n) : W.Slot}: {==}

# Independent flat-store calculation on the resolved operands. This is
# not a W.exec transition. Require both the updated data row and the
# correctly typed summary pointer. All eight bytes of the result are zero.
def image(v: Nat,x: Nat,y: Nat,tail: List<&2,Nat>) -> List<&2,Nat>:
  M.append(H.flat(v,x),M.append(H.word(y),tail))

def put(post: Maybe<&2,List<&2,Nat>>,addr: Nat) -> Maybe<&2,List<&2,Nat>>:
  match post:
    case Some{mem}: D.put_block(addr,H.word(0n),mem)
    case None{}: None{}

def flat(f: W.Flow,v: Nat,tail: List<&2,Nat>) -> Maybe<&2,List<&2,Nat>>:
  match f:
    case W.Run{_,W.Push{W.Long{0n},W.Push{W.Record{p,0n,W.RowData{8n,W.Cell{0n,W.Long{1n},W.Unknown{}}}},W.EmptyStack{}}},
               W.Revising{W.Saved{},[[0n]],0n,W.Unknown{}}}:
      put(D.put_block(88n,H.word(0n),image(v,1n,1n,tail)),p)
    case _: None{}

def physical(+v: Nat,+tail: List<&2,Nat>) ->
  {Some{image(v,0n,0n,tail)} == flat(run(T.prestore(),run(T.summaryhead(),run(T.guardtail(),reload(v)))),v,tail) : Maybe<&2,List<&2,Nat>>}:
  %pending(v) : {Some{image(v,0n,0n,tail)} == flat(_,v,tail) : Maybe<&2,List<&2,Nat>>}
  {==}

def clear(+post: S.Value) -> S.Value:
  S.update(S.set_word([[1n]],0n,0n,H.scalar(T.clearword(),post)),post,89n)

def sourceclear(+v: Nat) ->
  {H.projected(v,0n,0n) == clear(H.holderrecord(v,0n)) : S.Value}: {==}

def agrees(+v: Nat,+tail: List<&2,Nat>) ->
  {H.frombytes(flat(run(T.prestore(),run(T.summaryhead(),run(T.guardtail(),reload(v)))),v,tail)) ==
   H.flagged(clear(H.erasedrecord(v,1n))) : S.Value}:
  %physical(v,tail) : {H.frombytes(_) == H.flagged(clear(H.erasedrecord(v,1n))) : S.Value}
  %H.sourcelast(v) : {H.frombytes(Some{image(v,0n,0n,tail)}) == H.flagged(clear(_)) : S.Value}
  %sourceclear(v) : {H.frombytes(Some{image(v,0n,0n,tail)}) == H.flagged(_) : S.Value}
  {==}
