import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Memory.bend as M
import ./Bounds.bend as B

# A separate flat memory semantics. A byte store replaces exactly one
# existing byte, preserving the length, or fails past the last byte.
def keep(head: Nat, result: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match result:
    case None{}:
      None{}
    case Some{xs}:
      Some{head <> xs}

def put(address: Nat, b: Nat, bytes: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match address bytes:
    case _ Nil{}:
      None{}
    case 0n h <> tail:
      Some{b <> tail}
    case 1n+i h <> tail:
      keep(h, put(i, b, tail))

def frontier(xs: List<&2, Nat>, old: Nat, rest: List<&2, Nat>, b: Nat) ->
  {put(S.count(xs), b, M.append(xs, old <> rest)) ==
   Some{M.append(S.append(xs, b), rest)} : Maybe<&2, List<&2, Nat>>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      %frontier(t, old, rest, b) :
        {keep(h, put(S.count(t), b, M.append(t, old <> rest))) == keep(h, _) : Maybe<&2, List<&2, Nat>>}
      {==}

def offset(start: List<&2, Nat>, i: Nat, b: Nat, before: List<&2, Nat>, after: List<&2, Nat>,
           ok: {put(i, b, before) == Some{after} : Maybe<&2, List<&2, Nat>>}) ->
  {put(Nat.add(S.count(start), i), b, M.append(start, before)) ==
   Some{M.append(start, after)} : Maybe<&2, List<&2, Nat>>}:
  match start:
    case Nil{}:
      ok
    case h <> t:
      %offset(t, i, b, before, after, ok) :
        {keep(h, put(Nat.add(S.count(t), i), b, M.append(t, before))) == keep(h, _) :
         Maybe<&2, List<&2, Nat>>}
      {==}

# Observe just the payload store, before the two independent metadata
# stores update the length and allocator cursor.
def memory(f: W.Flow, +before: List<&2, Nat>, +rest: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match f:
    case W.Run{ls, W.EmptyStack{}, W.Writing{W.Saved{}, prefix, xs, n, cursor, spare, area}}:
      Some{M.append(before, M.append(prefix, M.append(xs, rest)))}
    case W.Fork{test, yes, no}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, test, memory(yes, before, rest), memory(no, before, rest))
    case _:
      None{}

def run(prefix: List<&2, Nat>, +xs: List<&2, Nat>, b: Nat, +spare: Nat) -> W.Flow:
  +i = S.count(xs)
  stack : W.Stack = W.Push{W.Small{b}, W.Push{W.Frontier{i, spare}, W.EmptyStack{}}}
  state : W.State = W.Writing{W.Saved{}, prefix, xs, i, i, spare, W.Area{0n,W.BaseLocals{},W.Unknown{}}}
  W.step(W.StoreByte{}, stack, W.BaseLocals{}, state, 0n)

def same(+i: Nat) -> {Nat.is_eq(i, i) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      same(j)

def fresh(+i: Nat, +spare: Nat, fits: {Nat.is_lt(i, spare) == True{} : Bool}) ->
  {True{} == Bool.and(Nat.is_eq(i, i), Nat.is_lt(i, spare)) : Bool}:
  %Equal.sym(Bool, Nat.is_eq(i, i), True{}, same(i)) : {True{} == Bool.and(_, Nat.is_lt(i, spare)) : Bool}
  Equal.sym(Bool, Nat.is_lt(i, spare), True{}, fits)

law absolute_store:
  for +before: List<&2, Nat>
  for +prefix: List<&2, Nat>
  for +xs: List<&2, Nat>
  for +old: Nat
  for +rest: List<&2, Nat>
  for +b: Nat
  for +spare: Nat
  for fits: {Nat.is_lt(S.count(xs), spare) == True{} : Bool}
  {put(Nat.add(S.count(before), Nat.add(S.count(prefix), S.count(xs))), b,
       M.append(before, M.append(prefix, M.append(xs, old <> rest)))) ==
   memory(run(prefix, xs, b, spare), before, rest) : Maybe<&2, List<&2, Nat>>}

def absolute_store(before, prefix, xs, old, rest, b, spare, fits):
  +data = M.append(xs, old <> rest)
  +end = M.append(S.append(xs, b), rest)
  +pos = Nat.add(S.count(prefix), S.count(xs))
  %fresh(S.count(xs), spare, fits) :
    {put(Nat.add(S.count(before), pos), b, M.append(before, M.append(prefix, data))) ==
     Bool.pick(Maybe<&2, List<&2, Nat>>, _, Some{M.append(before, M.append(prefix, end))}, None{}) :
     Maybe<&2, List<&2, Nat>>}
  offset(before, pos, b, M.append(prefix, data), M.append(prefix, end),
    offset(prefix, S.count(xs), b, data, end, frontier(xs, old, rest, b)))

# Flat memory.copy after snapshotting the source. These functions
# require one existing destination byte per source byte.
def replace_bytes(data: List<&2,Nat>, bytes: List<&2,Nat>) -> Maybe<&2, List<&2,Nat>>:
  match data bytes:
    case Nil{} mem:
      Some{mem}
    case a <> xs Nil{}:
      None{}
    case a <> xs b <> tail:
      keep(a, replace_bytes(xs, tail))

def put_block(address: Nat, data: List<&2,Nat>, bytes: List<&2,Nat>) -> Maybe<&2,List<&2,Nat>>:
  match address bytes:
    case 0n mem:
      replace_bytes(data, mem)
    case 1n+i Nil{}:
      None{}
    case 1n+i x <> xs:
      keep(x, put_block(i, data, xs))

def replaced(data: List<&2,Nat>, old: List<&2,Nat>, rest: List<&2,Nat>,
             width: {True{} == Nat.is_eq(S.count(data),S.count(old)) : Bool}) ->
  {replace_bytes(data,M.append(old,rest)) == Some{M.append(data,rest)} : Maybe<&2,List<&2,Nat>>}:
  match data old:
    case Nil{} Nil{}:
      {==}
    case Nil{} b <> ys:
      Empty.absurd({replace_bytes(Nil{},b <> M.append(ys,rest)) == Some{rest} :
        Maybe<&2,List<&2,Nat>>}, %width : B.Truth(_) Unit{})
    case a <> xs Nil{}:
      Empty.absurd({replace_bytes(a <> xs,rest) == Some{a <> M.append(xs,rest)} :
        Maybe<&2,List<&2,Nat>>}, %width : B.Truth(_) Unit{})
    case a <> xs b <> ys:
      %replaced(xs,ys,rest,width) :
        {keep(a,replace_bytes(xs,M.append(ys,rest))) == keep(a,_) : Maybe<&2,List<&2,Nat>>}
      {==}

def block_at(xs: List<&2,Nat>, data: List<&2,Nat>, old: List<&2,Nat>, rest: List<&2,Nat>,
             width: {True{} == Nat.is_eq(S.count(data),S.count(old)) : Bool}) ->
  {put_block(S.count(xs),data,M.append(xs,M.append(old,rest))) ==
   Some{M.append(S.concat(xs,data),rest)} : Maybe<&2,List<&2,Nat>>}:
  match xs:
    case Nil{}:
      replaced(data,old,rest,width)
    case h <> t:
      %block_at(t,data,old,rest,width) :
        {keep(h,put_block(S.count(t),data,M.append(t,M.append(old,rest)))) ==
         keep(h,_) : Maybe<&2,List<&2,Nat>>}
      {==}

def block_offset(start: List<&2,Nat>, i: Nat, data: List<&2,Nat>, before: List<&2,Nat>, after: List<&2,Nat>,
                 ok: {put_block(i,data,before) == Some{after} : Maybe<&2,List<&2,Nat>>}) ->
  {put_block(Nat.add(S.count(start),i),data,M.append(start,before)) ==
   Some{M.append(start,after)} : Maybe<&2,List<&2,Nat>>}:
  match start:
    case Nil{}:
      ok
    case h <> t:
      %block_offset(t,i,data,before,after,ok) :
        {keep(h,put_block(Nat.add(S.count(t),i),data,M.append(t,before))) ==
         keep(h,_) : Maybe<&2,List<&2,Nat>>}
      {==}

def block(prefix: List<&2,Nat>, +xs: List<&2,Nat>, data: List<&2,Nat>, +spare: Nat,
          area: W.Workspace) -> W.Flow:
  +i = S.count(xs)
  state : W.State = W.Writing{W.Saved{},prefix,xs,i,i,spare,area}
  W.write_bytes(W.Parcel{data}, W.Frontier{i,spare}, W.BaseLocals{}, W.EmptyStack{}, state)

def block_fits(+i: Nat, +n: Nat, +spare: Nat, fits: {Nat.is_le(Nat.add(i,n),spare) == True{} : Bool}) ->
  {True{} == Bool.and(Nat.is_eq(i,i), Nat.is_le(Nat.add(i,n),spare)) : Bool}:
  %Equal.sym(Bool, Nat.is_eq(i,i), True{}, same(i)) :
    {True{} == Bool.and(_, Nat.is_le(Nat.add(i,n),spare)) : Bool}
  Equal.sym(Bool, Nat.is_le(Nat.add(i,n),spare), True{}, fits)

law absolute_copy:
  for +before: List<&2,Nat>
  for +prefix: List<&2,Nat>
  for +xs: List<&2,Nat>
  for +old: List<&2,Nat>
  for +rest: List<&2,Nat>
  for +data: List<&2,Nat>
  for +spare: Nat
  for area: W.Workspace
  for width: {True{} == Nat.is_eq(S.count(data),S.count(old)) : Bool}
  for fits: {Nat.is_le(Nat.add(S.count(xs),S.count(data)),spare) == True{} : Bool}
  {put_block(Nat.add(S.count(before), Nat.add(S.count(prefix), S.count(xs))), data,
       M.append(before,M.append(prefix,M.append(xs,M.append(old,rest))))) ==
   memory(block(prefix,xs,data,spare,area),before,rest) : Maybe<&2,List<&2,Nat>>}

def absolute_copy(before,prefix,xs,old,rest,data,spare,area,width,fits):
  +original = M.append(xs,M.append(old,rest))
  +end = M.append(S.concat(xs,data),rest)
  +pos = Nat.add(S.count(prefix),S.count(xs))
  %block_fits(S.count(xs),S.count(data),spare,fits) :
    {put_block(Nat.add(S.count(before),pos),data,M.append(before,M.append(prefix,original))) ==
     Bool.pick(Maybe<&2,List<&2,Nat>>,_,Some{M.append(before,M.append(prefix,end))},None{}) :
     Maybe<&2,List<&2,Nat>>}
  block_offset(before,pos,data,M.append(prefix,original),M.append(prefix,end),
    block_offset(prefix,S.count(xs),data,original,end,block_at(xs,data,old,rest,width)))

def count(xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {S.count(S.concat(xs,ys)) == Nat.add(S.count(xs),S.count(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case x <> +tail:
      %count(tail,ys) : {1n+S.count(S.concat(tail,ys)) == 1n+_ : Nat}
      {==}

# A returned segment publishes the relative length and cursor in
# the caller's coordinate system, and discards all scratch contents.
def publish(ls: W.Locals, prefix: List<&2,Nat>, xs: List<&2,Nat>, +len: Nat, spare: Nat, top: Nat) -> W.Flow:
  area : W.Workspace = W.Area{top,W.BaseLocals{},W.Unknown{}}
  state : W.State = W.Writing{W.Saved{},prefix,xs,len,len,spare,area}
  W.Fork{True{},W.Run{ls,W.EmptyStack{},state},W.Trap{}}

def accepted(+i: Nat, +n: Nat, +spare: Nat,
             room: {True{} == Nat.is_le(Nat.add(i,10n),spare) : Bool},
             fits: {True{} == Nat.is_le(n,10n) : Bool}) ->
  {True{} == Bool.and(W.reserved(i,i,i,spare),Nat.is_le(n,10n)) : Bool}:
  +step = Nat.is_le(Nat.add(i,10n),spare)
  %Equal.sym(Bool,Nat.is_eq(i,i),True{},same(i)) :
    {True{} == Bool.and(Bool.and(_,Bool.and(_,step)),Nat.is_le(n,10n)) : Bool}
  %room : {True{} == Bool.and(_,Nat.is_le(n,10n)) : Bool}
  fits

law segment_return:
  for +flow: W.Flow
  for +ls: W.Locals
  for +prefix: List<&2,Nat>
  for +xs: List<&2,Nat>
  for +data: List<&2,Nat>
  for +spare: Nat
  for +top: Nat
  for returned: {W.observe(flow) == S.Good{S.Buffer{Nil{},data}} : S.Value}
  for room: {True{} == Nat.is_le(Nat.add(S.count(xs),10n),spare) : Bool}
  for fits: {True{} == Nat.is_le(S.count(data),10n) : Bool}
  {W.merge(W.observe(flow),ls,prefix,xs,S.count(xs),S.count(xs),spare,top) ==
   publish(ls,prefix,S.concat(xs,data),Nat.add(S.count(xs),S.count(data)),spare,top) : W.Flow}

def segment_return(flow,ls,prefix,xs,data,spare,top,returned,room,fits):
  +i = S.count(xs)
  +end = S.concat(xs,data)
  +n = S.count(end)
  +v : S.Value = S.Good{S.Buffer{Nil{},data}}
  %count(xs,data) : {W.merge(W.observe(flow),ls,prefix,xs,i,i,spare,top) == publish(ls,prefix,end,_,spare,top) : W.Flow}
  %Equal.sym(S.Value,W.observe(flow),v,returned) :
    {W.merge(_,ls,prefix,xs,i,i,spare,top) == publish(ls,prefix,end,n,spare,top) : W.Flow}
  +area : W.Workspace = W.Area{top,W.BaseLocals{},W.Unknown{}}
  +state : W.State = W.Writing{W.Saved{},prefix,end,n,n,spare,area}
  %accepted(i,S.count(data),spare,room,fits) :
    {W.Fork{_,W.Run{ls,W.EmptyStack{},state},W.Trap{}} == publish(ls,prefix,end,n,spare,top) : W.Flow}
  {==}

# The scratch reservation is an upper bound. Only the bytes the
# helper actually emitted are replaced, starting after both the
# incoming prefix and any fields already written by this caller.
law absolute_segment:
  for +before: List<&2,Nat>
  for +prefix: List<&2,Nat>
  for +xs: List<&2,Nat>
  for +old: List<&2,Nat>
  for +rest: List<&2,Nat>
  for +data: List<&2,Nat>
  for +spare: Nat
  for +top: Nat
  for +ls: W.Locals
  for +flow: W.Flow
  for returned: {W.observe(flow) == S.Good{S.Buffer{Nil{},data}} : S.Value}
  for width: {True{} == Nat.is_eq(S.count(data),S.count(old)) : Bool}
  for room: {True{} == Nat.is_le(Nat.add(S.count(xs),10n),spare) : Bool}
  for fits: {True{} == Nat.is_le(S.count(data),10n) : Bool}
  {put_block(Nat.add(S.count(before),Nat.add(S.count(prefix),S.count(xs))),data,
       M.append(before,M.append(prefix,M.append(xs,M.append(old,rest))))) ==
   memory(W.merge(W.observe(flow),ls,prefix,xs,S.count(xs),S.count(xs),spare,top),before,rest) :
   Maybe<&2,List<&2,Nat>>}

def absolute_segment(before,prefix,xs,old,rest,data,spare,top,ls,flow,returned,width,room,fits):
  +original = M.append(xs,M.append(old,rest))
  +end = M.append(S.concat(xs,data),rest)
  +i = S.count(xs)
  +pos = Nat.add(S.count(prefix),i)
  +f = W.merge(W.observe(flow),ls,prefix,xs,i,i,spare,top)
  +success = publish(ls,prefix,S.concat(xs,data),Nat.add(i,S.count(data)),spare,top)
  %Equal.sym(W.Flow,f,success,segment_return(flow,ls,prefix,xs,data,spare,top,returned,room,fits)) :
    {put_block(Nat.add(S.count(before),pos),data,M.append(before,M.append(prefix,original))) ==
     memory(_,before,rest) : Maybe<&2,List<&2,Nat>>}
  block_offset(before,pos,data,M.append(prefix,original),M.append(prefix,end),
    block_offset(prefix,i,data,original,end,block_at(xs,data,old,rest,width)))

# Subtracting the caller's allocation and checking a new frame there
# leaves exactly the offsets that fit in the original scratch region.
law scratch_bound:
  for +budget: Nat
  for +top: Nat
  for +width: Nat
  for entry: W.Flow
  for xs: List<&2,Nat>
  for ys: List<&2,Nat>
  for i: Nat
  for j: Nat
  for cap: Nat
  {Bool.and(Nat.is_le(top,budget),
     Nat.is_le(width,W.unallocated(W.Segment{entry,xs,ys,i,j,cap,top},budget))) ==
   Nat.is_le(Nat.add(top,width),budget) : Bool}

def scratch_bound(budget,top,width,entry,xs,ys,i,j,cap):
  match budget top:
    case 0n 0n:
      {==}
    case 0n 1n+t:
      {==}
    case 1n+b 0n:
      {==}
    case 1n+b 1n+t:
      scratch_bound(b,t,width,entry,xs,ys,i,j,cap)

# A store to an initialized byte must preserve the allocation, including
# the bytes after the payload and all bytes before its base address.
def indexed_run(xs: List<&2,Nat>, i: Nat, b: Nat) -> W.Flow:
  stack : W.Stack = W.Push{W.Small{b}, W.Push{W.OutputCell{i}, W.EmptyStack{}}}
  state : W.State = W.Writing{W.Saved{},xs,Nil{},0n,0n,0n,W.Area{0n,W.BaseLocals{},W.Unknown{}}}
  W.step(W.StoreByte{},stack,W.BaseLocals{},state,0n)

law same_size:
  for +xs: List<&2,Nat>
  for +i: Nat
  for +b: Nat
  {S.count(S.replace_byte(xs,i,b)) == S.count(xs) : Nat}

def same_size(xs,i,b):
  match xs i:
    case Nil{} _:
      {==}
    case h <> tail 0n:
      {==}
    case h <> tail 1n+j:
      %same_size(tail,j,b) : {1n+S.count(S.replace_byte(tail,j,b)) == 1n+_ : Nat}
      {==}

def inside(+xs: List<&2,Nat>, +i: Nat, +b: Nat, +rest: List<&2,Nat>,
           valid: B.Truth(Nat.is_lt(i,S.count(xs)))) ->
  {put(i,b,M.append(xs,rest)) == Some{M.append(S.replace_byte(xs,i,b),rest)} :
   Maybe<&2,List<&2,Nat>>}:
  match xs i:
    case Nil{} 0n:
      match valid:
    case Nil{} 1n+j:
      match valid:
    case h <> tail 0n:
      {==}
    case h <> tail 1n+j:
      %inside(tail,j,b,rest,valid) :
        {keep(h,put(j,b,M.append(tail,rest))) == keep(h,_) : Maybe<&2,List<&2,Nat>>}
      {==}

def split(+b: Bool, ok: {b == True{} : Bool}) -> {True{} == b : Bool} & B.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : {True{} == _ : Bool} & B.Truth(_)
  ({==},Unit{})

law indexed_store:
  for +before: List<&2,Nat>
  for +xs: List<&2,Nat>
  for +rest: List<&2,Nat>
  for +i: Nat
  for +b: Nat
  for ok: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}
  {put(Nat.add(S.count(before),i),b,M.append(before,M.append(xs,rest))) ==
   memory(indexed_run(xs,i,b),before,rest) : Maybe<&2,List<&2,Nat>>}

def indexed_result(+before: List<&2,Nat>, +xs: List<&2,Nat>, +rest: List<&2,Nat>, +i: Nat, +b: Nat,
                   evidence: {True{} == Nat.is_lt(i,S.count(xs)) : Bool} & B.Truth(Nat.is_lt(i,S.count(xs)))) ->
  {put(Nat.add(S.count(before),i),b,M.append(before,M.append(xs,rest))) ==
   memory(indexed_run(xs,i,b),before,rest) : Maybe<&2,List<&2,Nat>>}:
  (test, valid) = evidence
  +end = M.append(S.replace_byte(xs,i,b),rest)
  %test :
    {put(Nat.add(S.count(before),i),b,M.append(before,M.append(xs,rest))) ==
     Bool.pick(Maybe<&2,List<&2,Nat>>,_,Some{M.append(before,end)},None{}) :
     Maybe<&2,List<&2,Nat>>}
  offset(before,i,b,M.append(xs,rest),end,inside(xs,i,b,rest,valid))

def indexed_store(before,xs,rest,i,b,ok):
  indexed_result(before,xs,rest,i,b,split(Nat.is_lt(i,S.count(xs)),ok))
