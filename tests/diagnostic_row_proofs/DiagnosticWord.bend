import Base
import ./Signed.bend as Z
import ./Bounds.bend as B
import ./Residue.bend as R
import ./Threshold.bend as H
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticIndex.bend as I

# A valid index selects one complete cell. First locate it without
# referring to the values or to how many times it has been overwritten.
def valid(+i: Nat,fit: {Nat.is_lt(i,65n) == True{} : Bool}) -> Z.Below(i,65n):
  R.below(i,65n,
    %Equal.sym(Bool,Nat.is_lt(i,65n),True{},fit) : B.Truth(_)
    Unit{})

def starts(i: Nat,n: Nat,fit: Z.Below(i,n)) -> Z.Below(Nat.mul(i,8n),Nat.mul(n,8n)):
  match i n:
    case _ 0n:
      match fit:
    case 0n 1n+n: Unit{}
    case 1n+j 1n+n: starts(j,n,fit)

def earlier(i: Nat,n: Nat,fit: Z.Below(i,n)) -> {Nat.is_le(n,i) == False{} : Bool}:
  match i n:
    case _ 0n:
      match fit:
    case 0n 1n+n: {==}
    case 1n+j 1n+n: earlier(j,n,fit)

def lower(k: Nat,i: Nat) -> {Nat.is_le(Nat.mul(k,8n),I.address(k,i)) == True{} : Bool}:
  match k i:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+p index: lower(p,index)

def relative(k: Nat,i: Nat) -> {Nat.sub(I.address(k,i),Nat.mul(k,8n)) == Nat.mul(i,8n) : Nat}:
  match k i:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+p index: relative(p,index)

def hit(+k: Nat,+i: Nat,fit: Z.Below(i,65n)) ->
  {W.within_span(Nat.mul(k,8n),520n,I.address(k,i)) == True{} : Bool}:
  +base = Nat.mul(k,8n)
  +end = Nat.add(I.address(k,i),8n)
  %Equal.sym(Bool,Nat.is_le(base,I.address(k,i)),True{},lower(k,i)) :
    {Bool.and(_,Nat.is_le(end,Nat.add(base,520n))) == True{} : Bool}
  H.le(end,Nat.add(base,520n),I.shift(k,Nat.mul(i,8n),520n,I.scale(i,65n,fit)))

def misses(+k: Nat,+i: Nat,+spare: Nat,fit: Z.Below(i,65n)) ->
  {W.within_span(I.top(k,spare),520n,I.address(k,i)) == False{} : Bool}:
  +base = Nat.mul(k,8n)
  +at = I.address(k,i)
  +limit = I.top(k,spare)
  %Equal.sym(Bool,Nat.is_le(limit,at),False{},earlier(at,limit,
    B.offset_below(base,Nat.mul(i,8n),Nat.add(520n,spare),
      B.room(Nat.mul(i,8n),520n,spare,starts(i,65n,fit))))) :
    {Bool.and(_,Nat.is_le(Nat.add(at,8n),Nat.add(limit,520n))) == False{} : Bool}
  {==}

# Prove the old load and the new map together. Both must pick the same
# span. A skipped span remains in the output with all its old writes.
type Access is Data:
  Found{word: W.Slot,updates: W.WordSpans}

def update(+at: Nat,v: Nat,+rows: W.WordSpans) -> Access:
  Found{W.span_read(at,rows),W.span_write(at,v,rows)}

def branch(+within: Bool,+at: Nat,+v: Nat,+base: Nat,+cells: W.WordWrites,+rest: W.WordSpans,
           +offset: Nat) -> Access:
  Found{Bool.pick(W.Slot,within,W.Long{W.word_value(offset,cells)},W.span_read(at,rest)),
    Bool.pick(W.WordSpans,within,W.WordSpan{base,520n,W.WordAt{offset,v,cells},rest},
      W.WordSpan{base,520n,cells,W.span_write(at,v,rest)})}

def changed(+at: Nat,v: Nat,+base: Nat,+cells: W.WordWrites,rest: W.WordSpans) -> Access:
  Found{W.Long{W.word_value(at,cells)},W.WordSpan{base,520n,W.WordAt{at,v,cells},rest}}

def selected(+k: Nat,+i: Nat,+v: Nat,+cells: W.WordWrites,+rest: W.WordSpans,fit: Z.Below(i,65n)) ->
  {update(I.address(k,i),v,W.WordSpan{Nat.mul(k,8n),520n,cells,rest}) ==
   changed(Nat.mul(i,8n),v,Nat.mul(k,8n),cells,rest) : Access}:
  +base = Nat.mul(k,8n)
  +at = I.address(k,i)
  +expected = changed(Nat.mul(i,8n),v,base,cells,rest)
  %Equal.sym(Bool,W.within_span(base,520n,at),True{},hit(k,i,fit)) :
    {branch(_,at,v,base,cells,rest,Nat.sub(at,base)) == expected : Access}
  %Equal.sym(Nat,Nat.sub(at,base),Nat.mul(i,8n),relative(k,i)) :
    {branch(True{},at,v,base,cells,rest,_) == expected : Access}
  {==}

def retain(base: Nat,cells: W.WordWrites,a: Access) -> Access:
  match a:
    case Found{value,rows}: Found{value,W.WordSpan{base,520n,cells,rows}}

def skipped(+k: Nat,+i: Nat,+v: Nat,+spare: Nat,+cells: W.WordWrites,+rest: W.WordSpans,+result: Access,
            fit: Z.Below(i,65n),picked: {update(I.address(k,i),v,rest) == result : Access}) ->
  {update(I.address(k,i),v,W.WordSpan{I.top(k,spare),520n,cells,rest}) ==
   retain(I.top(k,spare),cells,result) : Access}:
  +base = I.top(k,spare)
  +at = I.address(k,i)
  %Equal.sym(Bool,W.within_span(base,520n,at),False{},misses(k,i,spare,fit)) :
    {branch(_,at,v,base,cells,rest,Nat.sub(at,base)) == retain(base,cells,result) : Access}
  %picked : {branch(False{},at,v,base,cells,rest,Nat.sub(at,base)) == retain(base,cells,_) : Access}
  {==}

# Copying the initial snapshots inserts them in reverse chronological
# order. In front of a working row there are only later, higher regions.
def curr(+i: Nat,+v: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
         +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,fit: Z.Below(i,65n)) ->
  {update(I.address(130n,i),v,I.rows(a,b,c,x,y,z)) ==
   Found{W.Long{W.word_value(Nat.mul(i,8n),c)},I.rows(a,b,W.WordAt{Nat.mul(i,8n),v,c},x,y,z)} : Access}:
  +rest : W.WordSpans = W.WordSpan{2600n,520n,z,W.WordSpan{520n,520n,b,
    W.WordSpan{2080n,520n,y,W.WordSpan{0n,520n,a,W.WordSpan{1560n,520n,x,W.NoSpans{}}}}}}
  selected(130n,i,v,c,rest,fit)

def prev(+i: Nat,+v: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
         +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {update(I.address(65n,i),v,I.rows(a,b,c,x,y,z)) ==
   Found{W.Long{W.word_value(Nat.mul(i,8n),b)},I.rows(a,W.WordAt{Nat.mul(i,8n),v,b},c,x,y,z)} : Access}:
  +tail : W.WordSpans = W.WordSpan{2080n,520n,y,W.WordSpan{0n,520n,a,W.WordSpan{1560n,520n,x,W.NoSpans{}}}}
  +before : W.WordSpans = W.WordSpan{520n,520n,b,tail}
  +after = changed(Nat.mul(i,8n),v,520n,b,tail)
  skipped(65n,i,v,0n,c,W.WordSpan{2600n,520n,z,before},retain(2600n,z,after),valid(i,fit),
    skipped(65n,i,v,1560n,z,before,after,valid(i,fit),selected(65n,i,v,b,tail,valid(i,fit))))

def prev2(+i: Nat,+v: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
          +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {update(I.address(0n,i),v,I.rows(a,b,c,x,y,z)) ==
   Found{W.Long{W.word_value(Nat.mul(i,8n),a)},I.rows(W.WordAt{Nat.mul(i,8n),v,a},b,c,x,y,z)} : Access}:
  +tail : W.WordSpans = W.WordSpan{1560n,520n,x,W.NoSpans{}}
  +before : W.WordSpans = W.WordSpan{0n,520n,a,tail}
  +temp : W.WordSpans = W.WordSpan{2080n,520n,y,before}
  +second : W.WordSpans = W.WordSpan{520n,520n,b,temp}
  +after = changed(Nat.mul(i,8n),v,0n,a,tail)
  +kept = retain(2080n,y,after)
  +other = retain(520n,b,kept)
  skipped(0n,i,v,520n,c,W.WordSpan{2600n,520n,z,second},retain(2600n,z,other),valid(i,fit),
    skipped(0n,i,v,2080n,z,second,other,valid(i,fit),
      skipped(0n,i,v,0n,b,temp,kept,valid(i,fit),
        skipped(0n,i,v,1560n,y,before,after,valid(i,fit),selected(0n,i,v,a,tail,valid(i,fit))))))

def original(access: Access) -> W.Slot:
  match access:
    case Found{value,rows}: value

def written(access: Access) -> W.WordSpans:
  match access:
    case Found{value,rows}: rows

def saw(+at: Nat,+v: Nat,+rows: W.WordSpans,+x: Nat,+next: W.WordSpans,
        h: {update(at,v,rows) == Found{W.Long{x},next} : Access}) ->
  {W.span_read(at,rows) == W.Long{x} : W.Slot}:
  %h : {W.span_read(at,rows) == original(_) : W.Slot}
  {==}

def set(+at: Nat,+v: Nat,+rows: W.WordSpans,+x: Nat,+next: W.WordSpans,
        h: {update(at,v,rows) == Found{W.Long{x},next} : Access}) ->
  {W.span_write(at,v,rows) == next : W.WordSpans}:
  %h : {W.span_write(at,v,rows) == written(_) : W.WordSpans}
  {==}

# The interpreter checks the frame extent again at the actual load and
# store. These equations make the map proofs above executable.
def live(rows: W.WordSpans) -> W.State:
  I.live(3120n,rows)

def read(at: Nat,ls: W.Locals,rows: W.WordSpans,m: Nat) -> W.Flow:
  F.path(W.step_with(W.Load64{},W.Push{W.Frame{at},W.EmptyStack{}},ls,live(rows),m,0n))

def write(at: Nat,v: Nat,ls: W.Locals,rows: W.WordSpans,m: Nat) -> W.Flow:
  F.path(W.step_with(W.Store64{},W.Push{W.Long{v},W.Push{W.Frame{at},W.EmptyStack{}}},ls,live(rows),m,0n))

def loaded(x: Nat,ls: W.Locals,rows: W.WordSpans) -> W.Flow:
  W.Run{ls,W.Push{W.Long{x},W.EmptyStack{}},live(rows)}

def stored(ls: W.Locals,rows: W.WordSpans) -> W.Flow:
  W.Run{ls,W.EmptyStack{},live(rows)}

def load(+at: Nat,+ls: W.Locals,m: Nat,+rows: W.WordSpans,+x: Nat,
         h: {W.span_read(at,rows) == W.Long{x} : W.Slot},fit: {W.room(at,8n,3120n) == True{} : Bool}) ->
  {read(at,ls,rows,m) == loaded(x,ls,rows) : W.Flow}:
  +done = loaded(x,ls,rows)
  %Equal.sym(W.Slot,W.span_read(at,rows),W.Long{x},h) :
    {F.path(W.Fork{W.room(at,8n,3120n),W.push(_,ls,W.EmptyStack{},live(rows)),W.Trap{}}) == done : W.Flow}
  %Equal.sym(Bool,W.room(at,8n,3120n),True{},fit) : {F.path(W.Fork{_,done,W.Trap{}}) == done : W.Flow}
  {==}

def store(+at: Nat,+v: Nat,+ls: W.Locals,m: Nat,+rows: W.WordSpans,+x: Nat,+next: W.WordSpans,
          h: {W.span_read(at,rows) == W.Long{x} : W.Slot},ok: {W.span_write(at,v,rows) == next : W.WordSpans},
          fit: {W.room(at,8n,3120n) == True{} : Bool}) ->
  {write(at,v,ls,rows,m) == stored(ls,next) : W.Flow}:
  %Equal.sym(W.Slot,W.span_read(at,rows),W.Long{x},h) :
    {F.path(W.write_slot(_,at,v,rows,W.Saved{},3120n,ls,W.EmptyStack{})) == stored(ls,next) : W.Flow}
  %Equal.sym(Bool,W.room(at,8n,3120n),True{},fit) :
    {F.path(W.Fork{_,stored(ls,W.span_write(at,v,rows)),W.Trap{}}) == stored(ls,next) : W.Flow}
  %ok : {stored(ls,W.span_write(at,v,rows)) == stored(ls,_) : W.Flow}
  {==}

def both(+at: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+rows: W.WordSpans,+x: Nat,+next: W.WordSpans,
         +h: {update(at,v,rows) == Found{W.Long{x},next} : Access},+fit: {W.room(at,8n,3120n) == True{} : Bool}) ->
  {read(at,ls,rows,m) == loaded(x,ls,rows) : W.Flow} &
  {write(at,v,ls,rows,m) == stored(ls,next) : W.Flow}:
  (load(at,ls,m,rows,x,saw(at,v,rows,x,next,h),fit),
   store(at,v,ls,m,rows,x,next,saw(at,v,rows,x,next,h),set(at,v,rows,x,next,h),fit))

def prev2_cell(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {read(I.address(0n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),a),ls,I.rows(a,b,c,x,y,z)) : W.Flow} &
  {write(I.address(0n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(W.WordAt{Nat.mul(i,8n),v,a},b,c,x,y,z)) : W.Flow}:
  both(I.address(0n,i),v,ls,m,I.rows(a,b,c,x,y,z),W.word_value(Nat.mul(i,8n),a),
    I.rows(W.WordAt{Nat.mul(i,8n),v,a},b,c,x,y,z),
    prev2(i,v,a,b,c,x,y,z,fit),I.room(0n,i,2600n,valid(i,fit)))

def prev_cell(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {read(I.address(65n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),b),ls,I.rows(a,b,c,x,y,z)) : W.Flow} &
  {write(I.address(65n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(a,W.WordAt{Nat.mul(i,8n),v,b},c,x,y,z)) : W.Flow}:
  both(I.address(65n,i),v,ls,m,I.rows(a,b,c,x,y,z),W.word_value(Nat.mul(i,8n),b),
    I.rows(a,W.WordAt{Nat.mul(i,8n),v,b},c,x,y,z),
    prev(i,v,a,b,c,x,y,z,fit),I.room(65n,i,2080n,valid(i,fit)))

def curr_cell(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {read(I.address(130n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),c),ls,I.rows(a,b,c,x,y,z)) : W.Flow} &
  {write(I.address(130n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(a,b,W.WordAt{Nat.mul(i,8n),v,c},x,y,z)) : W.Flow}:
  both(I.address(130n,i),v,ls,m,I.rows(a,b,c,x,y,z),W.word_value(Nat.mul(i,8n),c),
    I.rows(a,b,W.WordAt{Nat.mul(i,8n),v,c},x,y,z),
    curr(i,v,a,b,c,x,y,z,valid(i,fit)),I.room(130n,i,1560n,valid(i,fit)))

# Project either half while retaining the same shared access proof.

def prev2_read(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {read(I.address(0n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),a),ls,I.rows(a,b,c,x,y,z)) : W.Flow}:
  Pair.fst({read(I.address(0n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),a),ls,I.rows(a,b,c,x,y,z)) : W.Flow},
    {write(I.address(0n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(W.WordAt{Nat.mul(i,8n),v,a},b,c,x,y,z)) : W.Flow},
    prev2_cell(i,v,ls,m,a,b,c,x,y,z,fit))

def prev2_write(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {write(I.address(0n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(W.WordAt{Nat.mul(i,8n),v,a},b,c,x,y,z)) : W.Flow}:
  Pair.snd({read(I.address(0n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),a),ls,I.rows(a,b,c,x,y,z)) : W.Flow},
    {write(I.address(0n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(W.WordAt{Nat.mul(i,8n),v,a},b,c,x,y,z)) : W.Flow},
    prev2_cell(i,v,ls,m,a,b,c,x,y,z,fit))

def prev_read(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {read(I.address(65n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),b),ls,I.rows(a,b,c,x,y,z)) : W.Flow}:
  Pair.fst({read(I.address(65n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),b),ls,I.rows(a,b,c,x,y,z)) : W.Flow},
    {write(I.address(65n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(a,W.WordAt{Nat.mul(i,8n),v,b},c,x,y,z)) : W.Flow},
    prev_cell(i,v,ls,m,a,b,c,x,y,z,fit))

def prev_write(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {write(I.address(65n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(a,W.WordAt{Nat.mul(i,8n),v,b},c,x,y,z)) : W.Flow}:
  Pair.snd({read(I.address(65n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),b),ls,I.rows(a,b,c,x,y,z)) : W.Flow},
    {write(I.address(65n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(a,W.WordAt{Nat.mul(i,8n),v,b},c,x,y,z)) : W.Flow},
    prev_cell(i,v,ls,m,a,b,c,x,y,z,fit))

def curr_read(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {read(I.address(130n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),c),ls,I.rows(a,b,c,x,y,z)) : W.Flow}:
  Pair.fst({read(I.address(130n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),c),ls,I.rows(a,b,c,x,y,z)) : W.Flow},
    {write(I.address(130n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(a,b,W.WordAt{Nat.mul(i,8n),v,c},x,y,z)) : W.Flow},
    curr_cell(i,v,ls,m,a,b,c,x,y,z,fit))

def curr_write(+i: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
              +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {write(I.address(130n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(a,b,W.WordAt{Nat.mul(i,8n),v,c},x,y,z)) : W.Flow}:
  Pair.snd({read(I.address(130n,i),ls,I.rows(a,b,c,x,y,z),m) ==
   loaded(W.word_value(Nat.mul(i,8n),c),ls,I.rows(a,b,c,x,y,z)) : W.Flow},
    {write(I.address(130n,i),v,ls,I.rows(a,b,c,x,y,z),m) ==
   stored(ls,I.rows(a,b,W.WordAt{Nat.mul(i,8n),v,c},x,y,z)) : W.Flow},
    curr_cell(i,v,ls,m,a,b,c,x,y,z,fit))
