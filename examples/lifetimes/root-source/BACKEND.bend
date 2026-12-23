import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Sequence.bend as Q
import ./SourceMap.bend as N
import ./Wasm.bend as W
import ./Target.bend as Target

# One visit of the actual fill loop, up to its back edge.
def visit() -> W.Code:
  W.Step{W.Get{11n},W.Step{W.Get{7n},W.Step{W.Ge32{},W.Step{W.BrIf{1n},
  W.Step{W.Get{9n},W.Step{W.Get{11n},W.Step{W.Small32{2n},W.Step{W.Shl32{},W.Step{W.Add32{},W.Step{W.Set{12n},
  W.Step{W.Get{4n},W.Step{W.Set{13n},W.Step{W.Get{12n},W.Step{W.Small32{4n},
  W.Call{W.Groups{125n,23n},2n,Target.callee3069(),
  W.Step{W.Get{13n},W.Step{W.Store32{0n},W.Step{W.Get{11n},W.Step{W.True32{},W.Step{W.Add32{},W.Step{W.Set{11n},
  W.Step{W.Br{0n},W.End{}}}}}}}}}}}}}}}}}}}}}}}

def offset() -> Nat:
  72n

def frame(+n: Nat, +t: Nat, +saved: W.Locals) -> W.Locals:
  +k = S.shortfall(n,B.low(32n,t))
  +at = offset()
  W.SetAt{13n,W.Unknown{},W.SetAt{12n,W.Unknown{},W.SetAt{7n,W.Enlarge{W.FillBound{}},W.SetAt{9n,W.Enlarge{W.FillBase{at,4n}},W.SetAt{11n,W.Flag{False{}},
  W.SetAt{10n,W.Enlarge{W.NewEdge{at,n,k}},W.SetAt{9n,W.Enlarge{W.Edge{at,4n,n}},W.SetAt{8n,W.Enlarge{W.Arena{at}},
  W.SetAt{14n,W.Enlarge{W.MissingBytes{k,4n}},W.SetAt{7n,W.Enlarge{W.Missing{k}},
  W.SetAt{6n,W.Offset{t},W.SetAt{5n,W.Full32{n},W.SetAt{4n,W.AllOnes32{},saved}}}}}}}}}}}}}

def turn(+k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) ->
  {W.fill_turn(1n+k,visit(),11n,frame(n,t,saved),offset(),4n,m) == W.FillOne{S.Ones{32n}} : W.FillStep}:
  {==}

def filling(+k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) -> S.Value:
  W.fill_steps(k,visit(),11n,frame(n,t,saved),offset(),4n,m)

# Keep the stored cell opaque. Unfolding -1 would build 2^32 - 1.
def onward(+k: Nat, +cell: S.Cell, +step: W.FillStep, +later: S.Value,
           one: {step == W.FillOne{cell} : W.FillStep},
           rest: {later == S.table(S.repeated_cells(k,[cell])) : S.Value}) ->
  {W.fill_next(step,later) == S.table(S.repeated_cells(1n+k,[cell])) : S.Value}:
  %Equal.sym(W.FillStep,step,W.FillOne{cell},one) :
    {W.fill_next(_,later) == S.table(S.repeated_cells(1n+k,[cell])) : S.Value}
  %Equal.sym(S.Value,later,S.table(S.repeated_cells(k,[cell])),rest) :
    {W.fill_next(W.FillOne{cell},_) == S.table(S.repeated_cells(1n+k,[cell])) : S.Value}
    {==}

# Every visit stores the same cell in the element selected by the counter
# and no visit depends on a temporary left by its predecessor.
def fill(+k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat, +cell: S.Cell,
         +one: {W.FillOne{S.Ones{32n}} == W.FillOne{cell} : W.FillStep}) ->
  {filling(k,n,t,saved,m) == S.table(S.repeated_cells(k,[cell])) : S.Value}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      +j = j
      onward(j,cell,W.fill_turn(1n+j,visit(),11n,frame(n,t,saved),offset(),4n,m),filling(j,n,t,saved,m),
        Equal.trans(W.FillStep,W.fill_turn(1n+j,visit(),11n,frame(n,t,saved),offset(),4n,m),
          W.FillOne{S.Ones{32n}},W.FillOne{cell},turn(j,n,t,saved,m),one),
        fill(j,n,t,saved,m,cell,one))

# The space and memory checks, the loop and the new cursor start at the
# old length n and cover the same k elements.
def agreed(+n: Nat, +k: Nat, +added: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,k)),Bool.and(Nat.is_eq(n,n),Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,k)))),Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,added)))

def agrees(+n: Nat, +k: Nat) -> {agreed(n,k,k) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) : {Bool.and(Bool.and(Bool.and(_,Nat.is_eq(k,k)),Bool.and(_,Bool.and(_,Nat.is_eq(k,k)))),Bool.and(_,Nat.is_eq(k,k))) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(k,k),True{},Q.reflexive(k)) : {Bool.and(Bool.and(_,_),_) == True{} : Bool}
    {==}

def appended(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
             +t: Nat, +rows: S.Value) -> S.Value:
  +n = S.rows(xs)
  +size = B.low(32n,t)
  +added = W.table_rows(rows)
  +more = Nat.is_gt(size,n)
  S.choose(S.bit(more),S.choose(S.bit(more),S.choose(S.bit(W.has_table(rows)),
    S.choose(S.bit(agreed(n,S.shortfall(n,size),S.rows(added))),
      S.choose(S.bit(Nat.is_eq(size,Nat.add(n,S.rows(added)))),
        N.finish(S.join_rows(xs,added),i,v),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{})

def machine(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +rows: S.Value) -> S.Value:
  +t = S.sum(64n,i,1n)
  S.choose(S.bit(Bool.not(Cmp.is_le(Z.compare(S.rows(xs),i)))),N.finish(xs,i,v),
    S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},
      S.choose(S.bit(Z.high(32n,t)),S.Fault{},appended(xs,i,v,t,rows))))

def absent(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +t: Nat, +i: Nat, +v: Nat) ->
  {S.Fault{} == N.publish(N.grown(cells,xs,t,False{}),i,v) : S.Value}:
  {==}

# The byte count, cursor and length all describe the same new elements.
def counted(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +t: Nat,
            +size: Nat, +more: Bool, fits: {more == True{} : Bool} -> {Nat.add(S.rows(xs),S.shortfall(S.rows(xs),size)) == size : Nat},
            same: {size == t : Nat}) ->
  {S.choose(S.bit(more),S.choose(S.bit(more),
    S.choose(S.bit(agreed(S.rows(xs),S.shortfall(S.rows(xs),size),S.rows(S.repeated_cells(S.shortfall(S.rows(xs),size),cells)))),
      S.choose(S.bit(Nat.is_eq(size,Nat.add(S.rows(xs),S.rows(S.repeated_cells(S.shortfall(S.rows(xs),size),cells))))),
        N.finish(S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),size),cells)),i,v),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}) ==
   N.publish(N.grown(cells,xs,t,more),i,v) : S.Value}:
  match more:
    case False{}: absent(cells,xs,t,i,v)
    case True{}:
      +n = S.rows(xs)
      +k = S.shortfall(n,size)
      +ys = S.join_rows(xs,S.repeated_cells(k,cells))
      +goal = N.publish(N.grown(cells,xs,t,True{}),i,v)
      %Equal.sym(Nat,S.rows(S.repeated_cells(k,cells)),k,E.repeated(k,cells)) :
        {S.choose(S.bit(agreed(n,k,_)),S.choose(S.bit(Nat.is_eq(size,Nat.add(n,_))),N.finish(ys,i,v),S.Fault{}),S.Fault{}) == goal : S.Value}
      %Equal.sym(Bool,agreed(n,k,k),True{},agrees(n,k)) :
        {S.choose(S.bit(_),S.choose(S.bit(Nat.is_eq(size,Nat.add(n,k))),N.finish(ys,i,v),S.Fault{}),S.Fault{}) == goal : S.Value}
      %Equal.sym(Nat,Nat.add(n,k),size,fits({==})) :
        {S.choose(S.bit(Nat.is_eq(size,_)),N.finish(ys,i,v),S.Fault{}) == goal : S.Value}
      %Equal.sym(Bool,Nat.is_eq(size,size),True{},Q.reflexive(size)) :
        {S.choose(S.bit(_),N.finish(ys,i,v),S.Fault{}) == goal : S.Value}
      %same : {N.finish(ys,i,v) == N.publish(N.grown(cells,xs,_,True{}),i,v) : S.Value}
      %N.present(xs,ys) : {N.finish(ys,i,v) == N.publish(_,i,v) : S.Value}
        N.finished(ys,i,v)

def growth(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +t: Nat,
           +low: {Z.high(32n,t) == False{} : Bool}) ->
  {appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells))) ==
   N.publish(N.grown(cells,xs,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}:
  +n = S.rows(xs)
  +size = B.low(32n,t)
  +same : {size == t : Nat} = E.bits(32n,t,low)
  %same : {appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(n,size),cells))) ==
    N.publish(N.grown(cells,xs,t,Nat.is_lt(n,_)),i,v) : S.Value}
  %E.flipped(n,size) : {appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(n,size),cells))) ==
    N.publish(N.grown(cells,xs,t,_),i,v) : S.Value}
  counted(cells,xs,i,v,t,size,Nat.is_gt(size,n),
    more => E.filled(n,size,%E.flipped(n,size) : {_ == True{} : Bool} more),same)

def natural(t: Nat) -> {Nat.is_lt(t,0n) == False{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+n: {==}

def refused(+cells: List<&2,S.Cell>, +neg: Bool, +xs: List<&2,List<&2,Nat>>, +t: Nat, +i: Nat, +v: Nat) ->
  {S.choose(S.bit(neg),S.Fault{},S.Fault{}) == N.publish(N.grown(cells,xs,t,False{}),i,v) : S.Value}:
  match neg:
    case True{}: absent(cells,xs,t,i,v)
    case False{}: absent(cells,xs,t,i,v)

def limited(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +t: Nat,
            +neg: Bool, +big: Bool, low: {big == False{} : Bool} -> {Z.high(32n,t) == False{} : Bool},
            sign: {big == False{} : Bool} -> {neg == False{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_lt(Z.order(neg,False{},t,0n))),S.Fault{},S.choose(S.bit(big),S.Fault{},
    appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells))))) ==
   N.publish(N.grown(cells,xs,t,Bool.and(Bool.not(big),Nat.is_lt(S.rows(xs),t))),i,v) : S.Value}:
  match big:
    case True{}: refused(cells,Cmp.is_lt(Z.order(neg,False{},t,0n)),xs,t,i,v)
    case False{}:
      %Equal.sym(Bool,neg,False{},sign({==})) :
        {S.choose(S.bit(Cmp.is_lt(Z.order(_,False{},t,0n))),S.Fault{},
          appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)))) ==
         N.publish(N.grown(cells,xs,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}
      %Equal.sym(Bool,Nat.is_lt(t,0n),False{},natural(t)) :
        {S.choose(S.bit(_),S.Fault{},
          appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)))) ==
         N.publish(N.grown(cells,xs,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}
        growth(cells,xs,i,v,t,low({==}))

def arm(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +t: Nat, +past: Bool, +rows: S.Value,
        full: {rows == S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)) : S.Value}) ->
  {S.choose(S.bit(Bool.not(past)),N.finish(xs,i,v),
     S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},S.choose(S.bit(Z.high(32n,t)),S.Fault{},appended(xs,i,v,t,rows)))) ==
   N.publish(S.choose(S.bit(past),N.grown(cells,xs,t,S.enlarges(S.rows(xs),t)),N.record(xs)),i,v) : S.Value}:
  match past:
    case False{}: N.finished(xs,i,v)
    case True{}:
      %Equal.sym(S.Value,rows,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)),full) :
        {S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},S.choose(S.bit(Z.high(32n,t)),S.Fault{},appended(xs,i,v,t,_))) ==
         N.publish(N.grown(cells,xs,t,S.enlarges(S.rows(xs),t)),i,v) : S.Value}
        limited(cells,xs,i,v,t,Z.high(63n,t),Z.high(32n,t),low => low,low => E.above(31n,32n,t,low))

def loop(+xs: List<&2,List<&2,Nat>>, +i: Nat, +saved: W.Locals, +m: Nat) -> S.Value:
  +n = S.rows(xs)
  +t = S.sum(64n,i,1n)
  filling(S.shortfall(n,B.low(32n,t)),n,t,saved,m)

def branch(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +saved: W.Locals, +m: Nat) ->
  {machine(xs,i,v,loop(xs,i,saved,m)) == N.source(xs,i,v) : S.Value}:
  +n = S.rows(xs)
  +t = S.sum(64n,i,1n)
  arm([S.Ones{32n}],xs,i,v,t,Cmp.is_le(Z.compare(n,i)),loop(xs,i,saved,m),
    fill(S.shortfall(n,B.low(32n,t)),n,t,saved,m,S.Ones{32n},{==}))

def Target.execution(xs,wl,src,record,data,m):
  +xs = xs
  +wl = wl
  +src = src
  +record = record
  +data = data
  +m = m
  +i = S.bits64(wl)
  +at : W.Slot = W.Mutable{record,72n,W.Entry{72n,3n,W.Inline{W.Rows{data,4n,W.Growable{72n,W.Column{0n,0n,W.Dword{},W.Unknown{}}},xs}},W.Unknown{}}}
  +saved : W.Locals = W.SetAt{14n,W.Long{S.sum(64n,i,1n)},W.SetAt{3n,at,W.SetAt{3n,at,Target.inputs(xs,wl,src,record,data)}}}
  branch(xs,i,B.low(32n,S.bits64(src)),saved,m)
