import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Sequence.bend as Q
import ./RootTables.bend as N
import ./Wasm.bend as W

# Execution of the complete check_root_index body, shared with every
# caller that passes its receiver on. The address resolver of the runtime
# is part of the quoted code.
def resolver() -> W.Code:
  W.Block{W.Loop{W.Step{W.ReadAliases{},
    W.Step{W.Set{2n},
    W.Loop{W.Step{W.Get{2n},
    W.Step{W.Eqz32{},
    W.Step{W.BrIf{2n},
    W.Step{W.Get{2n},
    W.Step{W.Load32{12n},
    W.IfVoid{W.Step{W.Get{2n},
    W.Step{W.Load32{4n},
    W.Step{W.Set{3n},
    W.Step{W.Get{0n},
    W.Step{W.Get{3n},
    W.Step{W.Ge32{},
    W.Step{W.Get{0n},
    W.Step{W.Extend32{},
    W.Step{W.Get{1n},
    W.Step{W.Extend32{},
    W.Step{W.Add64{},
    W.Step{W.Get{3n},
    W.Step{W.Extend32{},
    W.Step{W.Get{2n},
    W.Step{W.Load32{12n},
    W.Step{W.Extend32{},
    W.Step{W.Add64{},
    W.Step{W.Le64{},
    W.Step{W.And32{},
    W.IfVoid{W.Step{W.Get{2n},
    W.Step{W.Load32{8n},
    W.Step{W.Get{0n},
    W.Step{W.Get{3n},
    W.Step{W.Sub32{},
    W.Step{W.Add32{},
    W.Step{W.Set{0n},
    W.Step{W.Br{3n},
    W.End{}}}}}}}}},
    W.End{}}}}}}}}}}}}}}}}}}}}},
    W.Step{W.Get{2n},
    W.Step{W.Load32{0n},
    W.Step{W.Set{2n},
    W.Step{W.Br{0n},
    W.End{}}}}}}}}}}},
    W.End{}}}},
    W.End{}},
    W.Step{W.Get{0n},
    W.End{}}}

# One visit of the actual fill loop, up to its back edge.
def visit() -> W.Code:
  W.Step{W.Get{11n},W.Step{W.Get{7n},W.Step{W.Ge32{},W.Step{W.BrIf{1n},
  W.Step{W.Get{9n},W.Step{W.Get{11n},W.Step{W.Small32{2n},W.Step{W.Shl32{},W.Step{W.Add32{},W.Step{W.Set{12n},
  W.Step{W.Get{4n},W.Step{W.Set{13n},W.Step{W.Get{12n},W.Step{W.Small32{4n},
  W.Call{W.Groups{125n,23n},2n,resolver(),
  W.Step{W.Get{13n},W.Step{W.Store32{0n},W.Step{W.Get{11n},W.Step{W.True32{},W.Step{W.Add32{},W.Step{W.Set{11n},
  W.Step{W.Br{0n},W.End{}}}}}}}}}}}}}}}}}}}}}}}

def offset(side: Bool) -> Nat:
  match side:
    case True{}: 164n
    case False{}: 188n

def scratch(side: Bool) -> Nat:
  match side:
    case True{}: 14n
    case False{}: 15n

def frame(+side: Bool, +n: Nat, +t: Nat, +saved: W.Locals) -> W.Locals:
  +k = S.shortfall(n,B.low(32n,t))
  +at = offset(side)
  W.SetAt{13n,W.Unknown{},W.SetAt{12n,W.Unknown{},W.SetAt{7n,W.Enlarge{W.FillBound{}},W.SetAt{9n,W.Enlarge{W.FillBase{at,4n}},W.SetAt{11n,W.Flag{False{}},
  W.SetAt{10n,W.Enlarge{W.NewEdge{at,n,k}},W.SetAt{9n,W.Enlarge{W.Edge{at,4n,n}},W.SetAt{8n,W.Enlarge{W.Arena{at}},
  W.SetAt{scratch(side),W.Enlarge{W.MissingBytes{k,4n}},W.SetAt{7n,W.Enlarge{W.Missing{k}},
  W.SetAt{6n,W.Offset{t},W.SetAt{5n,W.Full32{n},W.SetAt{4n,W.AllOnes32{},saved}}}}}}}}}}}}}

def turn(+k: Nat, +side: Bool, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) ->
  {W.fill_turn(1n+k,visit(),11n,frame(side,n,t,saved),offset(side),4n,m) == W.FillOne{S.Ones{32n}} : W.FillStep}:
  match side:
    case True{}: {==}
    case False{}: {==}

def filling(+k: Nat, +side: Bool, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) -> S.Value:
  W.fill_steps(k,visit(),11n,frame(side,n,t,saved),offset(side),4n,m)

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
def fill(+k: Nat, +side: Bool, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat, +cell: S.Cell,
         +one: {W.FillOne{S.Ones{32n}} == W.FillOne{cell} : W.FillStep}) ->
  {filling(k,side,n,t,saved,m) == S.table(S.repeated_cells(k,[cell])) : S.Value}:
  match k:
    case 0n:
      match side:
        case True{}: {==}
        case False{}: {==}
    case 1n+j:
      +j = j
      onward(j,cell,W.fill_turn(1n+j,visit(),11n,frame(side,n,t,saved),offset(side),4n,m),filling(j,side,n,t,saved,m),
        Equal.trans(W.FillStep,W.fill_turn(1n+j,visit(),11n,frame(side,n,t,saved),offset(side),4n,m),
          W.FillOne{S.Ones{32n}},W.FillOne{cell},turn(j,side,n,t,saved,m),one),
        fill(j,side,n,t,saved,m,cell,one))

# The space and memory checks, the loop and the new cursor start at the
# old length n and cover the same k elements.
def agreed(+n: Nat, +k: Nat, +added: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,k)),Bool.and(Nat.is_eq(n,n),Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,k)))),Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,added)))

def agrees(+n: Nat, +k: Nat) -> {agreed(n,k,k) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) : {Bool.and(Bool.and(Bool.and(_,Nat.is_eq(k,k)),Bool.and(_,Bool.and(_,Nat.is_eq(k,k)))),Bool.and(_,Nat.is_eq(k,k))) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(k,k),True{},Q.reflexive(k)) : {Bool.and(Bool.and(_,_),_) == True{} : Bool}
    {==}

def appended(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
             +t: Nat, +rows: S.Value) -> S.Value:
  +n = S.rows(xs)
  +size = B.low(32n,t)
  +added = W.table_rows(rows)
  +more = Nat.is_gt(size,n)
  S.choose(S.bit(more),S.choose(S.bit(more),S.choose(S.bit(W.has_table(rows)),
    S.choose(S.bit(agreed(n,S.shortfall(n,size),S.rows(added))),
      S.choose(S.bit(Nat.is_eq(size,Nat.add(n,S.rows(added)))),
        N.finish(side,S.join_rows(xs,added),other,i,v),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{})

def machine(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +rows: S.Value) -> S.Value:
  +t = S.sum(64n,i,1n)
  S.choose(S.bit(Bool.not(Cmp.is_le(Z.compare(S.rows(xs),i)))),N.finish(side,xs,other,i,v),
    S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},
      S.choose(S.bit(Z.high(32n,t)),S.Fault{},appended(side,xs,other,i,v,t,rows))))

def absent(+cells: List<&2,S.Cell>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +t: Nat, +i: Nat, +v: Nat) ->
  {S.Fault{} == N.publish(side,N.grown(cells,side,xs,other,t,False{}),i,v) : S.Value}:
  match side:
    case True{}: {==}
    case False{}: {==}

# The byte count, cursor and length all describe the same new elements.
def counted(+cells: List<&2,S.Cell>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +t: Nat,
            +size: Nat, +more: Bool, fits: {more == True{} : Bool} -> {Nat.add(S.rows(xs),S.shortfall(S.rows(xs),size)) == size : Nat},
            same: {size == t : Nat}) ->
  {S.choose(S.bit(more),S.choose(S.bit(more),
    S.choose(S.bit(agreed(S.rows(xs),S.shortfall(S.rows(xs),size),S.rows(S.repeated_cells(S.shortfall(S.rows(xs),size),cells)))),
      S.choose(S.bit(Nat.is_eq(size,Nat.add(S.rows(xs),S.rows(S.repeated_cells(S.shortfall(S.rows(xs),size),cells))))),
        N.finish(side,S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),size),cells)),other,i,v),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}) ==
   N.publish(side,N.grown(cells,side,xs,other,t,more),i,v) : S.Value}:
  match more:
    case False{}: absent(cells,side,xs,other,t,i,v)
    case True{}:
      +n = S.rows(xs)
      +k = S.shortfall(n,size)
      +ys = S.join_rows(xs,S.repeated_cells(k,cells))
      +goal = N.publish(side,N.grown(cells,side,xs,other,t,True{}),i,v)
      %Equal.sym(Nat,S.rows(S.repeated_cells(k,cells)),k,E.repeated(k,cells)) :
        {S.choose(S.bit(agreed(n,k,_)),S.choose(S.bit(Nat.is_eq(size,Nat.add(n,_))),N.finish(side,ys,other,i,v),S.Fault{}),S.Fault{}) == goal : S.Value}
      %Equal.sym(Bool,agreed(n,k,k),True{},agrees(n,k)) :
        {S.choose(S.bit(_),S.choose(S.bit(Nat.is_eq(size,Nat.add(n,k))),N.finish(side,ys,other,i,v),S.Fault{}),S.Fault{}) == goal : S.Value}
      %Equal.sym(Nat,Nat.add(n,k),size,fits({==})) :
        {S.choose(S.bit(Nat.is_eq(size,_)),N.finish(side,ys,other,i,v),S.Fault{}) == goal : S.Value}
      %Equal.sym(Bool,Nat.is_eq(size,size),True{},Q.reflexive(size)) :
        {S.choose(S.bit(_),N.finish(side,ys,other,i,v),S.Fault{}) == goal : S.Value}
      %same : {N.finish(side,ys,other,i,v) == N.publish(side,N.grown(cells,side,xs,other,_,True{}),i,v) : S.Value}
      %N.present(side,xs,ys,other) : {N.finish(side,ys,other,i,v) == N.publish(side,_,i,v) : S.Value}
        N.finished(side,ys,other,i,v)

def growth(+cells: List<&2,S.Cell>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +t: Nat,
           +low: {Z.high(32n,t) == False{} : Bool}) ->
  {appended(side,xs,other,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells))) ==
   N.publish(side,N.grown(cells,side,xs,other,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}:
  +n = S.rows(xs)
  +size = B.low(32n,t)
  +same : {size == t : Nat} = E.bits(32n,t,low)
  %same : {appended(side,xs,other,i,v,t,S.table(S.repeated_cells(S.shortfall(n,size),cells))) ==
    N.publish(side,N.grown(cells,side,xs,other,t,Nat.is_lt(n,_)),i,v) : S.Value}
  %E.flipped(n,size) : {appended(side,xs,other,i,v,t,S.table(S.repeated_cells(S.shortfall(n,size),cells))) ==
    N.publish(side,N.grown(cells,side,xs,other,t,_),i,v) : S.Value}
  counted(cells,side,xs,other,i,v,t,size,Nat.is_gt(size,n),
    more => E.filled(n,size,%E.flipped(n,size) : {_ == True{} : Bool} more),same)

def natural(t: Nat) -> {Nat.is_lt(t,0n) == False{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+n: {==}

def refused(+cells: List<&2,S.Cell>, +neg: Bool, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +t: Nat, +i: Nat, +v: Nat) ->
  {S.choose(S.bit(neg),S.Fault{},S.Fault{}) == N.publish(side,N.grown(cells,side,xs,other,t,False{}),i,v) : S.Value}:
  match neg:
    case True{}: absent(cells,side,xs,other,t,i,v)
    case False{}: absent(cells,side,xs,other,t,i,v)

def limited(+cells: List<&2,S.Cell>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +t: Nat,
            +neg: Bool, +big: Bool, low: {big == False{} : Bool} -> {Z.high(32n,t) == False{} : Bool},
            sign: {big == False{} : Bool} -> {neg == False{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_lt(Z.order(neg,False{},t,0n))),S.Fault{},S.choose(S.bit(big),S.Fault{},
    appended(side,xs,other,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells))))) ==
   N.publish(side,N.grown(cells,side,xs,other,t,Bool.and(Bool.not(big),Nat.is_lt(S.rows(xs),t))),i,v) : S.Value}:
  match big:
    case True{}: refused(cells,Cmp.is_lt(Z.order(neg,False{},t,0n)),side,xs,other,t,i,v)
    case False{}:
      %Equal.sym(Bool,neg,False{},sign({==})) :
        {S.choose(S.bit(Cmp.is_lt(Z.order(_,False{},t,0n))),S.Fault{},
          appended(side,xs,other,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)))) ==
         N.publish(side,N.grown(cells,side,xs,other,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}
      %Equal.sym(Bool,Nat.is_lt(t,0n),False{},natural(t)) :
        {S.choose(S.bit(_),S.Fault{},
          appended(side,xs,other,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)))) ==
         N.publish(side,N.grown(cells,side,xs,other,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}
        growth(cells,side,xs,other,i,v,t,low({==}))

def arm(+cells: List<&2,S.Cell>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +t: Nat, +past: Bool, +rows: S.Value,
        full: {rows == S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)) : S.Value}) ->
  {S.choose(S.bit(Bool.not(past)),N.finish(side,xs,other,i,v),
     S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},S.choose(S.bit(Z.high(32n,t)),S.Fault{},appended(side,xs,other,i,v,t,rows)))) ==
   N.publish(side,S.choose(S.bit(past),N.grown(cells,side,xs,other,t,S.enlarges(S.rows(xs),t)),N.record(side,xs,other)),i,v) : S.Value}:
  match past:
    case False{}: N.finished(side,xs,other,i,v)
    case True{}:
      %Equal.sym(S.Value,rows,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)),full) :
        {S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},S.choose(S.bit(Z.high(32n,t)),S.Fault{},appended(side,xs,other,i,v,t,_))) ==
         N.publish(side,N.grown(cells,side,xs,other,t,S.enlarges(S.rows(xs),t)),i,v) : S.Value}
        limited(cells,side,xs,other,i,v,t,Z.high(63n,t),Z.high(32n,t),low => low,low => E.above(31n,32n,t,low))

def loop(+side: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +saved: W.Locals, +m: Nat) -> S.Value:
  +n = S.rows(xs)
  +t = S.sum(64n,i,1n)
  filling(S.shortfall(n,B.low(32n,t)),side,n,t,saved,m)

def branch(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +saved: W.Locals, +m: Nat) ->
  {machine(side,xs,other,i,v,loop(side,xs,i,saved,m)) == N.source(side,xs,other,i,v) : S.Value}:
  +n = S.rows(xs)
  +t = S.sum(64n,i,1n)
  arm([S.Ones{32n}],side,xs,other,i,v,t,Cmp.is_le(Z.compare(n,i)),loop(side,xs,i,saved,m),
    fill(S.shortfall(n,B.low(32n,t)),side,n,t,saved,m,S.Ones{32n},{==}))

def dispatch(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
             +nodes: W.Locals, +symbols: W.Locals, +m: Nat, +sign: Cmp) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),
     machine(False{},ys,xs,j,v,loop(False{},ys,j,symbols,m)),
     machine(True{},xs,ys,i,v,loop(True{},xs,i,nodes,m))) ==
   S.choose(S.bit(Cmp.is_ge(sign)),N.source(True{},xs,ys,i,v),N.source(False{},ys,xs,j,v)) : S.Value}:
  match sign:
    case LT{}: branch(False{},ys,xs,j,v,symbols,m)
    case EQ{}: branch(True{},xs,ys,i,v,nodes,m)
    case GT{}: branch(True{},xs,ys,i,v,nodes,m)
