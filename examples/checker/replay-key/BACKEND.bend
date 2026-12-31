import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./ListLinks.bend as Links
import ./RootMachine.bend as R
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def Rows() -> Data: List<&2,List<&2,Nat>>

# The actual fill loop resolves the destination before each write.
def visit() -> W.Code:
  W.Step{W.Get{10n},W.Step{W.Get{6n},W.Step{W.Ge32{},W.Step{W.BrIf{1n},
  W.Step{W.Get{8n},W.Step{W.Get{10n},W.Step{W.Small32{2n},W.Step{W.Shl32{},W.Step{W.Add32{},W.Step{W.Set{11n},
  W.Step{W.Get{3n},W.Step{W.Set{12n},W.Step{W.Get{11n},W.Step{W.Small32{4n},
  W.Call{W.Groups{125n,23n},2n,Target.callee3069(),
  W.Step{W.Get{12n},W.Step{W.Store32{0n},W.Step{W.Get{10n},W.Step{W.True32{},W.Step{W.Add32{},W.Step{W.Set{10n},
  W.Step{W.Br{0n},W.End{}}}}}}}}}}}}}}}}}}}}}}}

def frame(+n: Nat, +t: Nat, +saved: W.Locals) -> W.Locals:
  +k = S.shortfall(n,B.low(32n,t))
  W.SetAt{12n,W.Unknown{},W.SetAt{11n,W.Unknown{},W.SetAt{6n,W.Enlarge{W.FillBound{}},W.SetAt{8n,W.Enlarge{W.FillBase{64n,4n}},
  W.SetAt{10n,W.Flag{False{}},W.SetAt{9n,W.Enlarge{W.NewEdge{64n,n,k}},W.SetAt{8n,W.Enlarge{W.Edge{64n,4n,n}},
  W.SetAt{7n,W.Enlarge{W.Arena{64n}},W.SetAt{13n,W.Enlarge{W.MissingBytes{k,4n}},W.SetAt{6n,W.Enlarge{W.Missing{k}},
  W.SetAt{5n,W.Offset{t},W.SetAt{4n,W.Full32{n},W.SetAt{3n,W.AllOnes32{},saved}}}}}}}}}}}}}

def filling(+k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) -> S.Value:
  W.fill_steps(k,visit(),10n,frame(n,t,saved),64n,4n,m)

# No turn depends on a temporary left by the preceding one. Keep the
# cell abstract so that its signed -1 does not expand into a unary value.
def filled(+k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat, +cell: S.Cell,
           +one: {W.FillOne{S.Ones{32n}} == W.FillOne{cell} : W.FillStep}) ->
  {filling(k,n,t,saved,m) == S.table(S.repeated_cells(k,[cell])) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+j:
      +j = j
      R.onward(j,cell,W.fill_turn(1n+j,visit(),10n,frame(n,t,saved),64n,4n,m),
        filling(j,n,t,saved,m),one,filled(j,n,t,saved,m,cell,one))

def saved(+xs: Rows(), +node: Nat, +v: Nat, +r: Nat, +p: Nat, t: Nat) -> W.Locals:
  +field : W.Slot = W.Entry{64n,28n,W.Inline{W.Rows{p,4n,
    W.Growable{64n,W.Column{0n,0n,W.Dword{},W.Unknown{}}},xs}},W.Unknown{}}
  +table : W.Slot = W.Mutable{r,64n,field}
  W.SetAt{13n,W.Long{t},W.SetAt{2n,table,W.SetAt{2n,table,Target.inputs(xs,node,v,r,p)}}}

def record(xs: Rows()) -> S.Value:
  S.Good{L.record(xs)}

def finish(+xs: Rows(), +i: Nat, +v: Nat) -> S.Value:
  +order = Nat.cmp(i,S.rows(xs))
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),record(S.replaced(xs,i,0n,v)),S.Fault{}))

def publish(+owner: S.Value, +i: Nat, +v: Nat) -> S.Value:
  S.seq(owner,S.update(S.apply(~S.revise,S.member(owner,28n),
    S.Good{S.Pair{S.Word{i},S.Pair{S.Word{0n},S.Word{v}}}}),owner,28n))

def stored(+order: Cmp, +xs: Rows(), +ys: Rows()) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),record(ys),S.Fault{})) ==
   S.update(S.within(Cmp.is_lt(order),S.table(ys)),record(xs),28n) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def finished(+xs: Rows(), +i: Nat, +v: Nat) ->
  {finish(xs,i,v) == publish(record(xs),i,v) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(ys)),Links.edit(xs,i,0n,v)) :
    {finish(xs,i,v) == S.update(_,record(xs),28n) : S.Value}
  stored(Nat.cmp(i,S.rows(xs)),xs,ys)

def grown(+cells: List<&2,S.Cell>, +xs: Rows(), +t: Nat, ok: Bool) -> S.Value:
  S.update(S.within(ok,T.larger(cells,xs,t)),record(xs),28n)

def appended(+xs: Rows(), +i: Nat, +v: Nat, +t: Nat, +rows: S.Value) -> S.Value:
  +n = S.rows(xs)
  +size = B.low(32n,t)
  +added = W.table_rows(rows)
  +more = Nat.is_gt(size,n)
  S.choose(S.bit(more),S.choose(S.bit(more),S.choose(S.bit(W.has_table(rows)),
    S.choose(S.bit(R.agreed(n,S.shortfall(n,size),S.rows(added))),
      S.choose(S.bit(Nat.is_eq(size,Nat.add(n,S.rows(added)))),
        finish(S.join_rows(xs,added),i,v),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{})

def branch(+xs: Rows(), +i: Nat, +v: Nat, +t: Nat, +past: Bool, rows: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(past)),finish(xs,i,v),
    S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},
      S.choose(S.bit(Z.high(32n,t)),S.Fault{},appended(xs,i,v,t,rows))))

def source(+xs: Rows(), +i: Nat, +v: Nat, +t: Nat, +past: Bool) -> S.Value:
  publish(S.choose(S.bit(past),grown(T.minus(),xs,t,S.enlarges(S.rows(xs),t)),record(xs)),i,v)

def machine(+xs: Rows(), +node: Nat, +v: Nat, +r: Nat, +p: Nat, +m: Nat) ->
  {W.run_resizes(Target.code(),Target.inputs(xs,node,v,r,p),m) ==
   S.choose(S.bit(Cmp.is_ge(Z.compare(S.bits64(node),0n))),
     branch(xs,S.bits64(node),v,S.sum(64n,S.bits64(node),1n),Cmp.is_le(Z.compare(S.rows(xs),S.bits64(node))),
       filling(S.shortfall(S.rows(xs),B.low(32n,S.sum(64n,S.bits64(node),1n))),S.rows(xs),
         S.sum(64n,S.bits64(node),1n),saved(xs,node,v,r,p,S.sum(64n,S.bits64(node),1n)),m)),record(xs)) : S.Value}:
  {==}

def translated(+xs: Rows(), +node: Nat, +v: Nat, +m: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(Z.compare(S.bits64(node),0n))),record(xs),
    source(xs,S.bits64(node),v,S.sum(64n,S.bits64(node),1n),Cmp.is_le(Z.compare(S.rows(xs),S.bits64(node))))) ==
   G.eval(C.tree(),C.inputs(xs,node,v),S.Modulo{m}) : S.Value}:
  {==}

# A reservation, the fill counter and the reported array length must all
# describe the same rows. The no-growth case of this branch is a fault.
def counted(+cells: List<&2,S.Cell>, +xs: Rows(), +i: Nat, +v: Nat, +t: Nat, +size: Nat, +more: Bool,
            fits: {more == True{} : Bool} -> {Nat.add(S.rows(xs),S.shortfall(S.rows(xs),size)) == size : Nat},
            same: {size == t : Nat}) ->
  {S.choose(S.bit(more),S.choose(S.bit(more),
    S.choose(S.bit(R.agreed(S.rows(xs),S.shortfall(S.rows(xs),size),S.rows(S.repeated_cells(S.shortfall(S.rows(xs),size),cells)))),
      S.choose(S.bit(Nat.is_eq(size,Nat.add(S.rows(xs),S.rows(S.repeated_cells(S.shortfall(S.rows(xs),size),cells))))),
        finish(S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),size),cells)),i,v),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}) ==
   publish(grown(cells,xs,t,more),i,v) : S.Value}:
  match more:
    case False{}: {==}
    case True{}:
      +n = S.rows(xs)
      +k = S.shortfall(n,size)
      +ys = S.join_rows(xs,S.repeated_cells(k,cells))
      +goal = publish(grown(cells,xs,t,True{}),i,v)
      %Equal.sym(Nat,S.rows(S.repeated_cells(k,cells)),k,E.repeated(k,cells)) :
        {S.choose(S.bit(R.agreed(n,k,_)),S.choose(S.bit(Nat.is_eq(size,Nat.add(n,_))),finish(ys,i,v),S.Fault{}),S.Fault{}) == goal : S.Value}
      %Equal.sym(Bool,R.agreed(n,k,k),True{},R.agrees(n,k)) :
        {S.choose(S.bit(_),S.choose(S.bit(Nat.is_eq(size,Nat.add(n,k))),finish(ys,i,v),S.Fault{}),S.Fault{}) == goal : S.Value}
      %Equal.sym(Nat,Nat.add(n,k),size,fits({==})) :
        {S.choose(S.bit(Nat.is_eq(size,_)),finish(ys,i,v),S.Fault{}) == goal : S.Value}
      %Equal.sym(Bool,Nat.is_eq(size,size),True{},Q.reflexive(size)) :
        {S.choose(S.bit(_),finish(ys,i,v),S.Fault{}) == goal : S.Value}
      %same : {finish(ys,i,v) == publish(grown(cells,xs,_,True{}),i,v) : S.Value}
      finished(ys,i,v)

def growth(+cells: List<&2,S.Cell>, +xs: Rows(), +i: Nat, +v: Nat, +t: Nat,
           +low: {Z.high(32n,t) == False{} : Bool}) ->
  {appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells))) ==
   publish(grown(cells,xs,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}:
  +n = S.rows(xs)
  +size = B.low(32n,t)
  +same : {size == t : Nat} = E.bits(32n,t,low)
  %same : {appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(n,size),cells))) ==
    publish(grown(cells,xs,t,Nat.is_lt(n,_)),i,v) : S.Value}
  %E.flipped(n,size) : {appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(n,size),cells))) ==
    publish(grown(cells,xs,t,_),i,v) : S.Value}
  counted(cells,xs,i,v,t,size,Nat.is_gt(size,n),
    more => E.filled(n,size,%E.flipped(n,size) : {_ == True{} : Bool} more),same)

def refused(neg: Bool) ->
  {S.choose(S.bit(neg),S.Fault{},S.Fault{}) == S.Fault{} : S.Value}:
  match neg:
    case True{}: {==}
    case False{}: {==}

# The code checks for a negative length and then for a value above
# UINT32_MAX. The source checks that the whole length fits in 32 bits.
def limited(+cells: List<&2,S.Cell>, +xs: Rows(), +i: Nat, +v: Nat, +t: Nat,
            +neg: Bool, +big: Bool, low: {big == False{} : Bool} -> {Z.high(32n,t) == False{} : Bool},
            sign: {big == False{} : Bool} -> {neg == False{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_lt(Z.order(neg,False{},t,0n))),S.Fault{},S.choose(S.bit(big),S.Fault{},
    appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells))))) ==
   publish(grown(cells,xs,t,Bool.and(Bool.not(big),Nat.is_lt(S.rows(xs),t))),i,v) : S.Value}:
  match big:
    case True{}: refused(Cmp.is_lt(Z.order(neg,False{},t,0n)))
    case False{}:
      %Equal.sym(Bool,neg,False{},sign({==})) :
        {S.choose(S.bit(Cmp.is_lt(Z.order(_,False{},t,0n))),S.Fault{},
          appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)))) ==
         publish(grown(cells,xs,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}
      %Equal.sym(Bool,Nat.is_lt(t,0n),False{},R.natural(t)) :
        {S.choose(S.bit(_),S.Fault{},
          appended(xs,i,v,t,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),cells)))) ==
         publish(grown(cells,xs,t,Nat.is_lt(S.rows(xs),t)),i,v) : S.Value}
      growth(cells,xs,i,v,t,low({==}))

def taken(+xs: Rows(), +i: Nat, +v: Nat, +t: Nat, +past: Bool, +rows: S.Value,
          full: {rows == S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),T.minus())) : S.Value}) ->
  {branch(xs,i,v,t,past,rows) == source(xs,i,v,t,past) : S.Value}:
  match past:
    case False{}: finished(xs,i,v)
    case True{}:
      %Equal.sym(S.Value,rows,S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),T.minus())),full) :
        {branch(xs,i,v,t,True{},_) == source(xs,i,v,t,True{}) : S.Value}
      limited(T.minus(),xs,i,v,t,Z.high(63n,t),Z.high(32n,t),low => low,low => E.above(31n,32n,t,low))

def selected(+xs: Rows(), +i: Nat, +v: Nat, +t: Nat, +past: Bool, +rows: S.Value, order: Cmp,
             full: {rows == S.table(S.repeated_cells(S.shortfall(S.rows(xs),B.low(32n,t)),T.minus())) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),branch(xs,i,v,t,past,rows),record(xs)) ==
   S.choose(S.bit(Cmp.is_lt(order)),record(xs),source(xs,i,v,t,past)) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: taken(xs,i,v,t,past,rows,full)
    case GT{}: taken(xs,i,v,t,past,rows,full)

def Target.execution(xs,node,v,r,p,m):
  +xs = xs
  +node = node
  +v = v
  +r = r
  +p = p
  +m = m
  +n = S.rows(xs)
  +i = S.bits64(node)
  +t = S.sum(64n,i,1n)
  +past = Cmp.is_le(Z.compare(n,i))
  +order = Z.compare(i,0n)
  +ls = saved(xs,node,v,r,p,t)
  +k = S.shortfall(n,B.low(32n,t))
  +rows = filling(k,n,t,ls,m)
  +a = S.choose(S.bit(Cmp.is_ge(order)),branch(xs,i,v,t,past,rows),record(xs))
  +b = S.choose(S.bit(Cmp.is_lt(order)),record(xs),source(xs,i,v,t,past))
  +run = W.run_resizes(Target.code(),Target.inputs(xs,node,v,r,p),m)
  +eval = G.eval(C.tree(),C.inputs(xs,node,v),S.Modulo{m})
  Equal.trans(S.Value,run,b,eval,
    Equal.trans(S.Value,run,a,b,machine(xs,node,v,r,p,m),
      selected(xs,i,v,t,past,rows,order,filled(k,n,t,ls,m,S.Ones{32n},{==}))),
    translated(xs,node,v,m))
