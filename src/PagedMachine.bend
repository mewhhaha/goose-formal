import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./PagedMap.bend as P
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Wasm.bend as W

# The optimized body of life_paged_set after inlining, for either map.
# Its fill loop is the only unbounded part. The remaining code reduces to
# machine below, whose tests appear in the order of the instructions.
def resolver() -> W.Code:
  W.Block{W.Loop{W.Step{W.ReadAliases{}, W.Step{W.Set{2n}, W.Loop{W.Step{W.Get{2n}, W.Step{W.Eqz32{},
  W.Step{W.BrIf{2n}, W.Step{W.Get{2n}, W.Step{W.Load32{12n}, W.IfVoid{W.Step{W.Get{2n}, W.Step{W.Load32{4n},
  W.Step{W.Set{3n}, W.Step{W.Get{0n}, W.Step{W.Get{3n}, W.Step{W.Ge32{}, W.Step{W.Get{0n}, W.Step{W.Extend32{},
  W.Step{W.Get{1n}, W.Step{W.Extend32{}, W.Step{W.Add64{}, W.Step{W.Get{3n}, W.Step{W.Extend32{}, W.Step{W.Get{2n},
  W.Step{W.Load32{12n}, W.Step{W.Extend32{}, W.Step{W.Add64{}, W.Step{W.Le64{}, W.Step{W.And32{},
  W.IfVoid{W.Step{W.Get{2n}, W.Step{W.Load32{8n}, W.Step{W.Get{0n}, W.Step{W.Get{3n}, W.Step{W.Sub32{},
  W.Step{W.Add32{}, W.Step{W.Set{0n}, W.Step{W.Br{3n}, W.End{}}}}}}}}}, W.End{}}}}}}}}}}}}}}}}}}}}}, W.Step{W.Get{2n},
  W.Step{W.Load32{0n}, W.Step{W.Set{2n}, W.Step{W.Br{0n}, W.End{}}}}}}}}}}}, W.End{}}}}, W.End{}}, W.Step{W.Get{0n},
  W.End{}}}

def visit() -> W.Code:
  W.Step{W.Get{12n}, W.Step{W.Get{8n}, W.Step{W.Ge32{}, W.Step{W.BrIf{1n}, W.Step{W.Get{10n}, W.Step{W.Get{12n},
  W.Step{W.Small32{2n}, W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Set{13n}, W.Step{W.Get{5n}, W.Step{W.Set{14n},
  W.Step{W.Get{13n}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, resolver(), W.Step{W.Get{14n},
  W.Step{W.Store32{0n}, W.Step{W.Get{12n}, W.Step{W.True32{}, W.Step{W.Add32{}, W.Step{W.Set{12n}, W.Step{W.Br{0n},
  W.End{}}}}}}}}}}}}}}}}}}}}}}}

def header(side: Bool) -> Nat:
  match side:
    case True{}: 48n
    case False{}: 120n

def frame(+at: Nat, +n: Nat, +t: Nat, +saved: W.Locals) -> W.Locals:
  +k = S.shortfall(n,B.low(32n,t))
  W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{8n,W.Enlarge{W.FillBound{}},W.SetAt{10n,W.Enlarge{W.FillBase{at,4n}},W.SetAt{12n,W.Flag{False{}},
  W.SetAt{11n,W.Enlarge{W.NewEdge{at,n,k}},W.SetAt{10n,W.Enlarge{W.Edge{at,4n,n}},W.SetAt{9n,W.Enlarge{W.Arena{at}},
  W.SetAt{17n,W.Enlarge{W.MissingBytes{k,4n}},W.SetAt{8n,W.Enlarge{W.Missing{k}},
  W.SetAt{7n,W.Offset{t},W.SetAt{6n,W.Full32{n},W.SetAt{5n,W.AllOnes32{},saved}}}}}}}}}}}}}

def turn(+side: Bool, +k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) ->
  {W.fill_turn(1n+k,visit(),12n,frame(header(side),n,t,saved),header(side),4n,m) == W.FillOne{S.Ones{32n}} : W.FillStep}:
  match side:
    case True{}: {==}
    case False{}: {==}

def filling(+side: Bool, +k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat) -> S.Value:
  W.fill_steps(k,visit(),12n,frame(header(side),n,t,saved),header(side),4n,m)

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

def fill(+side: Bool, +k: Nat, +n: Nat, +t: Nat, +saved: W.Locals, +m: Nat, +cell: S.Cell,
         +one: {W.FillOne{S.Ones{32n}} == W.FillOne{cell} : W.FillStep}) ->
  {filling(side,k,n,t,saved,m) == S.table(S.repeated_cells(k,[cell])) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+j:
      +j = j
      onward(j,cell,W.fill_turn(1n+j,visit(),12n,frame(header(side),n,t,saved),header(side),4n,m),filling(side,j,n,t,saved,m),
        Equal.trans(W.FillStep,W.fill_turn(1n+j,visit(),12n,frame(header(side),n,t,saved),header(side),4n,m),
          W.FillOne{S.Ones{32n}},W.FillOne{cell},turn(side,j,n,t,saved,m),one),
        fill(side,j,n,t,saved,m,cell,one))

# The space and memory checks, the loop and the new cursor start at the
# old length n and cover the same k elements.
def agreed(+n: Nat, +k: Nat, +added: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,k)),Bool.and(Nat.is_eq(n,n),Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,k)))),Bool.and(Nat.is_eq(n,n),Nat.is_eq(k,added)))

def agrees(+n: Nat, +k: Nat) -> {agreed(n,k,k) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) : {Bool.and(Bool.and(Bool.and(_,Nat.is_eq(k,k)),Bool.and(_,Bool.and(_,Nat.is_eq(k,k)))),Bool.and(_,Nat.is_eq(k,k))) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(k,k),True{},Q.reflexive(k)) : {Bool.and(Bool.and(_,_),_) == True{} : Bool}
    {==}

# Every check on the way to the new length either stops or agrees with
# the single source test. done is the result after a valid enlargement.
def checks(+n: Nat, +size: Nat, +tagged: Bool, +added: Nat, +done: S.Value) -> S.Value:
  +more = Nat.is_gt(size,n)
  S.choose(S.bit(more),S.choose(S.bit(more),S.choose(S.bit(tagged),
    S.choose(S.bit(agreed(n,S.shortfall(n,size),added)),
      S.choose(S.bit(Nat.is_eq(size,Nat.add(n,added))),done,S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{})

def guarded(+n: Nat, +t: Nat, +tagged: Bool, +added: Nat, +done: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},
    S.choose(S.bit(Z.high(32n,t)),S.Fault{},checks(n,B.low(32n,t),tagged,added,done)))

def counted(+n: Nat, +size: Nat, +done: S.Value, +more: Bool,
            fits: {more == True{} : Bool} -> {Nat.add(n,S.shortfall(n,size)) == size : Nat}) ->
  {S.choose(S.bit(more),S.choose(S.bit(more),
    S.choose(S.bit(agreed(n,S.shortfall(n,size),S.shortfall(n,size))),
      S.choose(S.bit(Nat.is_eq(size,Nat.add(n,S.shortfall(n,size)))),done,S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}) ==
   S.choose(S.bit(more),done,S.Fault{}) : S.Value}:
  match more:
    case False{}: {==}
    case True{}:
      +k = S.shortfall(n,size)
      %Equal.sym(Bool,agreed(n,k,k),True{},agrees(n,k)) :
        {S.choose(S.bit(_),S.choose(S.bit(Nat.is_eq(size,Nat.add(n,k))),done,S.Fault{}),S.Fault{}) == done : S.Value}
      %Equal.sym(Nat,Nat.add(n,k),size,fits({==})) : {S.choose(S.bit(Nat.is_eq(size,_)),done,S.Fault{}) == done : S.Value}
      %Equal.sym(Bool,Nat.is_eq(size,size),True{},Q.reflexive(size)) : {S.choose(S.bit(_),done,S.Fault{}) == done : S.Value}
        {==}

def growth(+n: Nat, +t: Nat, +done: S.Value, +low: {Z.high(32n,t) == False{} : Bool}) ->
  {checks(n,B.low(32n,t),True{},S.shortfall(n,B.low(32n,t)),done) == S.choose(S.bit(Nat.is_lt(n,t)),done,S.Fault{}) : S.Value}:
  +size = B.low(32n,t)
  %E.bits(32n,t,low) : {checks(n,size,True{},S.shortfall(n,size),done) == S.choose(S.bit(Nat.is_lt(n,_)),done,S.Fault{}) : S.Value}
  %E.flipped(n,size) : {checks(n,size,True{},S.shortfall(n,size),done) == S.choose(S.bit(_),done,S.Fault{}) : S.Value}
  counted(n,size,done,Nat.is_gt(size,n),
    more => E.filled(n,size,%E.flipped(n,size) : {_ == True{} : Bool} more))

def natural(t: Nat) -> {Nat.is_lt(t,0n) == False{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+n: {==}

def refused(+neg: Bool) -> {S.choose(S.bit(neg),S.Fault{},S.Fault{}) == S.Fault{} : S.Value}:
  match neg:
    case True{}: {==}
    case False{}: {==}

def limited(+n: Nat, +t: Nat, +done: S.Value, +neg: Bool, +big: Bool,
            low: {big == False{} : Bool} -> {Z.high(32n,t) == False{} : Bool},
            sign: {big == False{} : Bool} -> {neg == False{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_lt(Z.order(neg,False{},t,0n))),S.Fault{},S.choose(S.bit(big),S.Fault{},
    checks(n,B.low(32n,t),True{},S.shortfall(n,B.low(32n,t)),done))) ==
   S.choose(S.bit(Bool.and(Bool.not(big),Nat.is_lt(n,t))),done,S.Fault{}) : S.Value}:
  match big:
    case True{}: refused(Cmp.is_lt(Z.order(neg,False{},t,0n)))
    case False{}:
      +body = checks(n,B.low(32n,t),True{},S.shortfall(n,B.low(32n,t)),done)
      +goal = S.choose(S.bit(Nat.is_lt(n,t)),done,S.Fault{})
      %Equal.sym(Bool,neg,False{},sign({==})) :
        {S.choose(S.bit(Cmp.is_lt(Z.order(_,False{},t,0n))),S.Fault{},body) == goal : S.Value}
      %Equal.sym(Bool,Nat.is_lt(t,0n),False{},natural(t)) : {S.choose(S.bit(_),S.Fault{},body) == goal : S.Value}
        growth(n,t,done,low({==}))

def enlarged(+n: Nat, +t: Nat, +done: S.Value) ->
  {guarded(n,t,True{},S.shortfall(n,B.low(32n,t)),done) == S.choose(S.bit(S.enlarges(n,t)),done,S.Fault{}) : S.Value}:
  limited(n,t,done,Z.high(63n,t),Z.high(32n,t),low => low,low => E.above(31n,32n,t,low))

# The whole body with the rows written by the fill loop left open.
def fresh(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +rows: S.Value) -> S.Value:
  +n = S.rows(ys)
  guarded(n,S.sum(64n,n,1024n),W.has_table(rows),S.rows(W.table_rows(rows)),
    P.finish(side,S.replaced(xs,b,0n,B.low(32n,n)),S.join_rows(ys,W.table_rows(rows)),S.sum(64n,n,o),v))

def machine(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +rows: S.Value) -> S.Value:
  +order = Nat.cmp(b,S.rows(xs))
  +off = P.offset(xs,b)
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),
    S.choose(S.bit(Cmp.is_ge(Z.compare(off,0n))),P.finish(side,xs,ys,S.sum(64n,off,o),v),
      S.choose(S.bit(Cmp.is_lt(order)),fresh(side,xs,ys,b,o,v,rows),S.Fault{})),S.Fault{}))

# The locals around the loop still hold earlier versions of the header,
# the page number and the old length. The loop cannot read them.
def cells() -> W.Slot:
  W.Column{0n,0n,W.Dword{},W.Unknown{}}

def fields(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) -> W.Slot:
  match side:
    case True{}:
      W.Entry{24n,1n,W.Inline{W.Rows{p,4n,W.Growable{24n,cells()},xs}},W.Entry{48n,2n,W.Inline{W.Rows{q,4n,W.Growable{48n,cells()},ys}},W.Unknown{}}}
    case False{}:
      W.Entry{96n,4n,W.Inline{W.Rows{p,4n,W.Growable{96n,cells()},xs}},W.Entry{120n,5n,W.Inline{W.Rows{q,4n,W.Growable{120n,cells()},ys}},W.Unknown{}}}

def top(side: Bool) -> Nat:
  match side:
    case True{}: 24n
    case False{}: 96n

def inputs(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +p: Nat, +q: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{v},W.SetAt{1n,W.Long{i},W.SetAt{0n,W.Mutable{r,0n,fields(side,xs,ys,p,q)},W.BaseLocals{}}}}

def saved(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +p: Nat, +q: Nat) -> W.Locals:
  +n = S.rows(ys)
  +b = S.signed_shift(i,10n)
  +cols : W.Slot = W.Growable{top(side),cells()}
  +dir : W.Slot = W.Mutable{r,top(side),fields(side,xs,ys,p,q)}
  +pool : W.Slot = W.Mutable{r,header(side),fields(side,xs,ys,p,q)}
  +view : W.Slot = W.Rows{p,4n,cols,xs}
  W.SetAt{17n,W.Long{S.sum(64n,n,1024n)},W.SetAt{3n,pool,W.SetAt{5n,W.Offset{n},W.SetAt{3n,W.Existing{b,W.RowData{4n,cols},0n},
  W.SetAt{19n,view,W.SetAt{3n,dir,W.SetAt{18n,W.Long{n},W.SetAt{5n,pool,W.SetAt{18n,W.Long{P.offset(xs,b)},
  W.SetAt{18n,view,W.SetAt{5n,dir,W.SetAt{17n,W.Long{b},W.SetAt{16n,W.Long{v},W.SetAt{15n,W.Long{i},
  W.SetAt{4n,pool,W.SetAt{3n,dir,inputs(side,xs,ys,i,v,r,p,q)}}}}}}}}}}}}}}}}

def loop(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +p: Nat, +q: Nat, +m: Nat) -> S.Value:
  +n = S.rows(ys)
  +t = S.sum(64n,n,1024n)
  filling(side,S.shortfall(n,B.low(32n,t)),n,t,saved(side,xs,ys,i,v,r,p,q),m)

# A nonnegative page test in the machine is the negated source test.
def flipped(+order: Cmp, +a: S.Value, +c: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(order)),a,c) == S.choose(S.bit(Cmp.is_lt(order)),c,a) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def filled(+ys: List<&2,List<&2,Nat>>, +t: Nat) -> List<&2,List<&2,Nat>>:
  S.repeated_cells(S.shortfall(S.rows(ys),B.low(32n,t)),T.minus())

def trimmed(+side: Bool, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +t: Nat, +at: Nat, +v: Nat, +big: Bool,
            same: {Z.high(32n,t) == big : Bool}) ->
  {S.choose(S.bit(Bool.and(Bool.not(big),Nat.is_lt(S.rows(ys),t))),P.finish(side,zs,S.join_rows(ys,filled(ys,t)),at,v),S.Fault{}) ==
   S.choose(S.bit(Bool.and(Bool.not(big),Nat.is_lt(S.rows(ys),t))),
     P.place(side,P.record(side,zs,P.larger(ys,t)),S.word(at),S.word(v)),S.Fault{}) : S.Value}:
  match big:
    case True{}: {==}
    case False{}:
      +more = Nat.is_lt(S.rows(ys),t)
      +goal = S.choose(S.bit(more),P.place(side,P.record(side,zs,P.larger(ys,t)),S.word(at),S.word(v)),S.Fault{})
      %Equal.sym(Nat,B.low(32n,t),t,E.bits(32n,t,same)) :
        {S.choose(S.bit(more),P.finish(side,zs,S.join_rows(ys,S.repeated_cells(S.shortfall(S.rows(ys),_),T.minus())),at,v),S.Fault{}) == goal : S.Value}
      %P.finished(side,zs,P.larger(ys,t),at,v) :
        {S.choose(S.bit(more),P.finish(side,zs,P.larger(ys,t),at,v),S.Fault{}) == S.choose(S.bit(more),_,S.Fault{}) : S.Value}
        {==}

# With the new elements in place the machine publishes the same page.
def renewed(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +at: Nat, +v: Nat, +t: Nat,
            ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}) ->
  {guarded(S.rows(ys),t,True{},S.rows(filled(ys,t)),
     P.finish(side,S.replaced(xs,b,0n,B.low(32n,S.rows(ys))),S.join_rows(ys,filled(ys,t)),at,v)) ==
   P.allocate(side,xs,ys,b,S.word(B.low(32n,S.rows(ys))),S.word(t),S.word(at),S.word(v)) : S.Value}:
  +n = S.rows(ys)
  +page = B.low(32n,n)
  +zs = S.replaced(xs,b,0n,page)
  +k = S.shortfall(n,B.low(32n,t))
  +done = P.finish(side,zs,S.join_rows(ys,filled(ys,t)),at,v)
  +goal = P.allocate(side,xs,ys,b,S.word(page),S.word(t),S.word(at),S.word(v))
  +last = S.choose(S.bit(S.enlarges(n,t)),P.place(side,P.record(side,zs,P.larger(ys,t)),S.word(at),S.word(v)),S.Fault{})
  %Equal.sym(Nat,S.rows(filled(ys,t)),k,E.repeated(k,T.minus())) : {guarded(n,t,True{},_,done) == goal : S.Value}
  Equal.trans(S.Value,guarded(n,t,True{},k,done),S.choose(S.bit(S.enlarges(n,t)),done,S.Fault{}),goal,enlarged(n,t,done),
    Equal.trans(S.Value,S.choose(S.bit(S.enlarges(n,t)),done,S.Fault{}),last,goal,
      trimmed(side,zs,ys,t,at,v,Z.high(32n,t),{==}),
      Equal.sym(S.Value,goal,last,P.allocated(side,xs,ys,b,page,t,S.word(at),S.word(v),ok))))

def tabled(+side: Bool, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +t: Nat, +at: Nat, +v: Nat, +rows: S.Value) -> S.Value:
  guarded(S.rows(ys),t,W.has_table(rows),S.rows(W.table_rows(rows)),
    P.finish(side,zs,S.join_rows(ys,W.table_rows(rows)),at,v))

def page(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +rows: S.Value,
         full: {rows == S.table(filled(ys,S.sum(64n,S.rows(ys),1024n))) : S.Value},
         +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}) ->
  {fresh(side,xs,ys,b,o,v,rows) ==
   P.allocate(side,xs,ys,b,S.word(B.low(32n,S.rows(ys))),S.word(S.sum(64n,S.rows(ys),1024n)),S.word(S.sum(64n,S.rows(ys),o)),S.word(v)) : S.Value}:
  +n = S.rows(ys)
  +t = S.sum(64n,n,1024n)
  +at = S.sum(64n,n,o)
  +zs = S.replaced(xs,b,0n,B.low(32n,n))
  +goal = P.allocate(side,xs,ys,b,S.word(B.low(32n,n)),S.word(t),S.word(at),S.word(v))
  %Equal.sym(S.Value,rows,S.table(filled(ys,t)),full) : {tabled(side,zs,ys,t,at,v,_) == goal : S.Value}
    renewed(side,xs,ys,b,at,v,t,ok)

def chosen(+m: Nat, +side: Bool, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +rows: S.Value,
           full: {rows == S.table(filled(ys,S.sum(64n,S.rows(ys),1024n))) : S.Value},
           +same: {Nat.cmp(b,S.rows(xs)) == order : Cmp}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),
     S.choose(S.bit(Cmp.is_ge(Z.compare(P.offset(xs,b),0n))),P.finish(side,xs,ys,S.sum(64n,P.offset(xs,b),o),v),
       S.choose(S.bit(Cmp.is_lt(order)),fresh(side,xs,ys,b,o,v,rows),S.Fault{})),S.Fault{})) ==
   S.bind(S.widen32(S.within(Cmp.is_lt(order),S.word(P.entry(xs,b)))), +off =>
     P.selected(1024n,S.Modulo{m},side,xs,ys,b,o,S.word(v),off)) : S.Value}:
  match order:
    case EQ{}: {==}
    case GT{}: {==}
    case LT{}:
      +off = P.offset(xs,b)
      +at = S.sum(64n,off,o)
      +low : S.Value = P.finish(side,xs,ys,at,v)
      +new = fresh(side,xs,ys,b,o,v,rows)
      +n = S.rows(ys)
      +made = P.allocate(side,xs,ys,b,S.word(B.low(32n,n)),S.word(S.sum(64n,n,1024n)),S.word(S.sum(64n,n,o)),S.word(v))
      +kept = P.place(side,P.record(side,xs,ys),S.word(at),S.word(v))
      +sign = Z.compare(off,0n)
      +ok : {Nat.is_lt(b,S.rows(xs)) == True{} : Bool} = %Equal.sym(Cmp,Nat.cmp(b,S.rows(xs)),LT{},same) : {Cmp.is_lt(_) == True{} : Bool} {==}
      Equal.trans(S.Value,S.choose(S.bit(Cmp.is_ge(sign)),low,new),S.choose(S.bit(Cmp.is_lt(sign)),new,low),
        S.choose(S.bit(Cmp.is_lt(sign)),made,kept),flipped(sign,low,new),
        %page(side,xs,ys,b,o,v,rows,full,ok) :
          {S.choose(S.bit(Cmp.is_lt(sign)),new,low) == S.choose(S.bit(Cmp.is_lt(sign)),_,kept) : S.Value}
        %P.finished(side,xs,ys,at,v) :
          {S.choose(S.bit(Cmp.is_lt(sign)),new,low) == S.choose(S.bit(Cmp.is_lt(sign)),new,_) : S.Value}
          {==})

# Every input, including one that stops, agrees with the source under
# wrapping arithmetic.
def execution(+m: Nat, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +rows: S.Value,
              full: {rows == S.table(filled(ys,S.sum(64n,S.rows(ys),1024n))) : S.Value}) ->
  {machine(side,xs,ys,b,o,v,rows) == P.source(1024n,S.Modulo{m},side,xs,ys,b,o,S.word(v)) : S.Value}:
  chosen(m,side,Nat.cmp(b,S.rows(xs)),xs,ys,b,o,v,rows,full,{==})

def looped(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {loop(side,xs,ys,i,v,r,p,q,m) == S.table(filled(ys,S.sum(64n,S.rows(ys),1024n))) : S.Value}:
  +n = S.rows(ys)
  +t = S.sum(64n,n,1024n)
  fill(side,S.shortfall(n,B.low(32n,t)),n,t,saved(side,xs,ys,i,v,r,p,q),m,S.Ones{32n},{==})
