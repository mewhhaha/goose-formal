import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./RootTables.bend as N
import ./RootMachine.bend as R
import ./Sequence.bend as Q
import ./Wasm.bend as W

# The two head arrays next to the list rows they point into. A call to
# check_root_index changes one head array and leaves the rows alone.
def attach(roots: List<&2,List<&2,Nat>>, heads: S.Value) -> S.Value:
  S.put(10n,S.table(roots),heads)

def receiver(+roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Field{10n,S.Table{roots},S.Field{11n,S.Table{xs},S.Field{12n,S.Table{ys},S.EmptyRecord{}}}}}

# The receiver that the caller observes after the call.
def settled(+value: S.Value) -> S.Value:
  S.choose(S.bit(W.completes(value)),
    receiver(W.table_rows(S.member(value,10n)),W.table_rows(S.member(value,11n)),W.table_rows(S.member(value,12n))),S.Fault{})

def one(side: Bool, +roots: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, other: List<&2,List<&2,Nat>>) -> S.Value:
  match side:
    case True{}: receiver(roots,xs,other)
    case False{}: receiver(roots,other,xs)

def store(+side: Bool, +roots: List<&2,List<&2,Nat>>, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),one(side,roots,xs,other),S.Fault{}))

# The paths through check_root_index, with its outcome in a receiver
# that also holds the rows.
def machine(+roots: List<&2,List<&2,Nat>>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +rows: S.Value) -> S.Value:
  +t = S.sum(64n,i,1n)
  +n = S.rows(xs)
  +size = B.low(32n,t)
  +ys = S.join_rows(xs,W.table_rows(rows))
  +count = S.rows(W.table_rows(rows))
  +more = Nat.is_gt(size,n)
  S.choose(S.bit(Bool.not(Cmp.is_le(Z.compare(n,i)))),store(side,roots,Nat.cmp(i,n),S.replaced(xs,i,0n,v),other),
    S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),S.Fault{},
      S.choose(S.bit(Z.high(32n,t)),S.Fault{},
        S.choose(S.bit(more),S.choose(S.bit(more),S.choose(S.bit(W.has_table(rows)),
          S.choose(S.bit(R.agreed(n,S.shortfall(n,size),count)),
            S.choose(S.bit(Nat.is_eq(size,Nat.add(n,count))),
              store(side,roots,Nat.cmp(i,S.rows(ys)),S.replaced(ys,i,0n,v),other),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}))))

def plain(+side: Bool, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),N.record(side,xs,other),S.Fault{}))

def stores(+side: Bool, +roots: List<&2,List<&2,Nat>>, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>) ->
  {settled(store(side,roots,order,xs,other)) == attach(roots,plain(side,order,xs,other)) : S.Value}:
  match side order:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def paths(+roots: List<&2,List<&2,Nat>>, +side: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
          +c: Cmp, +d: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>) ->
  {settled(S.choose(S.bit(b1),store(side,roots,c,xs,other),
    S.choose(S.bit(b2),S.Fault{},S.choose(S.bit(b3),S.Fault{},S.choose(S.bit(b4),S.choose(S.bit(b4),S.choose(S.bit(b5),
      S.choose(S.bit(b6),S.choose(S.bit(b7),store(side,roots,d,ys,other),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}))))) ==
   attach(roots,S.choose(S.bit(b1),plain(side,c,xs,other),
    S.choose(S.bit(b2),S.Fault{},S.choose(S.bit(b3),S.Fault{},S.choose(S.bit(b4),S.choose(S.bit(b4),S.choose(S.bit(b5),
      S.choose(S.bit(b6),S.choose(S.bit(b7),plain(side,d,ys,other),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}))))) : S.Value}:
  match b1 b2 b3 b4 b5 b6 b7:
    case True{} _ _ _ _ _ _: stores(side,roots,c,xs,other)
    case False{} True{} _ _ _ _ _: {==}
    case False{} False{} True{} _ _ _ _: {==}
    case False{} False{} False{} False{} _ _ _: {==}
    case False{} False{} False{} True{} False{} _ _: {==}
    case False{} False{} False{} True{} True{} False{} _: {==}
    case False{} False{} False{} True{} True{} True{} False{}: {==}
    case False{} False{} False{} True{} True{} True{} True{}: stores(side,roots,d,ys,other)

# A completed call leaves the rows as they were and the head arrays as
# the separate proof of check_root_index describes them.
def carried(+roots: List<&2,List<&2,Nat>>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +rows: S.Value) ->
  {settled(machine(roots,side,xs,other,i,v,rows)) == attach(roots,R.machine(side,xs,other,i,v,rows)) : S.Value}:
  +t = S.sum(64n,i,1n)
  +n = S.rows(xs)
  +size = B.low(32n,t)
  +ys = S.join_rows(xs,W.table_rows(rows))
  +count = S.rows(W.table_rows(rows))
  paths(roots,side,Bool.not(Cmp.is_le(Z.compare(n,i))),Cmp.is_lt(Z.compare(t,0n)),Z.high(32n,t),Nat.is_gt(size,n),W.has_table(rows),
    R.agreed(n,S.shortfall(n,size),count),Nat.is_eq(size,Nat.add(n,count)),Nat.cmp(i,n),Nat.cmp(i,S.rows(ys)),
    S.replaced(xs,i,0n,v),S.replaced(ys,i,0n,v),other)

# The same frame argument for the source.
def updated(+side: Bool, +roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, value: S.Value) ->
  {S.update(value,one(side,roots,xs,other),N.key(side)) == attach(roots,S.update(value,N.record(side,xs,other),N.key(side))) : S.Value}:
  match side value:
    case True{} S.Good{x}: {==}
    case True{} S.Fault{}: {==}
    case False{} S.Good{x}: {==}
    case False{} S.Fault{}: {==}

def publish(+side: Bool, +owner: S.Value, +i: Nat, +v: Nat) -> S.Value:
  S.seq(owner,S.update(S.apply(~S.revise,S.member(owner,N.key(side)),
    S.Good{S.Pair{S.Word{i},S.Pair{S.Word{0n},S.Word{v}}}}),owner,N.key(side)))

def change(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  S.apply(~S.revise,S.table(xs),S.Good{S.Pair{S.Word{i},S.Pair{S.Word{0n},S.Word{v}}}})

def published(+side: Bool, +roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {publish(side,one(side,roots,xs,other),i,v) == attach(roots,N.publish(side,N.record(side,xs,other),i,v)) : S.Value}:
  match side:
    case True{}: updated(True{},roots,xs,other,change(xs,i,v))
    case False{}: updated(False{},roots,xs,other,change(xs,i,v))

def grown(+cells: List<&2,S.Cell>, +side: Bool, +roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +t: Nat, +ok: Bool) -> S.Value:
  S.update(S.within(ok,N.larger(cells,xs,t)),one(side,roots,xs,other),N.key(side))

def source(+cells: List<&2,S.Cell>, +roots: List<&2,List<&2,Nat>>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  +t = S.sum(64n,i,1n)
  publish(side,S.choose(S.bit(Cmp.is_le(Z.compare(S.rows(xs),i))),
    grown(cells,side,roots,xs,other,t,S.enlarges(S.rows(xs),t)),one(side,roots,xs,other)),i,v)

def framed(+cells: List<&2,S.Cell>, +roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
           +t: Nat, +past: Bool, +ok: Bool, +side: Bool) ->
  {publish(side,S.choose(S.bit(past),grown(cells,side,roots,xs,other,t,ok),one(side,roots,xs,other)),i,v) ==
   attach(roots,N.publish(side,S.choose(S.bit(past),N.grown(cells,side,xs,other,t,ok),N.record(side,xs,other)),i,v)) : S.Value}:
  match past ok side:
    case False{} _ _: published(side,roots,xs,other,i,v)
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} True{} True{}: published(True{},roots,S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),t),cells)),other,i,v)
    case True{} True{} False{}: published(False{},roots,S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),t),cells)),other,i,v)

def beside(+roots: List<&2,List<&2,Nat>>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {source(N.minus(),roots,side,xs,other,i,v) == attach(roots,N.source(side,xs,other,i,v)) : S.Value}:
  +t = S.sum(64n,i,1n)
  framed(N.minus(),roots,xs,other,i,v,t,Cmp.is_le(Z.compare(S.rows(xs),i)),S.enlarges(S.rows(xs),t),side)

# The whole call, for either sign of the key.
def heads(+roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat, +sign: Cmp) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),source(N.minus(),roots,True{},xs,ys,i,v),source(N.minus(),roots,False{},ys,xs,j,v))

def side_call(+roots: List<&2,List<&2,Nat>>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +saved: W.Locals, +m: Nat) ->
  {settled(machine(roots,side,xs,other,i,v,R.loop(side,xs,i,saved,m))) == source(N.minus(),roots,side,xs,other,i,v) : S.Value}:
  +rows = R.loop(side,xs,i,saved,m)
  +inner = R.machine(side,xs,other,i,v,rows)
  +outer = N.source(side,xs,other,i,v)
  Equal.trans(S.Value,settled(machine(roots,side,xs,other,i,v,rows)),attach(roots,inner),source(N.minus(),roots,side,xs,other,i,v),
    carried(roots,side,xs,other,i,v,rows),
    %Equal.sym(S.Value,inner,outer,R.branch(side,xs,other,i,v,saved,m)) : {attach(roots,_) == source(N.minus(),roots,side,xs,other,i,v) : S.Value}
      Equal.sym(S.Value,source(N.minus(),roots,side,xs,other,i,v),attach(roots,outer),beside(roots,side,xs,other,i,v)))

def call(+roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
         +nodes: W.Locals, +symbols: W.Locals, +m: Nat, +sign: Cmp) ->
  {settled(S.choose(S.bit(Cmp.is_lt(sign)),
     machine(roots,False{},ys,xs,j,v,R.loop(False{},ys,j,symbols,m)),
     machine(roots,True{},xs,ys,i,v,R.loop(True{},xs,i,nodes,m)))) == heads(roots,xs,ys,i,j,v,sign) : S.Value}:
  match sign:
    case LT{}: side_call(roots,False{},ys,xs,j,v,symbols,m)
    case EQ{}: side_call(roots,True{},xs,ys,i,v,nodes,m)
    case GT{}: side_call(roots,True{},xs,ys,i,v,nodes,m)

# One visit of the loop in check_add_root, up to its back edge. It reads
# the link, root and kind columns of the row at the cursor.
def scan() -> W.Code:
  W.Step{W.Get{12n}, W.Step{W.Const64{0n}, W.Step{W.LtS64{}, W.Step{W.BrIf{1n}, W.Step{W.Get{0n},
  W.Step{W.Large32{W.Groups{8n, 20n}}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{140n},
  W.Step{W.Add32{}, W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(),
  W.Step{W.Small32{24n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Tee{7n},
  W.Step{W.Load32{20n}, W.Step{W.Eqz32{}, W.If64{W.Step{W.Get{7n}, W.Step{W.Load64{}, W.End{}}},
  W.Step{W.Get{7n}, W.Step{W.Large32{W.Groups{17n, 7n}}, W.Step{W.DeadCall{W.Groups{127n, 23n}}, W.End{}}}},
  W.Step{W.Set{13n}, W.Step{W.Get{12n}, W.Step{W.Get{13n}, W.Step{W.Count64{}, W.Step{W.Shr64{},
  W.Step{W.Ge64{}, W.IfVoid{W.Step{W.Large32{W.Groups{17n, 7n}}, W.Step{W.Abort{W.Groups{4n, 24n}},
  W.End{}}}, W.Step{W.Get{13n}, W.Step{W.Wrap64{}, W.Step{W.Get{12n}, W.Step{W.Wrap64{},
  W.Step{W.Small32{4n}, W.Step{W.Shl32{}, W.Step{W.Add32{}, W.Step{W.Set{7n}, W.Block{W.Step{W.Get{7n},
  W.Step{W.Small32{16n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{4n},
  W.Step{W.Add32{}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{4n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Load32{0n}, W.Step{W.Get{5n}, W.Step{W.Ne32{},
  W.Step{W.BrIf{0n}, W.Step{W.Get{7n}, W.Step{W.Small32{16n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(),
  W.Step{W.Small32{8n}, W.Step{W.Add32{}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(),
  W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Load32{0n}, W.Step{W.Get{6n},
  W.Step{W.Ne32{}, W.Step{W.BrIf{0n}, W.Step{W.Br{3n}, W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, W.Step{W.Get{7n},
  W.Step{W.Small32{16n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{12n},
  W.Step{W.Add32{}, W.Step{W.Small32{4n}, W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Small32{4n},
  W.Call{W.Groups{125n, 23n}, 2n, R.resolver(), W.Step{W.Load32{0n}, W.Step{W.ExtendS32{}, W.Step{W.Set{12n},
  W.Step{W.Br{0n}, W.End{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def fields(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, +r: Nat) -> W.Slot:
  +column : W.Slot = W.Column{0n,0n,W.Dword{},W.Unknown{}}
  W.Entry{140n,10n,W.Inline{W.Rows{p,16n,W.Growable{140n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},
    W.Column{8n,2n,W.Dword{},W.Column{12n,3n,W.Dword{},W.Unknown{}}}}}},rows}},
  W.Entry{164n,11n,W.Inline{W.Rows{q,4n,W.Growable{164n,column},xs}},
  W.Entry{188n,12n,W.Inline{W.Rows{r,4n,W.Growable{188n,column},ys}},W.Unknown{}}}}

# The arguments of the call and the receiver address. Every other local
# that the search reads is assigned within the same visit.
# A caller fills them from the last argument to the first.
def entry(inner: Bool, +owner: W.Slot, +a: Nat, +b: Nat, +c: Nat) -> W.Locals:
  match inner:
    case False{}: W.SetAt{3n,W.Long{c},W.SetAt{2n,W.Long{b},W.SetAt{1n,W.Long{a},W.SetAt{0n,owner,W.BaseLocals{}}}}}
    case True{}: W.SetAt{0n,owner,W.SetAt{1n,W.Long{a},W.SetAt{2n,W.Long{b},W.SetAt{3n,W.Long{c},W.BaseLocals{}}}}}

def scope(+inner: Bool, +owner: W.Slot, +first: Nat, +a: Nat, +b: Nat, +c: Nat) -> W.Locals:
  W.SetAt{7n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{7n,W.Unknown{},W.SetAt{6n,W.Offset{c},W.SetAt{5n,W.Offset{b},
  W.SetAt{12n,W.Long{first},W.SetAt{11n,W.Long{first},W.SetAt{5n,W.Frame{16n},W.SetAt{4n,W.Frame{0n},entry(inner,owner,a,b,c)}}}}}}}}}

def active(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, +r: Nat) -> W.State:
  W.Editing{W.Enlarge{W.Draft{16n,Nil{}}},fields(rows,xs,ys,p,q,r)}

def wanted(+b: Nat, +c: Nat) -> S.Atom:
  S.Pair{S.Pair{S.Word{1n},S.Word{b}},S.Pair{S.Pair{S.Word{2n},S.Word{c}},S.Bit{True{}}}}

def searching(+inner: Bool, +fuel: Nat, +at: Nat, +rows: List<&2,List<&2,Nat>>, +owner: W.Slot, +first: Nat, +a: Nat, +b: Nat, +c: Nat, +state: W.State, +m: Nat) -> S.Value:
  W.search_list(fuel,scan(),12n,W.Long{at},scope(inner,owner,first,a,b,c),state,m)

def outcome(+found: S.Value, +same: S.Value, +fresh: S.Value) -> S.Value:
  S.choose(S.bit(W.is_bit(found)),S.choose(S.bit(W.bit_of(found)),same,fresh),S.Fault{})

def visit(+past: Bool, +order: Cmp, +root: Bool, +kind: Bool, +next: Nat) -> W.Visit:
  Bool.pick(W.Visit,past,W.Past{},Bool.pick(W.Visit,Cmp.is_ge(order),W.Stray{},Bool.pick(W.Visit,Cmp.is_lt(order),
    Bool.pick(W.Visit,Bool.not(root),W.Onward{W.Long{next}},Bool.pick(W.Visit,Bool.not(kind),W.Onward{W.Long{next}},W.Found{})),W.Stray{})))

def turn(+inner: Bool, +n: Nat, +rows: List<&2,List<&2,Nat>>, +owner: W.Slot, +first: Nat, +a: Nat, +b: Nat, +c: Nat, +state: W.State, +m: Nat,
         +same: S.Value, +fresh: S.Value, +next: Nat, +later: S.Value, +past: Bool, +order: Cmp, +root: Bool, +kind: Bool,
         rest: {outcome(searching(inner,n,next,rows,owner,first,a,b,c,state,m),same,fresh) == S.choose(later,same,fresh) : S.Value}) ->
  {outcome(W.after_visit(visit(past,order,root,kind,next),W.search_list(n,scan(),12n,W.next_cursor(visit(past,order,root,kind,next)),
      scope(inner,owner,first,a,b,c),state,m)),same,fresh) ==
   S.choose(S.choose(S.bit(past),S.bit(False{}),S.choose(S.bit(Cmp.is_lt(order)),
     S.choose(S.bit(Bool.and(root,Bool.and(kind,True{}))),S.bit(True{}),later),S.Fault{})),same,fresh) : S.Value}:
  match past order root kind:
    case True{} _ _ _: {==}
    case False{} EQ{} _ _: {==}
    case False{} GT{} _ _: {==}
    case False{} LT{} False{} _: rest
    case False{} LT{} True{} False{}: rest
    case False{} LT{} True{} True{}: {==}

# The search visits the rows in list order for every admitted number of
# visits, including a list that never ends.
def search(+inner: Bool, +fuel: Nat, +at: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +first: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat, +same: S.Value, +fresh: S.Value) ->
  {outcome(searching(inner,fuel,at,rows,W.Mutable{address,0n,old},first,a,b,c,active(rows,xs,ys,p,q,r),m),same,fresh) ==
   S.choose(S.in_list(fuel,rows,3n,wanted(B.low(32n,b),B.low(32n,c)),at),same,fresh) : S.Value}:
  match inner fuel:
    case _ 0n: {==}
    case True{} 1n+n:
      +n = n
      +row = S.row_at(rows,at)
      +next = B.extend(31n,32n,S.cell(row,3n))
      turn(True{},n,rows,W.Mutable{address,0n,old},first,a,b,c,active(rows,xs,ys,p,q,r),m,same,fresh,next,
        S.in_list(n,rows,3n,wanted(B.low(32n,b),B.low(32n,c)),next),
        Cmp.is_lt(Z.compare(at,0n)),Nat.cmp(at,S.rows(rows)),Nat.is_eq(S.cell(row,1n),B.low(32n,b)),Nat.is_eq(S.cell(row,2n),B.low(32n,c)),
        search(True{},n,next,rows,xs,ys,address,old,p,q,r,first,a,b,c,m,same,fresh))
    case False{} 1n+n:
      +n = n
      +row = S.row_at(rows,at)
      +next = B.extend(31n,32n,S.cell(row,3n))
      turn(False{},n,rows,W.Mutable{address,0n,old},first,a,b,c,active(rows,xs,ys,p,q,r),m,same,fresh,next,
        S.in_list(n,rows,3n,wanted(B.low(32n,b),B.low(32n,c)),next),
        Cmp.is_lt(Z.compare(at,0n)),Nat.cmp(at,S.rows(rows)),Nat.is_eq(S.cell(row,1n),B.low(32n,b)),Nat.is_eq(S.cell(row,2n),B.low(32n,c)),
        search(False{},n,next,rows,xs,ys,address,old,p,q,r,first,a,b,c,m,same,fresh))

# The compiled lookup and its source agree for every key and table. The
# node arm omits the bounds test that its source comparison implies.
def bounds(+swapped: Bool, +order: Cmp, +v: Nat) -> S.Value:
  +loaded = S.word(B.extend(31n,32n,v))
  Bool.pick(S.Value,swapped,
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),loaded,S.Fault{})),
    S.choose(S.bit(Cmp.is_lt(order)),loaded,S.Fault{}))

def loaded_head(+swapped: Bool, +rows: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(Cmp.is_ge(Z.compare(i,S.rows(rows))))),bounds(swapped,Nat.cmp(i,S.rows(rows)),S.cell(S.row_at(rows,i),0n)),S.boundary(True{},0n))

def source_head(+rows: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,S.rows(rows)))),S.boundary(True{},0n),
    S.widen32(S.within(Nat.is_lt(i,S.rows(rows)),S.word(S.cell(S.row_at(rows,i),0n)))))

def machine_first(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +sign: Cmp) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),loaded_head(True{},ys,j),loaded_head(False{},xs,i))

def first(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +sign: Cmp) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),source_head(xs,i),source_head(ys,j))

def loads(+swapped: Bool, +past: Bool, +order: Cmp, +v: Nat) ->
  {S.choose(S.bit(Bool.not(past)),bounds(swapped,order,v),S.boundary(True{},0n)) ==
   S.choose(S.bit(past),S.boundary(True{},0n),S.widen32(S.within(Cmp.is_lt(order),S.word(v)))) : S.Value}:
  match swapped past order:
    case _ True{} _: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}

def table_head(+swapped: Bool, +rows: List<&2,List<&2,Nat>>, +i: Nat) -> {loaded_head(swapped,rows,i) == source_head(rows,i) : S.Value}:
  loads(swapped,Cmp.is_ge(Z.compare(i,S.rows(rows))),Nat.cmp(i,S.rows(rows)),S.cell(S.row_at(rows,i),0n))

def same_first(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +sign: Cmp) ->
  {machine_first(xs,ys,i,j,sign) == first(xs,ys,i,j,sign) : S.Value}:
  match sign:
    case LT{}: table_head(True{},ys,j)
    case EQ{}: table_head(False{},xs,i)
    case GT{}: table_head(False{},xs,i)

# The appended row, with the old head as its link.
def fresh_row(+a: Nat, +b: Nat, +c: Nat, +link: S.Cell) -> List<&2,S.Cell>:
  [S.Scalar{B.low(32n,a)},S.Scalar{B.low(32n,b)},S.Scalar{B.low(32n,c)},link]

# The space and memory checks, the copied row and the new cursor all start
# at the length n and cover one row.
def current(+n: Nat) -> Bool:
  +e = Nat.is_eq(n,n)
  Bool.and(Bool.and(Bool.and(e,True{}),Bool.and(e,Bool.and(e,True{}))),Bool.and(e,True{}))

def is_current(+n: Nat) -> {current(n) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) :
    {Bool.and(Bool.and(Bool.and(_,True{}),Bool.and(_,Bool.and(_,True{}))),Bool.and(_,True{})) == True{} : Bool}
    {==}

def key_index(+a: Nat) -> Nat:
  S.difference(64n,S.difference(64n,0n,a),1n)

# The locals of the nested call, apart from those it assigns itself.
def callee(+owner: W.Slot, +a: Nat, +id: Nat) -> W.Locals:
  W.SetAt{0n,owner,W.SetAt{1n,W.Long{a},W.SetAt{2n,W.Long{id},W.BaseLocals{}}}}

def node_locals(+address: Nat, +old: W.Slot, +a: Nat, +id: Nat) -> W.Locals:
  +header : W.Slot = W.Mutable{address,164n,old}
  W.SetAt{14n,W.Long{S.sum(64n,a,1n)},W.SetAt{3n,header,W.SetAt{3n,header,callee(W.Mutable{address,0n,old},a,id)}}}

def symbol_locals(+address: Nat, +old: W.Slot, +a: Nat, +id: Nat) -> W.Locals:
  +header : W.Slot = W.Mutable{address,188n,old}
  +j = key_index(a)
  W.SetAt{15n,W.Long{S.sum(64n,j,1n)},W.SetAt{3n,header,W.SetAt{3n,header,W.SetAt{14n,W.Long{j},callee(W.Mutable{address,0n,old},a,id)}}}}

def called(+roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot, +a: Nat, +id: Nat, +m: Nat) -> S.Value:
  +j = key_index(a)
  settled(S.choose(S.bit(Cmp.is_lt(Z.compare(a,0n))),
    machine(roots,False{},ys,xs,j,B.low(32n,id),R.loop(False{},ys,j,symbol_locals(address,old,a,id),m)),
    machine(roots,True{},xs,ys,a,B.low(32n,id),R.loop(True{},xs,a,node_locals(address,old,a,id),m))))

# The length after the append is published before the call.
def appended(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
             +a: Nat, +b: Nat, +c: Nat, +link: S.Cell, +m: Nat) -> S.Value:
  +n = S.rows(rows)
  S.choose(S.bit(current(n)),S.choose(S.bit(Nat.is_eq(n,n)),
    called(S.extend_cells(rows,fresh_row(a,b,c,link)),xs,ys,address,old,a,n,m),S.Fault{}),S.Fault{})

def extended(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +cells: List<&2,S.Cell>) -> S.Value:
  heads(S.extend_cells(rows,cells),xs,ys,a,key_index(a),B.low(32n,S.rows(rows)),Z.compare(a,0n))

def appends(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
            +a: Nat, +b: Nat, +c: Nat, +link: S.Cell, +m: Nat) ->
  {appended(rows,xs,ys,address,old,a,b,c,link,m) == extended(rows,xs,ys,a,fresh_row(a,b,c,link)) : S.Value}:
  +n = S.rows(rows)
  +cells = fresh_row(a,b,c,link)
  +goal = extended(rows,xs,ys,a,cells)
  +done = called(S.extend_cells(rows,cells),xs,ys,address,old,a,n,m)
  %Equal.sym(Bool,current(n),True{},is_current(n)) :
    {S.choose(S.bit(_),S.choose(S.bit(Nat.is_eq(n,n)),done,S.Fault{}),S.Fault{}) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) :
    {S.choose(S.bit(_),done,S.Fault{}) == goal : S.Value}
  call(S.extend_cells(rows,cells),xs,ys,a,key_index(a),B.low(32n,n),node_locals(address,old,a,n),symbol_locals(address,old,a,n),m,Z.compare(a,0n))

# check_add_root after the query for the old head. The search is skipped
# when the list is empty.
def adding(+inner: Bool, +head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) -> S.Value:
  +at = W.number_of(head)
  +same = receiver(rows,xs,ys)
  S.choose(S.bit(W.minus_one(head)),appended(rows,xs,ys,address,old,a,b,c,S.Ones{32n},m),
    S.choose(S.bit(W.is_word(head)),
      outcome(searching(inner,1n+S.rows(rows),at,rows,W.Mutable{address,0n,old},at,a,b,c,active(rows,xs,ys,p,q,r),m),same,
        appended(rows,xs,ys,address,old,a,b,c,S.Scalar{B.low(32n,at)},m)),S.Fault{}))

def grow_head(+side: Bool, +owner: S.Value, +i: Nat, +v: Nat) -> S.Value:
  +table = S.member(owner,N.key(side))
  publish(side,S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(table),S.word(i)),
    S.update(S.apply(~S.resize,table,S.Good{S.Pair{S.Word{S.sum(64n,i,1n)},S.PendingRow{[S.Ones{32n}]}}}),owner,N.key(side)),owner),i,v)

def add_source(+head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Nat) -> S.Value:
  +same = receiver(rows,xs,ys)
  +cell = S.apply(~S.row_cell,S.apply(~S.narrow,S.word(32n),head),S.Good{S.PendingRow{Nil{}}})
  +row = S.apply(~S.row_cell,S.word(B.low(32n,a)),S.apply(~S.row_cell,S.word(B.low(32n,b)),S.apply(~S.row_cell,S.word(B.low(32n,c)),cell)))
  +owner = S.update(S.apply(~S.push_row,S.table(rows),row),same,10n)
  +v = B.low(32n,S.rows(rows))
  S.seq(head,S.seq(head,S.choose(
    S.apply(~S.listed,S.table(rows),S.apply(~S.pair,S.apply(~S.pair,S.word(3n),head),S.Good{wanted(B.low(32n,b),B.low(32n,c))})),same,
    S.seq(owner,S.seq(owner,S.choose(S.bit(Cmp.is_ge(Z.compare(a,0n))),grow_head(True{},owner,a,v),grow_head(False{},owner,key_index(a),v)))))))

def at_word(+inner: Bool, +x: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
            +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {adding(inner,S.word(x),rows,xs,ys,address,old,p,q,r,a,b,c,m) == add_source(S.word(x),rows,xs,ys,a,b,c) : S.Value}:
  +cell : S.Cell = S.Scalar{B.low(32n,x)}
  +same = receiver(rows,xs,ys)
  +fresh = appended(rows,xs,ys,address,old,a,b,c,cell,m)
  +later = extended(rows,xs,ys,a,fresh_row(a,b,c,cell))
  Equal.trans(S.Value,
    outcome(searching(inner,1n+S.rows(rows),x,rows,W.Mutable{address,0n,old},x,a,b,c,active(rows,xs,ys,p,q,r),m),same,fresh),
    S.choose(S.in_list(1n+S.rows(rows),rows,3n,wanted(B.low(32n,b),B.low(32n,c)),x),same,fresh),
    S.choose(S.in_list(1n+S.rows(rows),rows,3n,wanted(B.low(32n,b),B.low(32n,c)),x),same,later),
    search(inner,1n+S.rows(rows),x,rows,xs,ys,address,old,p,q,r,x,a,b,c,m,same,fresh),
    %appends(rows,xs,ys,address,old,a,b,c,cell,m) :
      {S.choose(S.in_list(1n+S.rows(rows),rows,3n,wanted(B.low(32n,b),B.low(32n,c)),x),same,fresh) ==
       S.choose(S.in_list(1n+S.rows(rows),rows,3n,wanted(B.low(32n,b),B.low(32n,c)),x),same,_) : S.Value}
      {==})

def at_end(+inner: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {adding(inner,S.boundary(True{},0n),rows,xs,ys,address,old,p,q,r,a,b,c,m) == add_source(S.boundary(True{},0n),rows,xs,ys,a,b,c) : S.Value}:
  appends(rows,xs,ys,address,old,a,b,c,S.Ones{32n},m)

def at_head(+inner: Bool, +past: Bool, +inside: Bool, +v: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {adding(inner,S.choose(S.bit(past),S.boundary(True{},0n),S.widen32(S.within(inside,S.word(v)))),rows,xs,ys,address,old,p,q,r,a,b,c,m) ==
   add_source(S.choose(S.bit(past),S.boundary(True{},0n),S.widen32(S.within(inside,S.word(v)))),rows,xs,ys,a,b,c) : S.Value}:
  match past inside:
    case True{} _: at_end(inner,rows,xs,ys,address,old,p,q,r,a,b,c,m)
    case False{} False{}: {==}
    case False{} True{}: at_word(inner,B.extend(31n,32n,v),rows,xs,ys,address,old,p,q,r,a,b,c,m)

def from_head(+inner: Bool, +sign: Cmp, +i: Nat, +j: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {adding(inner,first(xs,ys,i,j,sign),rows,xs,ys,address,old,p,q,r,a,b,c,m) == add_source(first(xs,ys,i,j,sign),rows,xs,ys,a,b,c) : S.Value}:
  match sign:
    case LT{}: at_head(inner,Cmp.is_ge(Z.compare(j,S.rows(ys))),Nat.is_lt(j,S.rows(ys)),S.cell(S.row_at(ys,j),0n),rows,xs,ys,address,old,p,q,r,a,b,c,m)
    case EQ{}: at_head(inner,Cmp.is_ge(Z.compare(i,S.rows(xs))),Nat.is_lt(i,S.rows(xs)),S.cell(S.row_at(xs,i),0n),rows,xs,ys,address,old,p,q,r,a,b,c,m)
    case GT{}: at_head(inner,Cmp.is_ge(Z.compare(i,S.rows(xs))),Nat.is_lt(i,S.rows(xs)),S.cell(S.row_at(xs,i),0n),rows,xs,ys,address,old,p,q,r,a,b,c,m)

def adds(+inner: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
         +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {adding(inner,machine_first(xs,ys,a,key_index(a),Z.compare(a,0n)),rows,xs,ys,address,old,p,q,r,a,b,c,m) ==
   add_source(first(xs,ys,a,key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  +j = key_index(a)
  +sign = Z.compare(a,0n)
  %Equal.sym(S.Value,machine_first(xs,ys,a,j,sign),first(xs,ys,a,j,sign),same_first(xs,ys,a,j,sign)) :
    {adding(inner,_,rows,xs,ys,address,old,p,q,r,a,b,c,m) == add_source(first(xs,ys,a,j,sign),rows,xs,ys,a,b,c) : S.Value}
  from_head(inner,sign,a,j,rows,xs,ys,address,old,p,q,r,a,b,c,m)
