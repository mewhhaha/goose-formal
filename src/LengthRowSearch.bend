import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowRange.bend as D
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./Target.bend as T
import ./PrefixSearch.bend as P
import ./LengthRow.bend as Q

# The loop that looks for an equal relation. It runs before the first write
# on the receiver as a read-only function would see it.
def loop(code: W.Code) -> W.Code:
  match code:
    case W.Loop{b,_}: b
    case W.Step{_,t}: loop(t)
    case W.Call{_,_,_,t}: loop(t)
    case W.Block{W.Loop{b,_},_}: b
    case W.Block{_,t}: loop(t)
    case _: W.End{}

def body(code: W.Code) -> W.Code:
  match code:
    case W.Block{b,_}: b
    case W.Step{_,t}: body(t)
    case W.IfVoid{_,t}: body(t)
    case _: W.End{}

def ops() -> W.Code:
  loop(body(T.code()))

def columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Boolean{},W.Column{17n,3n,W.Word{},W.Column{25n,4n,W.Word{},W.Column{33n,5n,W.Boolean{},W.Column{34n,6n,W.Boolean{},W.Column{35n,7n,W.Boolean{},W.Unknown{}}}}}}}}}

type Memory is Data:
  At{record: Nat, data: Nat, header: Nat}

def cells(+xs: List<&2,List<&2,Nat>>, n: Nat, mem: Memory) -> W.Slot:
  match mem:
    case At{r,p,h}: W.Entry{16n,4n,W.Header{h,W.Rows{p,36n,W.Reserved{columns()},xs}},W.Entry{84n,17n,W.Long{n},W.Unknown{}}}

def owner(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: Memory) -> W.Slot:
  match mem:
    case At{+r,+p,+h}: W.Record{r,0n,W.frozen(cells(xs,n,At{r,p,h}),xs)}

# The arguments that a visit reads.
type Sought is Data:
  Sought{a: Nat, f: Nat, b: Nat, g: Nat, ordered: Bool, stable: Bool}

def rule(k: Sought) -> P.Rule:
  match k:
    case Sought{a,f,b,g,o,s}: P.Related{a,f,b,g,o,s}

# The locals at the start of a visit.
def ready(+r: W.Slot, +n: Nat, +k: Sought, +i: Nat, +ls: W.Locals) -> W.Locals:
  match k:
    case Sought{a,f,b,g,+o,+s}:
      W.SetAt{21n,W.get(ls,21n),W.SetAt{20n,W.Long{n},W.SetAt{19n,W.Long{i},W.SetAt{18n,W.get(ls,18n),W.SetAt{17n,W.get(ls,17n),W.SetAt{16n,W.get(ls,16n),W.SetAt{15n,W.Flag{False{}},W.SetAt{14n,W.Flag{s},W.SetAt{13n,W.Flag{o},W.SetAt{12n,W.get(ls,12n),W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.Flag{s},W.SetAt{7n,W.Flag{o},W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.Long{g},W.SetAt{4n,W.Long{b},W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.Long{f},W.SetAt{1n,W.Long{a},W.SetAt{0n,r,ls}}}}}}}}}}}}}}}}}}}}}}

# The locals after a visit has read its row and found it different.
def seen(+r: W.Slot, +i: Nat, +ls: W.Locals) -> W.Locals:
  match r:
    case W.Record{_,_,W.Cell{_,W.Header{h,W.Rows{+p,+stride,+cols,+xs}},_}}:
      W.SetAt{19n,W.Long{D.next(i)},W.SetAt{16n,W.row_pointer(p,stride,cols,xs,i),W.SetAt{22n,W.Rows{p,stride,cols,xs},
        W.SetAt{16n,W.Header{h,W.Rows{p,stride,cols,xs}},W.SetAt{21n,W.Long{i},ls}}}}}
    case _: ls

# The loop leaves at its end without a match, or leaves the function's
# outer block with one.
def out(f: W.Flow, +miss: S.Value, +hit: S.Value) -> S.Value:
  match f:
    case W.Jump{0n,_,end}: Bool.pick(S.Value,W.untouched(end),miss,S.Fault{})
    case W.Jump{1n,_,end}: Bool.pick(S.Value,W.untouched(end),hit,S.Fault{})
    case W.Fork{b,yes,no}: S.choose(S.bit(b),out(yes,miss,hit),out(no,miss,hit))
    case _: S.Fault{}

def rounds(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +mem: Memory, +k: Sought, +m: Nat, i: Nat, +ls: W.Locals, miss: S.Value, hit: S.Value) -> S.Value:
  out(I.run(n,ops(),ready(owner(xs,limit,mem),limit,k,i,ls),m),miss,hit)

def when(b: Bool, yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(b),yes,no)

# The two orders of the pairs, in the order of the compiled tests.
def reversed(o: Bool, e0: Bool, e1: Bool, e2: Bool, e3: Bool, +next: S.Value, hit: S.Value) -> S.Value:
  when(o,next,when(Bool.not(e0),next,when(Bool.not(e1),next,when(Bool.not(e2),next,when(Bool.not(e3),next,hit)))))

def direct(e0: Bool, e1: Bool, e2: Bool, e3: Bool, +other: S.Value, hit: S.Value) -> S.Value:
  when(Bool.not(e0),other,when(Bool.not(e1),other,when(Bool.not(e2),other,when(e3,hit,other))))

def compared(+row: List<&2,Nat>, k: Sought, +next: S.Value, +hit: S.Value) -> S.Value:
  match k:
    case Sought{+a,+f,+b,+g,+o,+s}:
      when(P.differs(S.cell(row,6n),o),next,
        when(Bool.pick(Bool,Nat.is_ne(S.cell(row,7n),0n),s,Bool.not(s)),
          direct(Nat.is_eq(S.cell(row,0n),a),Nat.is_eq(S.cell(row,1n),f),Nat.is_eq(S.cell(row,3n),b),Nat.is_eq(S.cell(row,4n),g),
            reversed(o,Nat.is_eq(S.cell(row,0n),b),Nat.is_eq(S.cell(row,1n),g),Nat.is_eq(S.cell(row,3n),a),Nat.is_eq(S.cell(row,4n),f),next,hit),hit),next))

def turn(past: Cmp, order: Cmp, +miss: S.Value, body: S.Value) -> S.Value:
  +order = order
  when(Cmp.is_ge(past),miss,when(Cmp.is_ge(order),S.Fault{},when(Cmp.is_lt(order),body,S.Fault{})))

def visit(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +k: Sought, +i: Nat, +miss: S.Value, +next: S.Value, +hit: S.Value) -> S.Value:
  turn(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),miss,compared(S.row_at(xs,i),k,next,hit))

def exhausted(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +mem: Memory, +k: Sought, +m: Nat, +i: Nat, +ls: W.Locals, +miss: S.Value, +hit: S.Value) ->
  {rounds(0n,xs,limit,mem,k,m,i,ls,miss,hit) == visit(xs,limit,k,i,miss,S.Fault{},hit) : S.Value}:
  match mem k:
    case At{r,p,h} Sought{a,f,b,g,True{},True{}}: {==}
    case At{r,p,h} Sought{a,f,b,g,True{},False{}}: {==}
    case At{r,p,h} Sought{a,f,b,g,False{},True{}}: {==}
    case At{r,p,h} Sought{a,f,b,g,False{},False{}}: {==}

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +mem: Memory, +k: Sought, +m: Nat, +i: Nat, +ls: W.Locals, +miss: S.Value, +hit: S.Value) ->
  {rounds(1n+n,xs,limit,mem,k,m,i,ls,miss,hit) == visit(xs,limit,k,i,miss,
    rounds(n,xs,limit,mem,k,m,D.next(i),seen(owner(xs,limit,mem),i,ready(owner(xs,limit,mem),limit,k,i,ls)),miss,hit),hit) : S.Value}:
  match mem k:
    case At{r,p,h} Sought{a,f,b,g,True{},True{}}: {==}
    case At{r,p,h} Sought{a,f,b,g,True{},False{}}: {==}
    case At{r,p,h} Sought{a,f,b,g,False{},True{}}: {==}
    case At{r,p,h} Sought{a,f,b,g,False{},False{}}: {==}

# The tests agree with the rule of the search.
def turned(o: Bool, e0: Bool, e1: Bool, e2: Bool, e3: Bool, +next: S.Value, +hit: S.Value) ->
  {reversed(o,e0,e1,e2,e3,next,hit) == when(Bool.and(Bool.not(o),Bool.and(e0,Bool.and(e1,Bool.and(e2,e3)))),hit,next) : S.Value}:
  match o e0 e1 e2 e3:
    case True{} _ _ _ _: {==}
    case False{} False{} _ _ _: {==}
    case False{} True{} False{} _ _: {==}
    case False{} True{} True{} False{} _: {==}
    case False{} True{} True{} True{} False{}: {==}
    case False{} True{} True{} True{} True{}: {==}

def straight(e0: Bool, e1: Bool, e2: Bool, e3: Bool, v: Bool, +next: S.Value, +hit: S.Value) ->
  {direct(e0,e1,e2,e3,when(v,hit,next),hit) == when(Bool.or(Bool.and(e0,Bool.and(e1,Bool.and(e2,e3))),v),hit,next) : S.Value}:
  match e0 e1 e2 e3:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def flagged(x: Bool, c: Bool, s: Bool, u: Bool, +next: S.Value, +hit: S.Value) ->
  {when(x,next,when(Bool.pick(Bool,c,s,Bool.not(s)),when(u,hit,next),next)) ==
   when(Bool.and(Bool.not(Bool.or(x,Bool.pick(Bool,c,Bool.not(s),s))),u),hit,next) : S.Value}:
  match x c s:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def agreed(+row: List<&2,Nat>, +k: Sought, +next: S.Value, +hit: S.Value) ->
  {compared(row,k,next,hit) == when(P.hit(rule(k),[],row),hit,next) : S.Value}:
  match k:
    case Sought{+a,+f,+b,+g,+o,+s}:
      +c0 = S.cell(row,0n)
      +c1 = S.cell(row,1n)
      +c3 = S.cell(row,3n)
      +c4 = S.cell(row,4n)
      +c = Nat.is_ne(S.cell(row,7n),0n)
      +x = P.differs(S.cell(row,6n),o)
      +v = Bool.and(Bool.not(o),P.joins(row,b,g,a,f))
      +now = compared(row,Sought{a,f,b,g,o,s},next,hit)
      %flagged(x,c,s,Bool.or(P.joins(row,a,f,b,g),v),next,hit) : {now == _ : S.Value}
      %straight(Nat.is_eq(c0,a),Nat.is_eq(c1,f),Nat.is_eq(c3,b),Nat.is_eq(c4,g),v,next,hit) :
        {now == when(x,next,when(Bool.pick(Bool,c,s,Bool.not(s)),_,next)) : S.Value}
      %turned(o,Nat.is_eq(c0,b),Nat.is_eq(c1,g),Nat.is_eq(c3,a),Nat.is_eq(c4,f),next,hit) :
        {now == when(x,next,when(Bool.pick(Bool,c,s,Bool.not(s)),direct(Nat.is_eq(c0,a),Nat.is_eq(c1,f),Nat.is_eq(c3,b),Nat.is_eq(c4,g),_,hit),next)) : S.Value}
      {==}

def settled(past: Cmp, order: Cmp, found: Bool, +more: S.Value, +miss: S.Value, +hit: S.Value) ->
  {turn(past,order,miss,when(found,hit,S.choose(more,hit,miss))) ==
   S.choose(S.choose(S.bit(Cmp.is_lt(past)),P.decide(Cmp.is_lt(order),found,more),S.bit(False{})),hit,miss) : S.Value}:
  match past order found:
    case EQ{} _ _: {==}
    case GT{} _ _: {==}
    case LT{} EQ{} _: {==}
    case LT{} GT{} _: {==}
    case LT{} LT{} True{}: {==}
    case LT{} LT{} False{}: {==}

def looked(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +k: Sought, +i: Nat, +more: S.Value, +miss: S.Value, +hit: S.Value) ->
  {visit(xs,limit,k,i,miss,S.choose(more,hit,miss),hit) ==
   S.choose(S.choose(S.bit(Cmp.is_lt(Z.compare(i,limit))),P.decide(Nat.is_lt(i,S.rows(xs)),P.hit(rule(k),[],S.row_at(xs,i)),more),S.bit(False{})),hit,miss) : S.Value}:
  +row = S.row_at(xs,i)
  +next = S.choose(more,hit,miss)
  %settled(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),P.hit(rule(k),[],row),more,miss,hit) : {visit(xs,limit,k,i,miss,next,hit) == _ : S.Value}
  %agreed(row,k,next,hit) : {visit(xs,limit,k,i,miss,next,hit) == turn(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),miss,_) : S.Value}
  {==}

# Any locals that keep the arguments and the index give the same answer.
def run(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +mem: Memory, +k: Sought, +m: Nat, +i: Nat, +ls: W.Locals, +miss: S.Value, +hit: S.Value) ->
  {rounds(n,xs,limit,mem,k,m,i,ls,miss,hit) == S.choose(P.find(rule(k),1n+n,S.Modulo{m},xs,limit,[],i),hit,miss) : S.Value}:
  match n:
    case 0n:
      %looked(xs,limit,k,i,S.Fault{},miss,hit) : {rounds(0n,xs,limit,mem,k,m,i,ls,miss,hit) == _ : S.Value}
      exhausted(xs,limit,mem,k,m,i,ls,miss,hit)
    case 1n+ +j:
      +r = owner(xs,limit,mem)
      +more = P.find(rule(k),1n+j,S.Modulo{m},xs,limit,[],D.next(i))
      %looked(xs,limit,k,i,more,miss,hit) : {rounds(1n+j,xs,limit,mem,k,m,i,ls,miss,hit) == _ : S.Value}
      %run(j,xs,limit,mem,k,m,D.next(i),seen(r,i,ready(r,limit,k,i,ls)),miss,hit) :
        {rounds(1n+j,xs,limit,mem,k,m,i,ls,miss,hit) == visit(xs,limit,k,i,miss,_,hit) : S.Value}
      advance(j,xs,limit,mem,k,m,i,ls,miss,hit)
