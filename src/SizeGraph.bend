import Base
import ./Semantics.bend as S
import ./SizeFrame.bend as F
import ./SizeClass.bend as D
import ./Requires.bend as Q
import ./Capture.bend as C
import ./Goose.bend as G

# The ordinals are checked against the projection in Requires.entry.
def shape() -> S.Layout:
  S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n}

def valid(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Bool:
  S.layout(s,shape(),xs,ys,D.index(at))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  valid(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,D.At{i})

def contract(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(allowed(xs,ys,S.bits64(i))) : S.Value}:
  {==}

# Carry one reusable equality for the whole visit. Each new probe
# can then use the frame theorem at the required row and column.
type Change is Data:
  Run{plan: S.Schedule, policy: S.Policy, cursor: D.Cursor, initial: D.Class}
  Write{key: Nat, value: D.Class}

def reply(op: Change,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> D.Reply:
  match op:
    case Run{s,p,at,a}: D.run(s,p,xs,ys,at,a)
    case Write{i,+c}: D.Sized{c,D.changed(ys,i,c)}

def holds(+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+q: F.Probe,
          ok: {F.stable(q) == True{} : Bool}) -> F.Held(q,F.read(q,ys),reply(op,xs,ys)):
  match op:
    case Run{s,p,at,a}: F.frame(s,q,p,xs,ys,at,a,ok)
    case Write{i,c}: F.changed(q,ys,i,c,ok)

def read(+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+c: D.Class,+q: F.Probe,
         done: {reply(op,xs,ys) == D.Sized{c,zs} : D.Reply},
         ok: {F.stable(q) == True{} : Bool}) ->
  {F.read(q,zs) == F.read(q,ys) : Nat}:
  %done : F.Held(q,F.read(q,ys),_)
  holds(op,xs,ys,q,ok)

def head(+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+c: D.Class,+i: Nat,
         +done: {reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {S.layout_head(shape(),xs,S.row_at(zs,i)) == S.layout_head(shape(),xs,S.row_at(ys,i)) : S.Value}:
  +row = S.row_at(zs,i)
  +d = S.cell(row,3n)
  +r = S.layout_head(shape(),xs,S.row_at(ys,i))
  %Equal.sym(Nat,S.cell(row,0n),S.cell(S.row_at(ys,i),0n),read(op,xs,ys,zs,c,F.Cell{i,0n},done,{==})) :
    {S.field_head(xs,_,8n,9n,d,4n) == r : S.Value}
  %Equal.sym(Nat,d,S.cell(S.row_at(ys,i),3n),read(op,xs,ys,zs,c,F.Cell{i,3n},done,{==})) :
    {S.field_head(xs,S.cell(S.row_at(ys,i),0n),8n,9n,_,4n) == r : S.Value}
  {==}

def link(+xs: List<&2,List<&2,Nat>>, +i: Nat, child: Bool, tail: Bool) -> Bool:
  +sub = Bool.pick(Bool,D.active(S.row_at(xs,i)),child,True{})
  Bool.pick(Bool,D.nonnegative(i),Bool.and(Nat.is_lt(i,S.rows(xs)),Bool.and(sub,tail)),True{})

def cursor(+t: Bool,+b: Bool,+n: Nat) ->
  {Bool.pick(S.Value,t,Bool.pick(S.Value,b,S.word(n),S.Fault{}),S.boundary(True{},0n)) ==
   D.index(Bool.pick(D.Cursor,t,Bool.pick(D.Cursor,b,D.At{n},D.Outside{}),D.NoFields{})) : S.Value}:
  match t b:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def start(xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> D.Cursor:
  D.first(xs,S.cell(row,0n),S.cell(row,3n))

def index(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) ->
  {S.layout_head(shape(),xs,row) == D.index(start(xs,row)) : S.Value}:
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +t = Bool.and(Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),D.nonnegative(d))
  cursor(t,Nat.is_lt(d,S.rows(xs)),D.wide(S.row_at(xs,d),4n))

def preserve(+s: S.Schedule,+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +zs: List<&2,List<&2,Nat>>,+c: D.Class,+at: D.Cursor,
             +done: {reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {valid(s,xs,zs,at) == valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{+fields} D.At{+i}:
      +first = S.layout_head(shape(),xs,S.row_at(ys,i))
      +later = S.layout_head(shape(),xs,S.row_at(zs,i))
      +ok = S.layout(fields,shape(),xs,ys,first)
      +target = S.layout_key(i,S.rows(ys),ok)
      %Equal.sym(Nat,S.rows(zs),S.rows(ys),read(op,xs,ys,zs,c,F.Count{},done,{==})) :
        {S.layout_key(i,_,S.layout(fields,shape(),xs,zs,later)) == target : Bool}
      %Equal.sym(S.Value,later,first,head(op,xs,ys,zs,c,i,done)) :
        {S.layout_key(i,S.rows(ys),S.layout(fields,shape(),xs,zs,_)) == target : Bool}
      +j = start(xs,S.row_at(ys,i))
      %Equal.sym(S.Value,first,D.index(j),index(xs,S.row_at(ys,i))) :
        {S.layout_key(i,S.rows(ys),S.layout(fields,shape(),xs,zs,_)) ==
         S.layout_key(i,S.rows(ys),S.layout(fields,shape(),xs,ys,_)) : Bool}
      %preserve(fields,op,xs,ys,zs,c,j,done) :
        {S.layout_key(i,S.rows(ys),valid(fields,xs,zs,j)) == S.layout_key(i,S.rows(ys),_) : Bool}
      {==}
    case S.Visit{+sub,+rest} D.At{+i}:
      +row = S.row_at(xs,i)
      +key = S.word(D.wide(row,10n))
      +j = S.word(D.wide(row,6n))
      +left = S.layout(sub,shape(),xs,zs,key)
      +right = S.layout(rest,shape(),xs,zs,j)
      %preserve(sub,op,xs,ys,zs,c,D.At{D.wide(row,10n)},done) :
        {link(xs,i,left,right) == link(xs,i,_,S.layout(rest,shape(),xs,ys,j)) : Bool}
      %preserve(rest,op,xs,ys,zs,c,D.At{D.wide(row,6n)},done) :
        {link(xs,i,left,right) == link(xs,i,left,_) : Bool}
      {==}
    case S.Query{_} D.Outside{}: {==}
    case S.Query{_} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def after(+s: S.Schedule,+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+c: D.Class,+at: D.Cursor,
          done: {reply(op,xs,ys) == D.Sized{c,zs} : D.Reply},
          ok: {valid(s,xs,ys,at) == True{} : Bool}) ->
  {valid(s,xs,zs,at) == True{} : Bool}:
  Equal.trans(Bool,valid(s,xs,zs,at),valid(s,xs,ys,at),True{},
    preserve(s,op,xs,ys,zs,c,at,done),ok)

def invariant(+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +zs: List<&2,List<&2,Nat>>,+c: D.Class,+i: Nat,
              +done: {reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {allowed(xs,zs,i) == allowed(xs,ys,i) : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),read(op,xs,ys,zs,c,F.Count{},done,{==})) :
    {valid(S.schedule(1n+_,1n+S.rows(xs)),xs,zs,D.At{i}) == allowed(xs,ys,i) : Bool}
  preserve(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),op,xs,ys,zs,c,D.At{i},done)
