import Base
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Bounds.bend as A
import ./Residue.bend as R
import ./ListLinks.bend as L
import ./Sequence.bend as E
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Goose.bend as G
import ./DiagnosticWord.bend as U
import ./Fragments.bend as T

# Interpret a word history as a sequence of singleton rows. No property
# of the history is assumed, including which offsets were written last.
def row(n: Nat,+base: Nat,+cells: W.WordWrites) -> List<&2,List<&2,Nat>>:
  match n:
    case 0n: []
    case 1n+t: [W.word_value(Nat.mul(base,8n),cells)] <> row(t,1n+base,cells)

def table(cells: W.WordWrites) -> S.Value:
  S.table(row(65n,0n,cells))

def spot(j: Nat,base: Nat) -> Nat: Nat.mul(Nat.add(j,base),8n)

def fetch(n: Nat,j: Nat,+base: Nat,+cells: W.WordWrites,fit: Z.Below(j,n)) ->
  {S.cell(S.row_at(row(n,base,cells),j),0n) == W.word_value(spot(j,base),cells) : Nat}:
  match n j:
    case 0n 0n:
      match fit:
    case 0n 1n+d:
      match fit:
    case 1n+t 0n: {==}
    case 1n+t 1n+i:
      +i = i
      +t = t
      %A.right_succ(i,base) :
        {S.cell(S.row_at(row(t,1n+base,cells),i),0n) == W.word_value(Nat.mul(_,8n),cells) : Nat}
      fetch(t,i,1n+base,cells,fit)

def read(+j: Nat,+cells: W.WordWrites,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {S.column(S.Table{row(65n,0n,cells)},S.Pair{S.Word{j},S.Word{0n}}) ==
   S.word(W.word_value(Nat.mul(j,8n),cells)) : S.Value}:
  +got = S.word(S.cell(S.row_at(row(65n,0n,cells),j),0n))
  +expected = S.word(W.word_value(Nat.mul(j,8n),cells))
  %Equal.sym(Bool,Nat.is_lt(j,65n),True{},fit) : {S.within(_,got) == expected : S.Value}
  %A.right_zero(j) : {got == S.word(W.word_value(Nat.mul(_,8n),cells)) : S.Value}
  %fetch(65n,j,0n,cells,U.valid(j,fit)) : {got == S.word(_) : S.Value}
  {==}

def closed(n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n: Unit{}
    case 1n+t: closed(t)

def earlier(+base: Nat,i: Nat) -> Z.Below(base,Nat.add(1n+i,base)):
  match i:
    case 0n: closed(base)
    case 1n+t:
      +t = t
      A.weaken(base,Nat.add(1n+t,base),earlier(base,t))

def prefix(+base: Nat,+i: Nat,+v: Nat,+cells: W.WordWrites) ->
  {W.word_value(Nat.mul(base,8n),W.WordAt{spot(1n+i,base),v,cells}) ==
   W.word_value(Nat.mul(base,8n),cells) : Nat}:
  +index = Nat.add(1n+i,base)
  +at = Nat.mul(base,8n)
  +offset = Nat.mul(index,8n)
  +old = W.word_value(at,cells)
  %Equal.sym(Cmp,Nat.cmp(at,offset),LT{},O.less(at,offset,U.starts(base,index,earlier(base,i)))) :
    {Bool.pick(Nat,Cmp.is_eq(_),v,old) == old : Nat}
  {==}

def below(+x: Nat,+y: Nat,fit: {Nat.cmp(x,y) == LT{} : Cmp}) -> Z.Below(x,y):
  R.below(x,y,
    %Equal.sym(Cmp,Nat.cmp(x,y),LT{},fit) : A.Truth(Cmp.is_lt(_))
    Unit{})

def suffix(n: Nat,+base: Nat,+i: Nat,+v: Nat,+cells: W.WordWrites,fit: Z.Below(i,base)) ->
  {row(n,base,W.WordAt{Nat.mul(i,8n),v,cells}) == row(n,base,cells) : List<&2,List<&2,Nat>>}:
  match n:
    case 0n: {==}
    case 1n+t:
      +t = t
      +at = Nat.mul(base,8n)
      +offset = Nat.mul(i,8n)
      +lt = O.less(i,base,fit)
      +next : W.WordWrites = W.WordAt{offset,v,cells}
      +old = W.word_value(at,cells)
      %Equal.sym(Cmp,Nat.cmp(at,offset),GT{},O.greater(at,offset,U.starts(i,base,below(i,base,lt)))) :
        {[Bool.pick(Nat,Cmp.is_eq(_),v,old)] <> row(t,1n+base,next) ==
         [old] <> row(t,1n+base,cells) : List<&2,List<&2,Nat>>}
      %suffix(t,1n+base,i,v,cells,A.weaken(i,base,below(i,base,lt))) :
        {[old] <> row(t,1n+base,next) == [old] <> _ : List<&2,List<&2,Nat>>}
      {==}

def edit(n: Nat,j: Nat,+base: Nat,+cells: W.WordWrites,+v: Nat,fit: Z.Below(j,n)) ->
  {S.replaced(row(n,base,cells),j,0n,v) ==
   row(n,base,W.WordAt{spot(j,base),v,cells}) : List<&2,List<&2,Nat>>}:
  match n j:
    case 0n 0n:
      match fit:
    case 0n 1n+d:
      match fit:
    case 1n+t 0n:
      +t = t
      +at = Nat.mul(base,8n)
      +old = W.word_value(at,cells)
      +next : W.WordWrites = W.WordAt{at,v,cells}
      %Equal.sym(Bool,Nat.is_eq(at,at),True{},E.reflexive(at)) :
        {[v] <> row(t,1n+base,cells) ==
         [Bool.pick(Nat,_,v,old)] <> row(t,1n+base,next) : List<&2,List<&2,Nat>>}
      %suffix(t,1n+base,base,v,cells,closed(base)) :
        {[v] <> _ == [v] <> row(t,1n+base,next) : List<&2,List<&2,Nat>>}
      {==}
    case 1n+t 1n+i:
      +i = i
      +t = t
      +next : W.WordWrites = W.WordAt{spot(1n+i,base),v,cells}
      +old = W.word_value(Nat.mul(base,8n),cells)
      +after = S.replaced(row(t,1n+base,cells),i,0n,v)
      %Equal.sym(Nat,W.word_value(Nat.mul(base,8n),next),old,prefix(base,i,v,cells)) :
        {[old] <> after == [_] <> row(t,1n+base,next) : List<&2,List<&2,Nat>>}
      %A.right_succ(i,base) :
        {[old] <> after ==
         [old] <> row(t,1n+base,W.WordAt{Nat.mul(_,8n),v,cells}) : List<&2,List<&2,Nat>>}
      %edit(t,i,1n+base,cells,v,fit) : {[old] <> after == [old] <> _ : List<&2,List<&2,Nat>>}
      {==}

def write(+j: Nat,+cells: W.WordWrites,+v: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {S.set_row(row(65n,0n,cells),j,0n,v) == table(W.WordAt{Nat.mul(j,8n),v,cells}) : S.Value}:
  +before = row(65n,0n,cells)
  %A.right_zero(j) : {S.set_row(before,j,0n,v) == table(W.WordAt{Nat.mul(_,8n),v,cells}) : S.Value}
  %edit(65n,j,0n,cells,v,U.valid(j,fit)) : {S.set_row(before,j,0n,v) == S.table(_) : S.Value}
  L.allowed(before,j,0n,v,fit)

# The repeated initializers project into Goose's checked table creation.
def init_a(m: Nat) -> {G.eval(T.prev2(),G.EmptyEnv{},S.Modulo{m}) == table(W.AllZero{}) : S.Value}: {==}
def init_b(m: Nat) -> {G.eval(T.prev(),G.EmptyEnv{},S.Modulo{m}) == table(W.AllZero{}) : S.Value}: {==}
def init_c(m: Nat) -> {G.eval(T.curr(),G.EmptyEnv{},S.Modulo{m}) == table(W.AllZero{}) : S.Value}: {==}

def arrays(a: W.WordWrites,b: W.WordWrites,c: W.WordWrites) -> G.Env:
  G.Bind{6n,table(a),G.Bind{7n,table(b),G.Bind{8n,table(c),G.EmptyEnv{}}}}

def seed_a(+j: Nat,+a: W.WordWrites,b: W.WordWrites,c: W.WordWrites,m: Nat,
           +fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {G.eval(T.seed_prev2(),G.Bind{9n,S.word(j),arrays(a,b,c)},S.Modulo{m}) ==
   table(W.WordAt{Nat.mul(j,8n),j,a}) : S.Value}:
  write(j,a,j,fit)

def seed_b(+j: Nat,a: W.WordWrites,+b: W.WordWrites,c: W.WordWrites,m: Nat,
           +fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {G.eval(T.seed_prev(),G.Bind{9n,S.word(j),arrays(a,b,c)},S.Modulo{m}) ==
   table(W.WordAt{Nat.mul(j,8n),j,b}) : S.Value}:
  write(j,b,j,fit)

def start(+i: Nat,a: W.WordWrites,b: W.WordWrites,+c: W.WordWrites,m: Nat) ->
  {G.eval(T.start(),G.Bind{10n,S.word(i),arrays(a,b,c)},S.Modulo{m}) == table(W.WordAt{0n,i,c}) : S.Value}:
  write(0n,c,i,{==})

def save(+j: Nat,+v: Nat,a: W.WordWrites,b: W.WordWrites,+c: W.WordWrites,m: Nat,
         +fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {G.eval(T.save(),G.Bind{14n,S.word(j),G.Bind{17n,S.word(v),arrays(a,b,c)}},S.Modulo{m}) ==
   table(W.WordAt{Nat.mul(j,8n),v,c}) : S.Value}:
  write(j,c,v,fit)

def put(j: Nat,dst: W.WordWrites,source: S.Value) -> S.Value:
  S.apply(~S.revise,table(dst),S.apply(~S.pair,S.word(j),S.apply(~S.pair,S.word(0n),source)))

def get(j: Nat,cells: W.WordWrites) -> S.Value:
  S.column(S.Table{row(65n,0n,cells)},S.Pair{S.Word{j},S.Word{0n}})

def copy(+j: Nat,+dst: W.WordWrites,+src: W.WordWrites,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {put(j,dst,get(j,src)) == table(W.WordAt{Nat.mul(j,8n),W.word_value(Nat.mul(j,8n),src),dst}) : S.Value}:
  +off = Nat.mul(j,8n)
  +v = W.word_value(off,src)
  %Equal.sym(S.Value,get(j,src),S.word(v),read(j,src,fit)) :
    {put(j,dst,_) == table(W.WordAt{off,v,dst}) : S.Value}
  write(j,dst,v,fit)

def rotate_a(+j: Nat,+a: W.WordWrites,+b: W.WordWrites,c: W.WordWrites,m: Nat,
             +fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {G.eval(T.rotate_prev2(),G.Bind{18n,S.word(j),arrays(a,b,c)},S.Modulo{m}) ==
   table(W.WordAt{Nat.mul(j,8n),W.word_value(Nat.mul(j,8n),b),a}) : S.Value}:
  copy(j,a,b,fit)

def rotate_b(+j: Nat,a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,m: Nat,
             +fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {G.eval(T.rotate_prev(),G.Bind{18n,S.word(j),arrays(a,b,c)},S.Modulo{m}) ==
   table(W.WordAt{Nat.mul(j,8n),W.word_value(Nat.mul(j,8n),c),b}) : S.Value}:
  copy(j,b,c,fit)

def answer(+n: Nat,a: W.WordWrites,+b: W.WordWrites,c: W.WordWrites,m: Nat,
           +fit: {Nat.is_lt(n,65n) == True{} : Bool}) ->
  {G.eval(T.answer(),G.Bind{4n,S.word(n),arrays(a,b,c)},S.Modulo{m}) ==
   S.word(W.word_value(Nat.mul(n,8n),b)) : S.Value}:
  read(n,b,fit)

# Read the entire requested row out of a successful machine state.
# Failure, a short span and a different frame all yield a source fault.
def unpack(x: Maybe<&2,W.WordWrites>) -> S.Value:
  match x:
    case None{}: S.Fault{}
    case Some{cells}: table(cells)

def view(at: Nat,x: Maybe<&2,W.State>) -> S.Value:
  match x:
    case Some{W.Copying{W.Saved{},size,W.ScratchWords{rows}}}:
      Bool.pick(S.Value,Nat.is_eq(size,3120n),
        unpack(W.snapshot_span(at,520n,rows)),S.Fault{})
    case _: S.Fault{}
