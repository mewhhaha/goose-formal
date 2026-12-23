import Base
import ./Backedge.bend as Edge
import ./Capture.bend as C
import ./Goose.bend as G
import ./Iteration.bend as I
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

# Keep the factor of the class count and the first cursor open, so that
# arithmetic on them is never computed.
def constant(+k: Nat, +z: Nat, i: W.Instr) -> W.Instr:
  match i:
    case W.Const64{3n}: W.Const64{k}
    case W.Const64{0n}: W.Const64{z}
    case other: other

def open(+k: Nat, +z: Nat, code: W.Code) -> W.Code:
  match code:
    case W.End{}: W.End{}
    case W.Step{i,tail}: W.Step{constant(k,z,i),open(k,z,tail)}
    case W.Call{i,n,f,tail}: W.Call{i,n,f,open(k,z,tail)}
    case W.Block{inner,tail}: W.Block{open(k,z,inner),open(k,z,tail)}
    case W.Loop{inner,tail}: W.Loop{open(k,z,inner),open(k,z,tail)}
    case W.IfVoid{yes,tail}: W.IfVoid{yes,open(k,z,tail)}
    case W.If64{yes,no,tail}: W.If64{yes,no,open(k,z,tail)}
    case other: other

def ops(+k: Nat) -> W.Code:
  open(k,0n,Edge.body(Target.code()))

def done() -> W.Code:
  W.Step{W.Get{9n},W.Step{W.WriteSP{},W.Step{W.Get{4n},W.End{}}}}

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  no : W.Code = W.Step{W.Boundary64{True{},0n},W.Step{W.Set{4n},W.Step{W.Br{0n},W.End{}}}}
  W.observe(W.limited(done(),W.leave(W.limited(no,W.leave(f),m,limit)),m,limit))

def rows(xs: List<&2,List<&2,Nat>>, d: Nat) -> W.Slot:
  W.Rows{d,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}

# An address in the record parameter is never added to a cursor.
def owner(address: Nat, fields: W.Slot) -> W.Slot:
  W.Record{address,0n,fields}

def table(frames: List<&2,List<&2,Nat>>, g: Nat) -> W.Slot:
  W.Rows{g,704n,W.Column{342n,39n,W.Word{},W.Column{358n,41n,W.Word{},W.Unknown{}}},frames}

# Locals 2 and 3 are the root and the slice. The loop keeps the class
# count in local 6, the length in local 7 and the cursor in local 5.
def ready(a: Nat, f: W.Slot, +xs: List<&2,List<&2,Nat>>, root: Nat, d: Nat, b: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.Long{S.rows(xs)},W.SetAt{6n,W.Long{b},W.SetAt{5n,W.Long{i},W.SetAt{4n,W.get(ls,4n),
    W.SetAt{3n,rows(xs,d),W.SetAt{2n,W.Long{root},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,owner(a,f),ls}}}}}}}}}

def run(+limit: Nat, n: Nat, +k: Nat, a: Nat, f: W.Slot, +xs: List<&2,List<&2,Nat>>, root: Nat, d: Nat, b: Nat, +m: Nat, i: Nat, ls: W.Locals) -> S.Value:
  finish(I.run(n,ops(k),ready(a,f,xs,root,d,b,i,ls),m),limit,m)

# Leaving the function with local 4 as its result.
def close(+limit: Nat, +m: Nat, +ls: W.Locals, saved: W.Slot) -> S.Value:
  W.observe(W.limited(W.Step{W.WriteSP{},W.Step{W.Get{4n},W.End{}}},W.push(saved,ls,W.EmptyStack{},W.Plain{W.Saved{}}),m,limit))

def copied(a: Nat, f: W.Slot, +xs: List<&2,List<&2,Nat>>, root: Nat, d: Nat, b: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{i},ready(a,f,xs,root,d,b,i,ls)}

def moved(a: Nat, f: W.Slot, +xs: List<&2,List<&2,Nat>>, root: Nat, d: Nat, b: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{S.sum(64n,i,1n)},copied(a,f,xs,root,d,b,i,ls)}

def one(+limit: Nat, +m: Nat, +k: Nat, +a: Nat, +f: W.Slot, +xs: List<&2,List<&2,Nat>>, +root: Nat, +d: Nat, +b: Nat, +i: Nat, +ls: W.Locals, again: S.Value) -> S.Value:
  +saved = W.get(ls,9n)
  +here = copied(a,f,xs,root,d,b,i,ls)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,S.rows(xs)))),close(limit,m,W.SetAt{4n,W.Limit{True{},0n},ready(a,f,xs,root,d,b,i,ls)},saved),
    S.choose(S.bit(Nat.is_lt(i,S.rows(xs))),
      S.choose(S.bit(Nat.is_ne(S.cell(S.row_at(xs,i),0n),root)),again,
        close(limit,m,W.SetAt{4n,W.Long{S.sum(64n,S.multiply(64n,k,b),i)},here},saved)),S.Fault{}))

def stop(+limit: Nat, +k: Nat, +a: Nat, +f: W.Slot, +xs: List<&2,List<&2,Nat>>, +root: Nat, +d: Nat, +b: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,0n,k,a,f,xs,root,d,b,m,i,ls) == one(limit,m,k,a,f,xs,root,d,b,i,ls,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +k: Nat, +a: Nat, +f: W.Slot, +xs: List<&2,List<&2,Nat>>, +root: Nat, +d: Nat, +b: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,k,a,f,xs,root,d,b,m,i,ls) ==
   one(limit,m,k,a,f,xs,root,d,b,i,ls,run(limit,n,k,a,f,xs,root,d,b,m,S.sum(64n,i,1n),moved(a,f,xs,root,d,b,i,ls))) : S.Value}:
  {==}

# The stack pointer in local 9 has not changed, so the function returns
# what the search put in local 4.
def finished(+limit: Nat, +m: Nat, +ls: W.Locals, +base: W.Locals, +n: Nat, kept: {W.get(base,9n) == W.Saved{} : W.Slot}) ->
  {close(limit,m,W.SetAt{4n,W.Long{n},ls},W.get(base,9n)) == S.word(n) : S.Value}:
  %Equal.sym(W.Slot,W.get(base,9n),W.Saved{},kept) : {close(limit,m,W.SetAt{4n,W.Long{n},ls},_) == S.word(n) : S.Value}
  {==}

def missed(+limit: Nat, +m: Nat, +ls: W.Locals, +base: W.Locals, kept: {W.get(base,9n) == W.Saved{} : W.Slot}) ->
  {close(limit,m,W.SetAt{4n,W.Limit{True{},0n},ls},W.get(base,9n)) == S.boundary(True{},0n) : S.Value}:
  %Equal.sym(W.Slot,W.get(base,9n),W.Saved{},kept) :
    {close(limit,m,W.SetAt{4n,W.Limit{True{},0n},ls},_) == S.boundary(True{},0n) : S.Value}
  {==}

def place(+k: Nat, +b: Nat, +i: Nat) -> Nat:
  S.sum(64n,S.multiply(64n,k,b),i)

def track(n: Nat, +k: Nat, +xs: List<&2,List<&2,Nat>>, +root: Nat, +b: Nat, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+j:
      P.turn(Cmp.is_lt(Z.compare(i,S.rows(xs))),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),root),
        S.word(place(k,b,i)),track(j,k,xs,root,b,S.sum(64n,i,1n)))

def choices(+order: Cmp, +inside: Bool, +same: Bool, +hit: S.Value, +again: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.boundary(True{},0n),S.choose(S.bit(inside),S.choose(S.bit(Bool.not(same)),again,hit),S.Fault{})) ==
   P.turn(Cmp.is_lt(order),inside,same,hit,again) : S.Value}:
  match order inside same:
    case LT{} True{} True{}: {==}
    case LT{} True{} False{}: {==}
    case LT{} False{} _: {==}
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

def routes(+order: Cmp, +inside: Bool, +same: Bool, +miss: S.Value, +hit: S.Value, +v: S.Value, +again: S.Value,
           a: {miss == S.boundary(True{},0n) : S.Value}, b: {hit == v : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),miss,S.choose(S.bit(inside),S.choose(S.bit(Bool.not(same)),again,hit),S.Fault{})) ==
   P.turn(Cmp.is_lt(order),inside,same,v,again) : S.Value}:
  %Equal.sym(S.Value,miss,S.boundary(True{},0n),a) :
    {S.choose(S.bit(Cmp.is_ge(order)),_,S.choose(S.bit(inside),S.choose(S.bit(Bool.not(same)),again,hit),S.Fault{})) ==
     P.turn(Cmp.is_lt(order),inside,same,v,again) : S.Value}
  %b : {S.choose(S.bit(Cmp.is_ge(order)),S.boundary(True{},0n),S.choose(S.bit(inside),S.choose(S.bit(Bool.not(same)),again,hit),S.Fault{})) ==
     P.turn(Cmp.is_lt(order),inside,same,_,again) : S.Value}
  choices(order,inside,same,hit,again)

def trip(+limit: Nat, +m: Nat, +k: Nat, +a: Nat, +f: W.Slot, +xs: List<&2,List<&2,Nat>>, +root: Nat, +d: Nat, +b: Nat, +i: Nat, +ls: W.Locals,
         +again: S.Value, +kept: {W.get(ls,9n) == W.Saved{} : W.Slot}) ->
  {one(limit,m,k,a,f,xs,root,d,b,i,ls,again) ==
   P.turn(Cmp.is_lt(Z.compare(i,S.rows(xs))),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),root),S.word(place(k,b,i)),again) : S.Value}:
  +before = ready(a,f,xs,root,d,b,i,ls)
  +here = copied(a,f,xs,root,d,b,i,ls)
  routes(Z.compare(i,S.rows(xs)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),root),
    close(limit,m,W.SetAt{4n,W.Limit{True{},0n},before},W.get(ls,9n)),
    close(limit,m,W.SetAt{4n,W.Long{place(k,b,i)},here},W.get(ls,9n)),S.word(place(k,b,i)),again,
    missed(limit,m,before,ls,kept),finished(limit,m,here,ls,place(k,b,i),kept))

def simulate(+limit: Nat, n: Nat, +k: Nat, +a: Nat, +f: W.Slot, +xs: List<&2,List<&2,Nat>>, +root: Nat, +d: Nat, +b: Nat, +m: Nat, +i: Nat, +ls: W.Locals,
             +kept: {W.get(ls,9n) == W.Saved{} : W.Slot}) ->
  {run(limit,n,k,a,f,xs,root,d,b,m,i,ls) == track(1n+n,k,xs,root,b,i) : S.Value}:
  match n:
    case 0n:
      %trip(limit,m,k,a,f,xs,root,d,b,i,ls,S.Fault{},kept) : {run(limit,0n,k,a,f,xs,root,d,b,m,i,ls) == _ : S.Value}
      stop(limit,k,a,f,xs,root,d,b,m,i,ls)
    case 1n+ +j:
      +next = moved(a,f,xs,root,d,b,i,ls)
      +rest = run(limit,j,k,a,f,xs,root,d,b,m,S.sum(64n,i,1n),next)
      %simulate(limit,j,k,a,f,xs,root,d,b,m,S.sum(64n,i,1n),next,kept) :
        {run(limit,1n+j,k,a,f,xs,root,d,b,m,i,ls) ==
         P.turn(Cmp.is_lt(Z.compare(i,S.rows(xs))),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),root),S.word(place(k,b,i)),_) : S.Value}
      %trip(limit,m,k,a,f,xs,root,d,b,i,ls,rest,kept) : {run(limit,1n+j,k,a,f,xs,root,d,b,m,i,ls) == _ : S.Value}
      step(limit,j,k,a,f,xs,root,d,b,m,i,ls)

def product(+k: Nat, +b: Nat, +i: Nat, +m: Nat) ->
  {S.word(place(k,b,i)) == P.plus(S.Modulo{m},P.groups(S.Modulo{m},k,S.word(b)),S.word(i)) : S.Value}:
  {==}

def tracked(n: Nat, +k: Nat, +xs: List<&2,List<&2,Nat>>, +root: Nat, +b: Nat, +i: Nat, +m: Nat) ->
  {track(n,k,xs,root,b,i) == P.search(n,k,S.Modulo{m},xs,root,S.word(b),i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      %tracked(j,k,xs,root,b,S.sum(64n,i,1n),m) :
        {track(1n+j,k,xs,root,b,i) ==
         P.turn(Cmp.is_lt(Z.compare(i,S.rows(xs))),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),root),
           P.plus(S.Modulo{m},P.groups(S.Modulo{m},k,S.word(b)),S.word(i)),_) : S.Value}
      {==}

# The entry reads two fields of one frame. Each read aborts and loads on
# its own test of the same index.
def fields(frames: List<&2,List<&2,Nat>>, g: Nat) -> W.Slot:
  W.Cell{256n,W.Inline{table(frames,g)},W.Unknown{}}

def entered(+frames: List<&2,List<&2,Nat>>, +g: Nat, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>, +d: Nat, +a: Nat) -> W.Locals:
  W.SetAt{3n,rows(xs,d),W.SetAt{2n,W.Long{root},W.SetAt{1n,W.Long{frame},W.SetAt{0n,owner(a,fields(frames,g)),W.BaseLocals{}}}}}

def begun(+frames: List<&2,List<&2,Nat>>, +g: Nat, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>, +d: Nat, +a: Nat, +z: Nat) -> W.Locals:
  +header : W.Slot = W.Record{a,256n,fields(frames,g)}
  +data = table(frames,g)
  +row = S.row_at(frames,frame)
  W.SetAt{7n,W.Long{S.rows(xs)},W.SetAt{5n,W.Long{z},W.SetAt{6n,W.Long{S.cell(row,41n)},W.SetAt{7n,W.Long{frame},W.SetAt{6n,data,W.SetAt{10n,header,
    W.SetAt{5n,W.Long{S.cell(row,39n)},W.SetAt{5n,data,W.SetAt{10n,header,W.SetAt{9n,W.Saved{},entered(frames,g,frame,root,xs,d,a)}}}}}}}}}}

def shape(+at: Cmp, below: Cmp, above: Cmp, own: S.Value, +found: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(at)),S.Fault{},S.choose(S.bit(Cmp.is_lt(at)),S.choose(S.bit(Cmp.is_lt(at)),
    S.choose(S.bit(Cmp.is_lt(below)),found,S.choose(S.bit(Cmp.is_ge(above)),found,own)),S.Fault{}),S.Fault{}))

def enter(+k: Nat, +z: Nat, +n: Nat, +frames: List<&2,List<&2,Nat>>, +g: Nat, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>, +d: Nat, +a: Nat, +m: Nat) ->
  {W.run_with(open(k,z,Target.code()),entered(frames,g,frame,root,xs,d,a),m,1n+n) ==
   shape(Nat.cmp(frame,S.rows(frames)),Z.compare(root,S.cell(S.row_at(frames,frame),39n)),
     Z.compare(root,S.sum(64n,S.cell(S.row_at(frames,frame),39n),S.multiply(64n,k,S.cell(S.row_at(frames,frame),41n)))),
     S.word(S.difference(64n,root,S.cell(S.row_at(frames,frame),39n))),
     run(1n+n,n,k,a,fields(frames,g),xs,root,d,S.cell(S.row_at(frames,frame),41n),m,z,begun(frames,g,frame,root,xs,d,a,z))) : S.Value}:
  +limit : Nat = 1n+n
  +ls = ready(a,fields(frames,g),xs,root,d,S.cell(S.row_at(frames,frame),41n),z,begun(frames,g,frame,root,xs,d,a,z))
  %I.ended_with(I.run(n,ops(k),ls,m),m,limit) :
    {W.run_with(open(k,z,Target.code()),entered(frames,g,frame,root,xs,d,a),m,1n+n) ==
     shape(Nat.cmp(frame,S.rows(frames)),Z.compare(root,S.cell(S.row_at(frames,frame),39n)),
       Z.compare(root,S.sum(64n,S.cell(S.row_at(frames,frame),39n),S.multiply(64n,k,S.cell(S.row_at(frames,frame),41n)))),
       S.word(S.difference(64n,root,S.cell(S.row_at(frames,frame),39n))),finish(_,limit,m)) : S.Value}
  {==}

def picked(+at: Cmp, +below: Cmp, +above: Cmp, +own: S.Value, +found: S.Value, +first: Nat, +base: Nat) ->
  {shape(at,below,above,own,found) ==
   S.seq(S.within(Cmp.is_lt(at),S.word(first)),S.seq(S.within(Cmp.is_lt(at),S.word(base)),
     S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(below)),S.bit(Cmp.is_lt(above))),own,found))) : S.Value}:
  match at below above:
    case EQ{} _ _: {==}
    case GT{} _ _: {==}
    case LT{} LT{} _: {==}
    case LT{} EQ{} LT{}: {==}
    case LT{} EQ{} EQ{}: {==}
    case LT{} EQ{} GT{}: {==}
    case LT{} GT{} LT{}: {==}
    case LT{} GT{} EQ{}: {==}
    case LT{} GT{} GT{}: {==}

# With the frame present, both fields are plain numbers.
def chosen(+k: Nat, +z: Nat, +at: Cmp, +xs: List<&2,List<&2,Nat>>, +root: Nat, +first: Nat, +base: Nat, +m: Nat) ->
  {S.seq(S.within(Cmp.is_lt(at),S.word(first)),S.seq(S.within(Cmp.is_lt(at),S.word(base)),
     S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(Z.compare(root,first))),S.bit(Cmp.is_lt(Z.compare(root,S.sum(64n,first,S.multiply(64n,k,base)))))),
       S.word(S.difference(64n,root,first)),P.search(1n+S.rows(xs),k,S.Modulo{m},xs,root,S.word(base),z)))) ==
   P.entry(k,z,S.Modulo{m},xs,root,S.within(Cmp.is_lt(at),S.word(first)),S.within(Cmp.is_lt(at),S.word(base))) : S.Value}:
  match at:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def machine(+k: Nat, +z: Nat, +frames: List<&2,List<&2,Nat>>, +g: Nat, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>, +d: Nat, +a: Nat, +m: Nat) ->
  {W.run_with(open(k,z,Target.code()),entered(frames,g,frame,root,xs,d,a),m,1n+S.rows(xs)) ==
   P.entry(k,z,S.Modulo{m},xs,root,S.within(Nat.is_lt(frame,S.rows(frames)),S.word(S.cell(S.row_at(frames,frame),39n))),
     S.within(Nat.is_lt(frame,S.rows(frames)),S.word(S.cell(S.row_at(frames,frame),41n)))) : S.Value}:
  +n = S.rows(xs)
  +limit : Nat = 1n+n
  +at = Nat.cmp(frame,S.rows(frames))
  +first = S.cell(S.row_at(frames,frame),39n)
  +base = S.cell(S.row_at(frames,frame),41n)
  +below = Z.compare(root,first)
  +above = Z.compare(root,S.sum(64n,first,S.multiply(64n,k,base)))
  +own = S.word(S.difference(64n,root,first))
  +f = fields(frames,g)
  +ls = begun(frames,g,frame,root,xs,d,a,z)
  %chosen(k,z,at,xs,root,first,base,m) :
    {W.run_with(open(k,z,Target.code()),entered(frames,g,frame,root,xs,d,a),m,limit) == _ : S.Value}
  %picked(at,below,above,own,P.search(limit,k,S.Modulo{m},xs,root,S.word(base),z),first,base) :
    {W.run_with(open(k,z,Target.code()),entered(frames,g,frame,root,xs,d,a),m,limit) == _ : S.Value}
  %tracked(limit,k,xs,root,base,z,m) :
    {W.run_with(open(k,z,Target.code()),entered(frames,g,frame,root,xs,d,a),m,limit) == shape(at,below,above,own,_) : S.Value}
  %simulate(limit,n,k,a,f,xs,root,d,base,m,z,ls,{==}) :
    {W.run_with(open(k,z,Target.code()),entered(frames,g,frame,root,xs,d,a),m,limit) == shape(at,below,above,own,_) : S.Value}
  enter(k,z,n,frames,g,frame,root,xs,d,a,m)

def joined(+k: Nat, +z: Nat, +frames: List<&2,List<&2,Nat>>, +g: Nat, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>, +d: Nat, +a: Nat, +m: Nat,
           +code: W.Code, +v: S.Value, same: {open(k,z,Target.code()) == code : W.Code},
           source: {v == P.entry(k,z,S.Modulo{m},xs,root,S.within(Nat.is_lt(frame,S.rows(frames)),S.word(S.cell(S.row_at(frames,frame),39n))),
             S.within(Nat.is_lt(frame,S.rows(frames)),S.word(S.cell(S.row_at(frames,frame),41n)))) : S.Value}) ->
  {W.run_with(code,entered(frames,g,frame,root,xs,d,a),m,1n+S.rows(xs)) == v : S.Value}:
  %Equal.sym(S.Value,v,P.entry(k,z,S.Modulo{m},xs,root,S.within(Nat.is_lt(frame,S.rows(frames)),S.word(S.cell(S.row_at(frames,frame),39n))),
      S.within(Nat.is_lt(frame,S.rows(frames)),S.word(S.cell(S.row_at(frames,frame),41n)))),source) :
    {W.run_with(code,entered(frames,g,frame,root,xs,d,a),m,1n+S.rows(xs)) == _ : S.Value}
  %same : {W.run_with(_,entered(frames,g,frame,root,xs,d,a),m,1n+S.rows(xs)) ==
    P.entry(k,z,S.Modulo{m},xs,root,S.within(Nat.is_lt(frame,S.rows(frames)),S.word(S.cell(S.row_at(frames,frame),39n))),
      S.within(Nat.is_lt(frame,S.rows(frames)),S.word(S.cell(S.row_at(frames,frame),41n)))) : S.Value}
  machine(k,z,frames,g,frame,root,xs,d,a,m)

# Stated for any code and answer, so that the real ones are not evaluated.
def spanned(+frames: List<&2,List<&2,Nat>>, +g: Nat, +frame: Nat, +root: Nat, +xs: List<&2,List<&2,Nat>>, +d: Nat, +a: Nat, +m: Nat, +code: W.Code, +v: S.Value,
            ok: {W.run_with(code,entered(frames,g,S.bits64(frame),S.bits64(root),xs,d,a),m,1n+S.rows(xs)) == v : S.Value}) ->
  {W.span(code,Target.inputs(frames,frame,root,xs,d,a,g),m,3n) == v : S.Value}:
  ok

def Target.execution(frames,frame,root,xs,d,a,g,m):
  +frames = frames
  +frame = frame
  +root = root
  +xs = xs
  +d = d
  +a = a
  +g = g
  +m = m
  +v = G.eval(C.tree(),C.inputs(frames,frame,root,xs),S.Modulo{m})
  spanned(frames,g,frame,root,xs,d,a,m,Target.code(),v,
    joined(3n,0n,frames,g,S.bits64(frame),S.bits64(root),xs,d,a,m,Target.code(),v,{==},P.source(frames,frame,root,xs,S.Modulo{m})))
