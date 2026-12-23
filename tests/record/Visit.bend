import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Bounds.bend as A
import ./PagedEntry.bend as Same
import ./Target.bend as T
import ./Compare.bend as C

# One call: the program p with its text, message bytes and source table,
# the diagnostic table, and the other arguments. Every address is
# arbitrary. The last cells of p and the last source columns are too.
type Site is Data:
  Site{owner: Nat, text_at: Nat, text: List<&2,Nat>, bytes_at: Nat, messages: List<&2,Nat>,
    files_at: Nat, files_data: Nat, more: W.Slot, sources: List<&2,List<&2,Nat>>, others: W.Slot,
    table_at: Nat, rows_at: Nat, rows: List<&2,List<&2,Nat>>, source: Nat, start: Nat, end: Nat,
    message_at: Nat, message: List<&2,Nat>, severity: Nat}

def owner(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: owner

def text_at(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: text_at

def text(s: Site) -> List<&2,Nat>:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: text

def bytes_at(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: bytes_at

def messages(s: Site) -> List<&2,Nat>:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: messages

def files_at(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: files_at

def files_data(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: files_data

def more(s: Site) -> W.Slot:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: more

def sources(s: Site) -> List<&2,List<&2,Nat>>:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: sources

def others(s: Site) -> W.Slot:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: others

def table_at(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: table_at

def rows_at(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: rows_at

def rows(s: Site) -> List<&2,List<&2,Nat>>:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: rows

def source(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: source

def start(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: start

def end(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: end

def message_at(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: message_at

def message(s: Site) -> List<&2,Nat>:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: message

def severity(s: Site) -> Nat:
  match s:
    case Site{owner,text_at,text,bytes_at,messages,files_at,files_data,more,sources,others,table_at,rows_at,rows,source,start,end,message_at,message,severity}: severity

def word(+i: Nat,+rest: W.Slot) -> W.Slot: W.Column{Nat.mul(8n,i),i,W.Word{},rest}
def cols() -> W.Slot: word(0n,word(1n,word(2n,word(3n,word(4n,word(5n,word(6n,word(7n,W.Unknown{}))))))))
def table(+s: Site) -> W.Slot: W.Header{table_at(s),W.Rows{rows_at(s),64n,cols(),rows(s)}}
def view(+e: Nat,+msg: List<&2,Nat>) -> W.Slot: W.Packed{e,S.count(msg),msg}
def argument(+s: Site) -> W.Slot: view(message_at(s),message(s))

# A source row starts with two words for its path. Its text starts at
# offset 16. The remaining columns are arbitrary.
def files(+s: Site) -> W.Slot:
  W.Rows{files_data(s),65n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},more(s)}}},sources(s)}

def rest(+s: Site) -> W.Slot: W.Cell{8n,W.Header{files_at(s),files(s)},others(s)}
def program(+s: Site) -> W.Slot:
  W.Record{owner(s),0n,W.Cell{0n,W.Header{text_at(s),W.Packed{text_at(s),S.count(text(s)),text(s)}},
    W.Cell{4n,W.Header{bytes_at(s),W.Packed{bytes_at(s),S.count(messages(s)),messages(s)}},rest(s)}}}

def held(+j: Nat,+p: W.Slot,+k: Nat,+src: Nat,+start: Nat,+msg: W.Slot,+rows: List<&2,List<&2,Nat>>,+dest: W.Slot,+until: W.Slot,+level: W.Slot,+base: W.Slot,
    +i: Nat,+o: W.Locals) -> W.Slot:
  Bool.pick(W.Slot,Nat.is_eq(j,1n),dest,Bool.pick(W.Slot,Nat.is_eq(j,4n),until,Bool.pick(W.Slot,Nat.is_eq(j,6n),level,Bool.pick(W.Slot,Nat.is_eq(j,8n),base,
  Bool.pick(W.Slot,Nat.is_eq(j,0n),p,Bool.pick(W.Slot,Nat.is_eq(j,2n),W.Long{src},Bool.pick(W.Slot,Nat.is_eq(j,3n),W.Long{start},
   Bool.pick(W.Slot,Nat.is_eq(j,5n),msg,Bool.pick(W.Slot,Nat.is_eq(j,9n),W.Frame{0n},Bool.pick(W.Slot,Nat.is_eq(j,10n),W.RowBase{k,64n,cols(),rows},
   Bool.pick(W.Slot,Nat.is_eq(j,15n),W.Long{i},Bool.pick(W.Slot,Nat.is_eq(j,16n),W.Long{S.rows(rows)},W.get(o,j)))))))))))))

def filled(n: Nat,+p: W.Slot,+k: Nat,+src: Nat,+start: Nat,+msg: W.Slot,+rows: List<&2,List<&2,Nat>>,+dest: W.Slot,+until: W.Slot,+level: W.Slot,
    +base: W.Slot,+i: Nat,+o: W.Locals) -> W.Locals:
  match n:
    case 0n: o
    case 1n+j:
      +j = j
      W.SetAt{j,held(j,p,k,src,start,msg,rows,dest,until,level,base,i,o),filled(j,p,k,src,start,msg,rows,dest,until,level,base,i,o)}

def run(+c: W.Code,+f: W.Flow,+m: Nat) -> W.Flow: W.limited_in(c,f,m,0n,128n)

def cell(+rows: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat) -> Nat: S.cell(S.row_at(rows,i),j)
def off(+rows: List<&2,List<&2,Nat>>,+i: Nat) -> Nat: cell(rows,i,5n)
def stop(+rows: List<&2,List<&2,Nat>>,+i: Nat) -> Nat: S.sum(64n,cell(rows,i,5n),cell(rows,i,6n))
def size(+rows: List<&2,List<&2,Nat>>,+i: Nat) -> Nat: S.difference(64n,stop(rows,i),off(rows,i))

def put(+c: Nat,+rows: List<&2,List<&2,Nat>>,+i: Nat,+rest: W.Slot) -> W.Slot:
  W.Cell{Nat.mul(8n,c),W.Long{cell(rows,i,c)},rest}

def copy(+rows: List<&2,List<&2,Nat>>,+i: Nat) -> W.Slot:
  put(0n,rows,i,put(1n,rows,i,put(2n,rows,i,put(3n,rows,i,put(4n,rows,i,put(5n,rows,i,put(6n,rows,i,put(7n,rows,i,W.Unknown{}))))))))

def copying(+row: W.Slot) -> W.State: W.Copying{W.Saved{},128n,row}

def frame(+s: Site,+i: Nat,+o: W.Locals) -> W.Locals:
  filled(17n,program(s),rows_at(s),source(s),start(s),argument(s),rows(s),table(s),W.Long{end(s)},W.Long{severity(s)},W.Frame{0n},i,o)

# After the copy, after both bounds are read, and after the view is made.
def copied(+s: Site,+i: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{12n,W.Record{Nat.add(rows_at(s),Nat.mul(i,64n)),0n,W.RowData{64n,copy(rows(s),i)}},W.SetAt{11n,W.Frame{0n},frame(s,i,o)}}

def cut(+s: Site,+i: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Flag{False{}},W.SetAt{17n,argument(s),W.SetAt{14n,W.Region{bytes_at(s),off(rows(s),i),size(rows(s),i),messages(s)},
    W.SetAt{18n,W.Long{stop(rows(s),i)},W.SetAt{17n,W.Long{off(rows(s),i)},W.SetAt{14n,W.Packed{bytes_at(s),S.count(messages(s)),messages(s)},
    W.SetAt{11n,W.Header{bytes_at(s),W.Packed{bytes_at(s),S.count(messages(s)),messages(s)}},copied(s,i,o)}}}}}}}

def begun(+s: Site,+i: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{18n,W.Index{0n,size(rows(s),i)},W.SetAt{12n,W.Address{bytes_at(s),off(rows(s),i),messages(s)},W.SetAt{19n,W.Length{size(rows(s),i)},
      W.SetAt{18n,W.Long{0n},cut(s,i,o)}}}}

def moved(+i: Nat,+ls: W.Locals) -> W.Locals: W.SetAt{15n,W.Long{S.sum(64n,i,1n)},ls}

# What the visit does with the result of the inner comparison.
def after(+f: W.Flow,+m: Nat) -> W.Flow:
  F.path(run(T.advance(),W.leave(W.leave(run(T.tested(),W.leave(run(T.result(),W.leave(run(T.matched(),W.leave(run(W.End{},f,m)),m)),m)),m))),m))

def pick(ended: Bool,here: Bool,source: Bool,begins: Bool,bad: Bool,fits: Bool,long: Bool,
         last: W.Flow,+apart: W.Flow,uneven: W.Flow,looked: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,ended,last,Bool.pick(W.Flow,here,Bool.pick(W.Flow,source,Bool.pick(W.Flow,begins,
    Bool.pick(W.Flow,bad,W.Trap{},Bool.pick(W.Flow,fits,Bool.pick(W.Flow,long,looked,uneven),W.Trap{})),apart),apart),W.Trap{}))

def compared(+a: Nat,+msgs: List<&2,Nat>,+e: Nat,+msg: List<&2,Nat>,+rows: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) -> W.Flow:
  W.rounds(size(rows,i),T.bytes(),W.scheduled(size(rows,i),T.bytes(),C.at(a,off(rows,i),msgs,e,S.count(msg),msg,0n,size(rows,i),ls),
      copying(copy(rows,i)),m),m)

def outcome(+s: Site,+i: Nat,+o: W.Locals,+row: W.Slot,+m: Nat) -> W.Flow:
  pick(Nat.is_ge(i,S.rows(rows(s))),Nat.is_lt(i,S.rows(rows(s))),Nat.is_eq(cell(rows(s),i,0n),source(s)),Nat.is_eq(cell(rows(s),i,1n),start(s)),
    Bool.or(W.greater(off(rows(s),i),stop(rows(s),i)),W.greater(stop(rows(s),i),S.count(messages(s)))),
    Nat.is_le(Nat.add(off(rows(s),i),size(rows(s),i)),S.count(messages(s))),Nat.is_eq(size(rows(s),i),S.count(message(s))),
    W.Jump{1n,frame(s,i,o),copying(row)},
    W.Jump{0n,moved(i,copied(s,i,o)),copying(copy(rows(s),i))},
    W.Jump{0n,moved(i,W.SetAt{7n,W.Flag{False{}},cut(s,i,o)}),copying(copy(rows(s),i))},
    after(compared(bytes_at(s),messages(s),message_at(s),message(s),rows(s),i,begun(s,i,o),m),m))

def step(n: Nat,body: W.Code,ls: W.Locals,st: W.State,m: Nat) -> W.Flow:
  match n:
    case 0n: run(body,W.Run{ls,W.EmptyStack{},st},m)
    case 1n+k: run(body,W.Run{ls,W.EmptyStack{},st},m)

def turn(+n: Nat,+s: Site,+i: Nat,+o: W.Locals,+row: W.Slot,+m: Nat) ->
  {F.path(step(n,T.visit(),frame(s,i,o),copying(row),m)) == outcome(s,i,o,row,m) : W.Flow}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def value(+ls: W.Locals,+j: Nat,+v: W.Slot) -> Type: {W.get(ls,j) == v : W.Slot}

# A match sets the result and leaves the search.
def found(+ls: W.Locals,+st: W.State,+m: Nat,h: value(ls,11n,W.Flag{False{}})) ->
  {after(W.Jump{0n,ls,st},m) == W.Jump{2n,W.SetAt{7n,W.Flag{True{}},ls},st} : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,11n),W.Flag{False{}},h) :
    {F.path(run(T.advance(),W.leave(W.leave(run(T.tested(),W.leave(run(T.result(),W.leave(run(W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}},
      W.push(_,W.SetAt{7n,W.Flag{True{}},ls},W.EmptyStack{},st),m)),m)),m))),m)) == W.Jump{2n,W.SetAt{7n,W.Flag{True{}},ls},st} : W.Flow}
  {==}

# A mismatch moves to the next row.
def missed(+ls: W.Locals,+i: Nat,+q: Nat,+cells: W.Slot,+row: W.Slot,+m: Nat,h: value(ls,15n,W.Long{i}),g: value(ls,0n,W.Record{q,0n,cells})) ->
  {after(W.Jump{1n,W.SetAt{7n,W.Flag{False{}},ls},copying(row)},m) == W.Jump{0n,moved(i,W.SetAt{7n,W.Flag{False{}},ls}),copying(row)} : W.Flow}:
  +want : W.Flow = W.Jump{0n,moved(i,W.SetAt{7n,W.Flag{False{}},ls}),copying(row)}
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{i},h) :
    {F.path(run(W.Step{W.Const64{1n},W.Step{W.Add64{},W.Step{W.Set{15n},W.Step{W.Br{0n},W.End{}}}}},
      W.push(_,W.SetAt{7n,W.Flag{False{}},ls},W.EmptyStack{},copying(row)),m)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),W.Record{q,0n,cells},g) :
    {F.path(run(W.Step{W.Set{15n},W.Step{W.Br{0n},W.End{}}},
      W.add64(i,1n,_,W.SetAt{7n,W.Flag{False{}},ls},W.EmptyStack{},copying(row)),m)) == want : W.Flow}
  {==}

# Choosing the taken branch first does not change what follows.
def run_by(+c: W.Code,+x: W.Flow,+y: W.Flow,+m: Nat,ok: {F.path(x) == F.path(y) : W.Flow}) ->
  {F.path(run(c,x,m)) == F.path(run(c,y,m)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(run(c,x,m)),F.path(run(c,F.path(x),m)),F.through_limit(c,x,m,128n,0n)) : {_ == F.path(run(c,y,m)) : W.Flow}
  %Equal.sym(W.Flow,F.path(run(c,y,m)),F.path(run(c,F.path(y),m)),F.through_limit(c,y,m,128n,0n)) : {F.path(run(c,F.path(x),m)) == _ : W.Flow}
  %ok : {F.path(run(c,F.path(x),m)) == F.path(run(c,_,m)) : W.Flow}
  {==}

def leave_by(+x: W.Flow,+y: W.Flow,ok: {F.path(x) == F.path(y) : W.Flow}) -> {F.path(W.leave(x)) == F.path(W.leave(y)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(W.leave(x)),F.path(W.leave(F.path(x))),F.leaving(x)) : {_ == F.path(W.leave(y)) : W.Flow}
  %Equal.sym(W.Flow,F.path(W.leave(y)),F.path(W.leave(F.path(y))),F.leaving(y)) : {F.path(W.leave(F.path(x))) == _ : W.Flow}
  %ok : {F.path(W.leave(F.path(x))) == F.path(W.leave(_)) : W.Flow}
  {==}

def inside(+c: W.Code,+x: W.Flow,+y: W.Flow,+m: Nat,ok: {F.path(x) == F.path(y) : W.Flow}) ->
  {F.path(run(c,W.leave(x),m)) == F.path(run(c,W.leave(y),m)) : W.Flow}:
  run_by(c,W.leave(x),W.leave(y),m,leave_by(x,y,ok))

def after_by(+x: W.Flow,+y: W.Flow,+m: Nat,ok: {F.path(x) == F.path(y) : W.Flow}) -> {after(x,m) == after(y,m) : W.Flow}:
  +x0 = run(W.End{},x,m)
  +y0 = run(W.End{},y,m)
  +x1 = run(T.matched(),W.leave(x0),m)
  +y1 = run(T.matched(),W.leave(y0),m)
  +x2 = run(T.result(),W.leave(x1),m)
  +y2 = run(T.result(),W.leave(y1),m)
  +x3 = run(T.tested(),W.leave(x2),m)
  +y3 = run(T.tested(),W.leave(y2),m)
  inside(T.advance(),W.leave(x3),W.leave(y3),m,leave_by(x3,y3,inside(T.tested(),x2,y2,m,inside(T.result(),x1,y1,m,inside(T.matched(),x0,y0,m,
      run_by(W.End{},x,y,m,ok))))))

def settled(+b: Bool,+ls: W.Locals,+st: W.State) -> {F.path(C.leaves(b,ls,st)) == C.leaves(b,ls,st) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def within(+x: Nat,+y: Nat,ok: {Nat.is_le(x,y) == True{} : Bool}) -> {Nat.is_lt(x,1n+y) == True{} : Bool}:
  match x y:
    case 0n _: {==}
    case 1n 0n: ok
    case 2n+j 0n: ok
    case 1n+ +j 1n+ +l: within(j,l,ok)

def self(n: Nat) -> {Nat.is_le(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+j: self(j)

def agrees(+s: Site,+i: Nat,+o: W.Locals) -> Bool:
  C.agree(size(rows(s),i),messages(s),off(rows(s),i),message(s),0n)

def ended(+s: Site,+i: Nat,+o: W.Locals) -> W.Locals:
  C.final(size(rows(s),i),bytes_at(s),off(rows(s),i),messages(s),message_at(s),S.count(message(s)),message(s),0n,size(rows(s),i),begun(s,i,o))

# The comparison inside one visit follows the source rule.
def compares(+s: Site,+i: Nat,+o: W.Locals,+m: Nat,+fits: {Nat.is_le(Nat.add(off(rows(s),i),size(rows(s),i)),S.count(messages(s))) == True{} : Bool},
             +long: {Nat.is_eq(size(rows(s),i),S.count(message(s))) == True{} : Bool}) ->
  {F.path(compared(bytes_at(s),messages(s),message_at(s),message(s),rows(s),i,begun(s,i,o),m)) ==
   C.leaves(agrees(s,i,o),ended(s,i,o),copying(copy(rows(s),i))) : W.Flow}:
  +n = size(rows(s),i)
  +g = off(rows(s),i)
  +ls = begun(s,i,o)
  +row = copy(rows(s),i)
  +want = C.leaves(agrees(s,i,o),ended(s,i,o),copying(row))
  %Equal.sym(W.Flow,C.resumed(n,C.at(bytes_at(s),g,messages(s),message_at(s),S.count(message(s)),message(s),0n,n,ls),copying(row),m),C.steps(1n+n,
      bytes_at(s),g,messages(s),message_at(s),S.count(message(s)),message(s),0n,n,ls,copying(row)),
    C.follows(n,bytes_at(s),g,messages(s),message_at(s),S.count(message(s)),message(s),0n,n,ls,W.Saved{},128n,row,m)) : {_ == want : W.Flow}
  %A.right_zero(n) : {C.steps(1n+_,bytes_at(s),g,messages(s),message_at(s),S.count(message(s)),message(s),0n,n,ls,copying(row)) == want : W.Flow}
  C.reaches(n,0n,bytes_at(s),g,messages(s),message_at(s),S.count(message(s)),message(s),0n,n,ls,copying(row),A.right_zero(n),within(Nat.add(g,n),
      S.count(messages(s)),fits),
    %Same.same(n,S.count(message(s)),long) : {Nat.is_lt(n,1n+_) == True{} : Bool} within(n,n,self(n)))

def item(n: Nat,xs: List<&2,W.Slot>) -> W.Slot:
  match n xs:
    case _ Nil{}: W.Unknown{}
    case 0n x <> rest: x
    case 1n+j x <> rest: item(j,rest)

def keeps(+s: Site,+i: Nat,+o: W.Locals) ->
  {C.kept(ended(s,i,o)) == C.kept(begun(s,i,o)) : List<&2,W.Slot>}:
  C.keeps(size(rows(s),i),bytes_at(s),off(rows(s),i),messages(s),message_at(s),S.count(message(s)),message(s),0n,size(rows(s),i),begun(s,i,o))

# The verdict of one visit whose row has the same source, start and length.
def verdict(b: Bool,+i: Nat,+ls: W.Locals,+st: W.State) -> W.Flow:
  Bool.pick(W.Flow,b,W.Jump{2n,W.SetAt{7n,W.Flag{True{}},ls},st},W.Jump{0n,moved(i,W.SetAt{7n,W.Flag{False{}},ls}),st})

def decided(+b: Bool,+i: Nat,+ls: W.Locals,+q: Nat,+cells: W.Slot,+row: W.Slot,+m: Nat,
            h: value(ls,11n,W.Flag{False{}}),g: value(ls,15n,W.Long{i}),p: value(ls,0n,W.Record{q,0n,cells})) ->
  {after(C.leaves(b,ls,copying(row)),m) == verdict(b,i,ls,copying(row)) : W.Flow}:
  match b:
    case True{}: found(ls,copying(row),m,h)
    case False{}: missed(ls,i,q,cells,row,m,g,p)

def looked(+s: Site,+i: Nat,+o: W.Locals,+m: Nat,+fits: {Nat.is_le(Nat.add(off(rows(s),i),size(rows(s),i)),S.count(messages(s))) == True{} : Bool},
           +long: {Nat.is_eq(size(rows(s),i),S.count(message(s))) == True{} : Bool}) ->
  {after(compared(bytes_at(s),messages(s),message_at(s),message(s),rows(s),i,begun(s,i,o),m),m) == verdict(agrees(s,i,o),i,ended(s,i,o),
      copying(copy(rows(s),i))) : W.Flow}:
  +b = agrees(s,i,o)
  +ls = ended(s,i,o)
  +st = copying(copy(rows(s),i))
  +f = compared(bytes_at(s),messages(s),message_at(s),message(s),rows(s),i,begun(s,i,o),m)
  +kept = keeps(s,i,o)
  ok : {F.path(f) == F.path(C.leaves(b,ls,st)) : W.Flow} = %Equal.sym(W.Flow,F.path(C.leaves(b,ls,st)),C.leaves(b,ls,st),settled(b,ls,
      st)) : {F.path(f) == _ : W.Flow} compares(s,i,o,m,fits,long)
  %Equal.sym(W.Flow,after(f,m),after(C.leaves(b,ls,st),m),after_by(f,C.leaves(b,ls,st),m,ok)) : {_ == verdict(b,i,ls,st) : W.Flow}
  flag : value(ls,11n,W.Flag{False{}}) = %kept : {W.get(ls,11n) == item(10n,_) : W.Slot} {==}
  g : value(ls,15n,W.Long{i}) = %kept : {W.get(ls,15n) == item(11n,_) : W.Slot} {==}
  p : value(ls,0n,program(s)) = %kept : {W.get(ls,0n) == item(0n,_) : W.Slot} {==}
  decided(b,i,ls,owner(s),W.Cell{0n,W.Header{text_at(s),W.Packed{text_at(s),S.count(text(s)),text(s)}},W.Cell{4n,W.Header{bytes_at(s),
      W.Packed{bytes_at(s),S.count(messages(s)),messages(s)}},rest(s)}},copy(rows(s),i),m,flag,g,p)
