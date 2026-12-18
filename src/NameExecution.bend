import Base
import ./Backedge.bend as Edge
import ./CompareMachine.bend as D
import ./Bounds.bend as A
import ./Each.bend as E
import ./Names.bend as N
import ./NameMachine.bend as J
import ./Sequence.bend as Q
import ./Iteration.bend as I
import ./Token.bend as T
import ./TokenCompare.bend as K
import ./Window.bend as V
import ./WindowMachine.bend as M
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# A caller can keep more than the two fields used here. The proof
# below is parametric in that remainder. Pick the actual quoted body,
# then check equality to the call site when composing the caller.
def find(code: W.Code) -> W.Code:
  match code:
    case W.Call{_,3n,body,_}: body
    case W.Call{_,_,_,next}: find(next)
    case W.Step{_,next}: find(next)
    case W.Block{body,next}: Edge.found(find(body),find(next))
    case W.Loop{body,_}: find(body)
    case W.If32{_,_,next}: find(next)
    case W.If64{_,_,next}: find(next)
    case W.IfVoid{_,next}: find(next)
    case W.IfElse{_,_,next}: find(next)
    case W.End{}: W.End{}

def select(code: W.Code) -> W.Code:
  match code:
    case W.Step{W.ReadFrame{},tail}: find(tail)
    case other: other

def routine() -> W.Code:
  select(Target.code())

def inner(code: W.Code) -> W.Code:
  match code:
    case W.Step{instr,next}:
      inner(next)
    case W.Block{body,next}:
      body
    case _:
      W.End{}

def rest(code: W.Code) -> W.Code:
  match code:
    case W.Step{instr,next}:
      rest(next)
    case W.Block{body,next}:
      next
    case _:
      W.End{}

def direct(code: W.Code) -> Bool:
  match code:
    case W.Block{body,tail}:
      True{}
    case _:
      False{}

def linked() -> Bool:
  direct(routine())

def unequal() -> W.Code:
  rest(inner(routine()))

def ending() -> W.Code:
  rest(routine())

def done(f: W.Flow, m: Nat) -> S.Value:
  W.observe(W.exec(ending(),W.leave(f),m))

def start(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def initial(+ls: W.Locals) -> W.Locals:
  Bool.pick(W.Locals,linked(),ls,W.SetAt{6n,W.Saved{},ls})

# Each cut keeps its real suffix. Prove the first comparison with
# arbitrary following blocks so the checker can stop at that boundary.
def before(body: W.Code, next: W.Code) -> W.Code:
  W.Block{W.Block{inner(inner(routine())),W.Block{body,next}},ending()}

def program(body: W.Code, next: W.Code) -> W.Code:
  +code = before(body,next)
  Bool.pick(W.Code,linked(),code,W.Step{W.ReadSP{},W.Step{W.Set{6n},code}})

def follow(body: W.Code, next: W.Code, ls: W.Locals, +m: Nat) -> S.Value:
  done(W.exec(W.Block{body,next},start(initial(ls)),m),m)

# Physical arguments and both logical table projections.
type Context is Data:
  Input{data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, i: Nat, j: Nat, record: Nat, p: Nat, h: Nat, token: Nat, header: Nat, m: Nat, extra: W.Slot, base: W.Locals}

def data(c: Context) -> List<&2,Nat>:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      data

def rows(c: Context) -> List<&2,List<&2,Nat>>:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      rows

def i(c: Context) -> Nat:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      i

def j(c: Context) -> Nat:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      j

def record(c: Context) -> Nat:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      record

def p(c: Context) -> Nat:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      p

def h(c: Context) -> Nat:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      h

def token(c: Context) -> Nat:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      token

def header(c: Context) -> Nat:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      header

def m(c: Context) -> Nat:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}:
      m

def extra(c: Context) -> W.Slot:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}: extra


def base(c: Context) -> W.Locals:
  match c:
    case Input{data,rows,i,j,record,p,h,token,header,m,extra,base}: base

def args(+c: Context) -> W.Locals:
  bytes : W.Slot = W.Packed{p(c),S.count(data(c)),data(c)}
  tokens : W.Slot = W.Rows{token(c),32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},
    W.Column{16n,3n,W.Dword{},W.Column{30n,7n,W.Byte{},W.Unknown{}}}}},rows(c)}
  fields : W.Slot = W.Cell{0n,W.Header{h(c),bytes},W.Cell{12n,W.Header{header(c),tokens},extra(c)}}
  W.SetAt{2n,W.Long{j(c)},W.SetAt{1n,W.Long{i(c)},W.SetAt{0n,W.Record{record(c),0n,fields},base(c)}}}

def tested(+body: W.Code, +next: W.Code, +c: Context) ->
  {W.run(program(body,next),args(c),m(c)) ==
   S.choose(S.bit(Nat.is_ne(i(c),j(c))),follow(body,next,args(c),m(c)),S.bit(True{})) : S.Value}:
  {==}

def first(+c: Context) -> N.Ref:
  N.load(rows(c),i(c))

def second(+c: Context) -> N.Ref:
  N.load(rows(c),j(c))

def table(+c: Context) -> W.Slot:
  W.Rows{token(c),32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},
    W.Column{16n,3n,W.Dword{},W.Column{30n,7n,W.Byte{},W.Unknown{}}}}},rows(c)}

def touch(+c: Context, ls: W.Locals) -> W.Locals:
  W.SetAt{Bool.pick(Nat,linked(),4n,7n),W.Header{header(c),table(c)},ls}

def get0(ops: W.Code) -> W.Code:
  W.Step{W.Get{0n},ops}

def route(ops: W.Code, after: W.Code) -> W.Code:
  match ops:
    case W.Step{W.BrIf{0n},next}:
      W.Step{W.BrIf{0n},get0(after)}
    case W.Step{op,next}:
      W.Step{op,route(next,after)}
    case W.If32{yes,no,next}:
      W.If32{yes,no,route(next,after)}
    case _:
      W.End{}

def unknown(yes: W.Code, no: W.Code, ls: W.Locals, +m: Nat) -> S.Value:
  done(W.exec(get0(no),W.leave(W.exec(get0(yes),start(ls),m)),m),m)

def known(no: W.Code, ls: W.Locals, +m: Nat) -> S.Value:
  done(W.exec(get0(no),start(ls),m),m)

def paths(+a: N.Ref, +b: N.Ref, x: S.Value, +y: S.Value, z: S.Value, present: S.Value) -> S.Value:
  S.choose(S.bit(N.neg(a)),x,S.choose(S.bit(N.past(a)),y,S.choose(S.bit(N.neg(b)),y,
    S.choose(S.bit(Bool.not(N.past(b))),present,z))))

def cases(+yes: W.Code, +no: W.Code, +c: Context) -> S.Value:
  +ls = initial(args(c))
  +one = touch(c,ls)
  +two = touch(c,one)
  paths(first(c),second(c),unknown(yes,no,ls,m(c)),unknown(yes,no,one,m(c)),unknown(yes,no,two,m(c)),known(no,two,m(c)))

def routed(+yes: W.Code, +no: W.Code, +c: Context) ->
  {follow(route(inner(unequal()),yes),get0(no),args(c),m(c)) == cases(yes,no,c) : S.Value}:
  {==}

def split(ops: W.Code) -> W.Code:
  match ops:
    case W.Step{W.BrIf{0n},W.Step{W.Get{0n},tail}}:
      tail
    case W.Step{op,next}:
      split(next)
    case W.If32{yes,no,next}:
      split(next)
    case _:
      W.End{}

def skip(ops: W.Code) -> W.Code:
  match ops:
    case W.Step{op,next}:
      next
    case _:
      W.End{}

def yes() -> W.Code:
  split(inner(unequal()))

def no() -> W.Code:
  skip(rest(unequal()))

def assemble(+op: W.Code, +code: W.Code, +ls: W.Locals, +m: Nat, +ne: Bool, +f: S.Value, +out: S.Value,
             same: {op == code : W.Code},
             first: {W.run(code,ls,m) == S.choose(S.bit(ne),f,S.bit(True{})) : S.Value},
             next: {f == out : S.Value}) ->
  {W.run(op,ls,m) == S.choose(S.bit(ne),out,S.bit(True{})) : S.Value}:
  %Equal.sym(W.Code,op,code,same) : {W.run(_,ls,m) == S.choose(S.bit(ne),out,S.bit(True{})) : S.Value}
  %next : {W.run(code,ls,m) == S.choose(S.bit(ne),_,S.bit(True{})) : S.Value}
  first

def entry(+c: Context) ->
  {W.run(routine(),args(c),m(c)) ==
   S.choose(S.bit(Nat.is_ne(i(c),j(c))),cases(yes(),no(),c),S.bit(True{})) : S.Value}:
  +body = route(inner(unequal()),yes())
  +next = get0(no())
  assemble(routine(),program(body,next),args(c),m(c),Nat.is_ne(i(c),j(c)),follow(body,next,args(c),m(c)),
    cases(yes(),no(),c),{==},tested(body,next,c),routed(yes(),no(),c))

# A token read is a call or an inlined block. Leave the suffix
# symbolic while computing its three possible inputs.
def with_tail(ops: W.Code, after: W.Code) -> W.Code:
  match ops:
    case W.Call{i,arity,body,next}:
      W.Call{i,arity,body,after}
    case W.Block{body,next}:
      W.Block{body,after}
    case W.Step{op,next}:
      W.Step{op,with_tail(next,after)}
    case _:
      W.End{}

def suffix(ops: W.Code) -> W.Code:
  match ops:
    case W.Call{i,arity,body,next}:
      next
    case W.Block{body,next}:
      next
    case W.Step{op,next}:
      suffix(next)
    case _:
      W.End{}

type Path is Data:
  Negative{}
  Past{}
  Present{}

def begin(path: Path, +c: Context) -> W.Locals:
  match path:
    case Negative{}:
      initial(args(c))
    case Past{}:
      touch(c,initial(args(c)))
    case Present{}:
      touch(c,touch(c,initial(args(c))))

def columns() -> W.Slot:
  W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Column{16n,3n,W.Dword{},W.Column{30n,7n,W.Byte{},W.Unknown{}}}}}

def cell(+c: Context, +id: Nat) -> W.Slot:
  W.Record{Nat.add(token(c),Nat.mul(id,32n)),0n,W.RowData{32n,W.project(columns(),S.row_at(rows(c),id))}}

def empty() -> W.Slot:
  Bool.pick(W.Slot,linked(),W.EmptySlice{32n,103n,1n},W.EmptySlice{0n,92n,1n})

def slot(path: Path, +c: Context, a: N.Ref) -> W.Slot:
  match path:
    case Present{}:
      M.slot(p(c),K.part(data(c),N.row(a)))
    case _:
      empty()

def table_view(+c: Context) -> W.Slot:
  W.Header{header(c),table(c)}

def slice(+c: Context) -> W.Slot:
  I.packed(p(c),data(c))

def loaded(path: Path, +c: Context, +id: Nat, ls: W.Locals) -> W.Locals:
  match path:
    case Negative{}:
      ls
    case Past{}:
      W.SetAt{9n,table_view(c),ls}
    case Present{}:
      +r = S.row_at(rows(c),id)
      W.SetAt{14n,W.Long{T.stop(r)},W.SetAt{13n,W.Long{T.start(r)},W.SetAt{12n,slice(c),
        W.SetAt{7n,W.Header{h(c),slice(c)},W.SetAt{9n,cell(c,id),W.SetAt{13n,table(c),
        W.SetAt{9n,table_view(c),W.SetAt{9n,table_view(c),ls}}}}}}}}

def store(+way: Path, +c: Context, +id: Nat, result: Nat, value: W.Slot, ls: W.Locals) -> W.Locals:
  scope : W.Locals = W.SetAt{8n,W.Flag{False{}},W.SetAt{12n,W.Long{id},W.SetAt{7n,W.get(args(c),0n),ls}}}
  W.SetAt{result,value,loaded(way,c,id,scope)}

def frame(+way: Path, +c: Context, +ls: W.Locals) -> W.Flow:
  +v = slot(way,c,first(c))
  Bool.pick(W.Flow,linked(),W.Run{ls,W.Push{v,W.EmptyStack{}},W.Plain{W.Saved{}}},start(store(way,c,i(c),10n,v,ls)))

def pending(ops: W.Code, f: W.Flow, +n: Nat) -> S.Value:
  done(W.exec(get0(no()),W.leave(W.exec(ops,f,n)),n),n)

def read_left(+ops: W.Code, +c: Context, +ls: W.Locals) -> S.Value:
  J.lookup(data(c),rows(c),i(c),
    pending(ops,frame(Negative{},c,ls),m(c)),
    pending(ops,frame(Past{},c,ls),m(c)),
    pending(ops,frame(Present{},c,ls),m(c)))

def left(+ops: W.Code, +c: Context, +path: Path) ->
  {unknown(with_tail(yes(),get0(ops)),no(),begin(path,c),m(c)) == read_left(get0(ops),c,begin(path,c)) : S.Value}:
  match path:
    case Negative{}:
      {==}
    case Past{}:
      {==}
    case Present{}:
      {==}

def later() -> W.Code:
  suffix(yes())

def last() -> W.Code:
  suffix(later())

def plug(ops: W.Code, after: W.Code) -> W.Code:
  match ops:
    case W.Call{i,arity,body,next}:
      W.Call{i,arity,after,next}
    case W.Step{instr,next}:
      W.Step{instr,after}
    case _:
      W.End{}

def body(ops: W.Code) -> W.Code:
  match ops:
    case W.Call{i,arity,inner,next}:
      inner
    case W.Step{instr,next}:
      next
    case _:
      W.End{}

def width(+c: Context) -> Nat:
  V.size(K.part(data(c),N.row(first(c))))

def word(x: Path, +c: Context, n: Nat) -> W.Slot:
  match x:
    case Present{}:
      W.Region{p(c),T.start(N.row(first(c))),n,data(c)}
    case _:
      empty()

def pair(+x: Path, +y: Path, +c: Context, +ls: W.Locals, n: Nat) -> W.Flow:
  +u = word(x,c,n)
  +v = slot(y,c,second(c))
  frame = store(x,c,i(c),10n,u,ls)
  Bool.pick(W.Flow,linked(),W.Run{ls,W.Push{v,W.Push{u,W.EmptyStack{}}},W.Plain{W.Saved{}}},
    start(store(y,c,j(c),11n,v,frame)))

def read_right(+ops: W.Code, +x: Path, +c: Context, +ls: W.Locals) -> S.Value:
  J.lookup(data(c),rows(c),j(c),
    pending(ops,pair(x,Negative{},c,ls,width(c)),m(c)),
    pending(ops,pair(x,Past{},c,ls,width(c)),m(c)),
    pending(ops,pair(x,Present{},c,ls,width(c)),m(c)))

def right(+ops: W.Code, +x: Path, +c: Context, +path: Path) ->
  {pending(get0(skip(with_tail(later(),plug(last(),ops)))),frame(x,c,begin(path,c)),m(c)) ==
   read_right(plug(last(),ops),x,c,begin(path,c)) : S.Value}:
  match x path:
    case Negative{} Negative{}:
      {==}
    case Negative{} Past{}:
      {==}
    case Negative{} Present{}:
      {==}
    case Past{} Negative{}:
      {==}
    case Past{} Past{}:
      {==}
    case Past{} Present{}:
      {==}
    case Present{} Negative{}:
      {==}
    case Present{} Past{}:
      {==}
    case Present{} Present{}:
      {==}

def final() -> W.Code:
  plug(last(),body(last()))

def compare(x: Path, y: Path, +c: Context, path: Path, n: Nat) -> S.Value:
  pending(final(),pair(x,y,c,begin(path,c),n),m(c))

def missing(early: Bool) -> Path:
  Bool.pick(Path,early,Negative{},Past{})

def view(y: Path, +c: Context) -> S.Value:
  match y:
    case Present{}:
      V.view(K.part(data(c),N.row(second(c))))
    case _:
      S.view(Nil{})

def size(y: Path, +c: Context) -> Nat:
  match y:
    case Present{}:
      V.size(K.part(data(c),N.row(second(c))))
    case _:
      0n

# When the first text is empty the counter guard exits at once.
def short(+early: Bool, +y: Path, +c: Context, +path: Path) ->
  {compare(missing(early),y,c,path,width(c)) ==
   S.choose(S.bit(Nat.is_eq(0n,size(y,c))),S.bit(True{}),S.bit(False{})) : S.Value}:
  match early y path:
    case True{} Negative{} Negative{}:
      {==}
    case True{} Negative{} Past{}:
      {==}
    case True{} Negative{} Present{}:
      {==}
    case True{} Past{} Negative{}:
      {==}
    case True{} Past{} Past{}:
      {==}
    case True{} Past{} Present{}:
      {==}
    case True{} Present{} Negative{}:
      {==}
    case True{} Present{} Past{}:
      {==}
    case True{} Present{} Present{}:
      {==}
    case False{} Negative{} Negative{}:
      {==}
    case False{} Negative{} Past{}:
      {==}
    case False{} Negative{} Present{}:
      {==}
    case False{} Past{} Negative{}:
      {==}
    case False{} Past{} Past{}:
      {==}
    case False{} Past{} Present{}:
      {==}
    case False{} Present{} Negative{}:
      {==}
    case False{} Present{} Past{}:
      {==}
    case False{} Present{} Present{}:
      {==}

def literal(+y: Path, +c: Context) ->
  {S.choose(S.bit(Nat.is_eq(0n,size(y,c))),S.bit(True{}),S.bit(False{})) == E.plain(S.view(Nil{}),view(y,c)) : S.Value}:
  match y:
    case Negative{}:
      {==}
    case Past{}:
      {==}
    case Present{}:
      +v = V.view(K.part(data(c),N.row(second(c))))
      Equal.sym(S.Value,E.plain(S.view(Nil{}),v),S.choose(S.bit(Nat.is_eq(0n,size(Present{},c))),S.bit(True{}),S.bit(False{})),
        Q.reverse(Nat.is_eq(0n,size(Present{},c)),S.bit(True{}),S.bit(False{})))

def empty_first(+early: Bool, +y: Path, +c: Context, +path: Path) ->
  {compare(missing(early),y,c,path,width(c)) == E.plain(S.view(Nil{}),view(y,c)) : S.Value}:
  %Equal.sym(S.Value,compare(missing(early),y,c,path,width(c)),S.choose(S.bit(Nat.is_eq(0n,size(y,c))),
    S.bit(True{}),S.bit(False{})),short(early,y,c,path)) :
    {_ == E.plain(S.view(Nil{}),view(y,c)) : S.Value}
  literal(y,c)

# For an empty second text any positive first length exits on mismatch.
# No loop body is assumed unreachable until its guard has been checked.
def empty_second(+early: Bool, +c: Context, +path: Path, +n: Nat) ->
  {compare(Present{},missing(early),c,path,n) ==
   E.plain(S.Good{S.View{T.start(N.row(first(c))),n,data(c)}},S.view(Nil{})) : S.Value}:
  match early path n:
    case True{} Negative{} 0n:
      {==}
    case True{} Negative{} 1n+k:
      {==}
    case True{} Past{} 0n:
      {==}
    case True{} Past{} 1n+k:
      {==}
    case True{} Present{} 0n:
      {==}
    case True{} Present{} 1n+k:
      {==}
    case False{} Negative{} 0n:
      {==}
    case False{} Negative{} 1n+k:
      {==}
    case False{} Past{} 0n:
      {==}
    case False{} Past{} 1n+k:
      {==}
    case False{} Present{} 0n:
      {==}
    case False{} Present{} 1n+k:
      {==}

def suffix_read() -> W.Code:
  get0(skip(with_tail(later(),final())))

def suffix_code() -> W.Code:
  with_tail(yes(),suffix_read())

def app(x: Path, +c: Context, path: Path) -> S.Value:
  pending(suffix_read(),frame(x,c,begin(path,c)),m(c))

def compared(+early: Bool, +c: Context, +path: Path) ->
  {app(missing(early),c,path) == E.plain(S.view(Nil{}),N.text(data(c),second(c))) : S.Value}:
  +x = missing(early)
  +a = compare(x,Negative{},c,path,width(c))
  +b = compare(x,Past{},c,path,width(c))
  +d = compare(x,Present{},c,path,width(c))
  +out = N.text(data(c),second(c))
  %Equal.sym(S.Value,app(x,c,path),read_right(final(),x,c,begin(path,c)),right(body(last()),x,c,path)) :
    {_ == E.plain(S.view(Nil{}),out) : S.Value}
  J.read(data(c),rows(c),j(c),a,b,d,+v => E.plain(S.view(Nil{}),v),{==},
    empty_first(early,Negative{},c,path),empty_first(early,Past{},c,path),
    u => v => empty_first(early,Present{},c,path))

def AnyMissing(+c: Context) -> Type:
  A.Truth(Bool.or(N.missing(first(c)),N.missing(second(c))))

def borrowed(+c: Context, +path: Path, absent: AnyMissing(c), live: A.Truth(Bool.not(N.missing(first(c))))) ->
  {app(Present{},c,path) ==
   E.plain(V.view(K.part(data(c),N.row(first(c)))),N.text(data(c),second(c))) : S.Value}:
  +x = V.view(K.part(data(c),N.row(first(c))))
  +y = V.view(K.part(data(c),N.row(second(c))))
  +a = compare(Present{},Negative{},c,path,width(c))
  +b = compare(Present{},Past{},c,path,width(c))
  +d = compare(Present{},Present{},c,path,width(c))
  +out = N.text(data(c),second(c))
  %Equal.sym(S.Value,app(Present{},c,path),read_right(final(),Present{},c,begin(path,c)),right(body(last()),Present{},c,path)) :
    {_ == E.plain(x,out) : S.Value}
  J.read(data(c),rows(c),j(c),a,b,d,+v => E.plain(x,v),{==},
    empty_second(True{},c,path,width(c)),empty_second(False{},c,path,width(c)),
    u => v => Empty.absurd({d == E.plain(x,y) : S.Value},
      J.impossible(N.missing(first(c)),N.missing(second(c)),absent,live,u)))

def literal_pair(+c: Context) -> S.Value:
  E.plain(N.text(data(c),first(c)),N.text(data(c),second(c)))

def change(+a: W.Code, +b: W.Code, +ls: W.Locals, +n: Nat, +out: S.Value, same: {a == b : W.Code},
           proof: {unknown(b,no(),ls,n) == out : S.Value}) ->
  {unknown(a,no(),ls,n) == out : S.Value}:
  %Equal.sym(W.Code,a,b,same) : {unknown(_,no(),ls,n) == out : S.Value}
  proof

def absent(+c: Context, +path: Path, either: AnyMissing(c)) ->
  {unknown(yes(),no(),begin(path,c),m(c)) == literal_pair(c) : S.Value}:
  +ops = skip(with_tail(later(),final()))
  +ls = begin(path,c)
  change(yes(),suffix_code(),ls,m(c),literal_pair(c),{==},
    %Equal.sym(S.Value,unknown(suffix_code(),no(),ls,m(c)),read_left(suffix_read(),c,ls),left(ops,c,path)) :
      {_ == literal_pair(c) : S.Value}
    J.read(data(c),rows(c),i(c),app(Negative{},c,path),app(Past{},c,path),app(Present{},c,path),
      +v => E.plain(v,N.text(data(c),second(c))),{==},
      compared(True{},c,path),compared(False{},c,path),u => v => borrowed(c,path,either,u)))

# The non-missing path ends in a second comparison. Replace its
# body with a variable, then check reconstruction against every byte.
def comparison(ops: W.Code) -> W.Code:
  match ops:
    case W.Call{W.Groups{124n,0n},arity,inner,next}:
      W.Call{W.Groups{124n,0n},arity,inner,next}
    case W.Step{W.ReadAliases{},next}:
      W.Step{W.ReadAliases{},next}
    case W.Step{op,next}:
      comparison(next)
    case W.Call{k,arity,callee,next}:
      comparison(next)
    case W.If64{yes,no,next}:
      comparison(next)
    case W.IfVoid{yes,next}:
      comparison(next)
    case W.Block{inner,next}:
      comparison(next)
    case _:
      W.End{}

def replace(ops: W.Code, after: W.Code) -> W.Code:
  match ops:
    case W.Call{W.Groups{124n,0n},arity,inner,next}:
      W.Call{W.Groups{124n,0n},arity,after,next}
    case W.Step{W.ReadAliases{},next}:
      W.Step{W.ReadAliases{},after}
    case W.Step{op,next}:
      W.Step{op,replace(next,after)}
    case W.Call{k,arity,callee,next}:
      W.Call{k,arity,callee,replace(next,after)}
    case W.If64{yes,no,next}:
      W.If64{yes,no,replace(next,after)}
    case W.IfVoid{yes,next}:
      W.IfVoid{yes,replace(next,after)}
    case W.Block{inner,next}:
      W.Block{inner,replace(next,after)}
    case _:
      W.End{}

def previous(+c: Context) -> W.Locals:
  touch(c,touch(c,initial(args(c))))

def references(+c: Context) -> W.Locals:
  +index = Bool.pick(Nat,linked(),7n,10n)
  +right = Bool.pick(Nat,linked(),5n,7n)
  W.SetAt{right,cell(c,j(c)),W.SetAt{index,table(c),W.SetAt{right,table_view(c),
    W.SetAt{4n,cell(c,i(c)),W.SetAt{index,table(c),W.SetAt{4n,table_view(c),previous(c)}}}}}}

def left_text(+c: Context) -> V.Range:
  K.part(data(c),N.row(first(c)))

def right_text(+c: Context) -> V.Range:
  K.part(data(c),N.row(second(c)))

def checked(+c: Context) -> W.Locals:
  +u = N.row(first(c))
  +v = N.row(second(c))
  +s = slice(c)
  +view : W.Slot = W.Header{h(c),s}
  +ls = references(c)
  Bool.pick(W.Locals,linked(),
    W.SetAt{9n,W.Long{T.stop(v)},W.SetAt{8n,W.Long{T.start(v)},W.SetAt{7n,s,W.SetAt{4n,view,
    W.SetAt{9n,W.Long{T.stop(u)},W.SetAt{8n,W.Long{T.start(u)},W.SetAt{7n,s,W.SetAt{6n,view,ls}}}}}}}},
    W.SetAt{13n,W.Long{T.stop(v)},W.SetAt{12n,W.Long{T.start(v)},W.SetAt{11n,s,W.SetAt{4n,view,
    W.SetAt{10n,M.slot(p(c),left_text(c)),W.SetAt{12n,W.Long{T.stop(u)},W.SetAt{11n,W.Long{T.start(u)},
    W.SetAt{10n,s,W.SetAt{8n,view,ls}}}}}}}}})

def prepared(+c: Context) -> W.Flow:
  +a = M.slot(p(c),left_text(c))
  +b = M.slot(p(c),right_text(c))
  +ls = checked(c)
  Bool.pick(W.Flow,linked(),W.Run{ls,W.Push{b,W.Push{a,W.EmptyStack{}}},W.Plain{W.Saved{}}},
    start(W.SetAt{11n,b,ls}))

def attempt(ops: W.Code, +c: Context) -> S.Value:
  done(W.exec(plug(comparison(no()),ops),prepared(c),m(c)),m(c))

def read_both(+ops: W.Code, +c: Context) ->
  {known(replace(no(),ops),previous(c),m(c)) ==
   J.normal(data(c),rows(c),i(c),j(c),attempt(ops,c)) : S.Value}:
  {==}

def code() -> W.Code:
  body(comparison(no()))

def ops() -> W.Code:
  Edge.body(code())

def cycle(n: Nat, i: Nat, a: V.Range, b: V.Range, c: M.Context, ls: W.Locals) -> S.Value:
  +c = c
  +m = M.policy(c)
  D.finish(True{},linked(),I.run(n,ops(),D.ready(True{},linked(),i,a,b,c,ls),m),m,M.saved(c))

def after(n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, ls: W.Locals) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+k:
      cycle(k,1n+i,a,b,c,D.update(True{},linked(),i,a,b,c,ls))

# Relate one execution of the selected instructions to the shared
# interval invariant for both linked calls and inlined bodies.
def step(+n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals) ->
  {cycle(n,i,a,b,c,ls) == M.one(linked(),i,a,b,after(n,i,a,b,c,ls)) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      {==}

def walk(n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals,
         lhs: V.Live(n,i,a), rhs: V.Live(n,i,b)) ->
  {cycle(n,i,a,b,c,ls) == S.bit(V.rest(n,i,a,b)) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(S.Value,cycle(0n,i,a,b,c,ls),M.one(linked(),i,a,b,S.Fault{}),step(0n,i,a,b,c,ls)) :
        {_ == S.bit(True{}) : S.Value}
      M.stop(linked(),i,a,b,lhs)
    case 1n+ +k:
      +r = b
      +regs = D.update(True{},linked(),i,a,b,c,ls)
      +next = cycle(k,1n+i,a,b,c,regs)
      %Equal.sym(S.Value,cycle(1n+k,i,a,b,c,ls),M.one(linked(),i,a,r,next),step(1n+k,i,a,b,c,ls)) :
        {_ == S.bit(V.rest(1n+k,i,a,r)) : S.Value}
      M.advance(linked(),k,i,a,r,next,V.read(k,i,a,lhs),V.read(k,i,r,rhs),
        u => v => walk(k,1n+i,a,b,c,regs,u,v))

def completed(+a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals, fit: V.Valid(a), fit_b: V.Valid(b)) ->
  {S.choose(S.bit(Nat.is_eq(V.size(a),V.size(b))),cycle(V.size(a),0n,a,b,c,ls),S.bit(False{})) ==
   S.bit(V.same(a,b)) : S.Value}:
  +r = b
  +out = cycle(V.size(a),0n,a,b,c,ls)
  Q.dispatch(Nat.is_eq(V.size(a),V.size(r)),V.same(a,r),out,p => V.aligned(a,r,p),
    p => M.start(a,r,out,fit,fit_b,Q.identical(V.size(a),V.size(r),p),
      u => v => walk(V.size(a),0n,a,b,c,ls,u,v)))

def context(+c: Context) -> M.Context:
  M.State{p(c),p(c),m(c),checked(c)}

def comparing(+a: V.Range, +b: V.Range, +c: M.Context) -> S.Value:
  S.choose(S.bit(Nat.is_eq(V.size(a),V.size(b))),cycle(V.size(a),0n,a,b,c,D.initial(True{},linked(),a,b,c)),S.bit(False{}))

def enter(+c: Context) ->
  {attempt(code(),c) == comparing(left_text(c),right_text(c),context(c)) : S.Value}:
  +a = left_text(c)
  +b = right_text(c)
  +ctx = context(c)
  +ls = D.ready(True{},linked(),0n,a,b,ctx,D.initial(True{},linked(),a,b,ctx))
  +flow = I.run(V.size(a),ops(),ls,m(c))
  +len = Nat.is_eq(V.size(a),V.size(b))
  %I.ended(flow,m(c)) :
    {attempt(code(),c) == S.choose(S.bit(len),D.finish(True{},linked(),_,m(c),checked(c)),S.bit(False{})) : S.Value}
  {==}

def compared_windows(+c: Context) ->
  J.Checked(data(c),N.row(first(c)),N.row(second(c)),attempt(code(),c)):
  +a = left_text(c)
  +b = right_text(c)
  +ctx = context(c)
  %Equal.sym(S.Value,attempt(code(),c),comparing(a,b,ctx),enter(c)) :
    J.Checked(data(c),N.row(first(c)),N.row(second(c)),_)
  x => y => completed(a,b,ctx,D.initial(True{},linked(),a,b,ctx),x,y)

def change_known(+a: W.Code, +b: W.Code, +ls: W.Locals, +n: Nat, +out: S.Value, same: {a == b : W.Code},
                 proof: {known(b,ls,n) == out : S.Value}) ->
  {known(a,ls,n) == out : S.Value}:
  %Equal.sym(W.Code,a,b,same) : {known(_,ls,n) == out : S.Value}
  proof

def ordinary(+c: Context) ->
  {known(no(),previous(c),m(c)) == J.present(data(c),N.token(first(c)),N.token(second(c))) : S.Value}:
  +op = replace(no(),code())
  +out = J.present(data(c),N.token(first(c)),N.token(second(c)))
  +hit = attempt(code(),c)
  change_known(no(),op,previous(c),m(c),out,{==},
    %Equal.sym(S.Value,known(op,previous(c),m(c)),J.normal(data(c),rows(c),i(c),j(c),hit),read_both(code(),c)) :
      {_ == out : S.Value}
    J.correct(data(c),rows(c),i(c),j(c),hit,compared_windows(c)))

# The header may have been cached zero, one or two times before a
# missing token is detected. No proof for that branch can assume both
# rows exist, and no precondition is needed to evaluate this dispatch.
def decisions(+a: N.Ref, +b: N.Ref, +x: S.Value, +y: S.Value, +z: S.Value, +both: S.Value,
              +bad: S.Value, +good: S.Value,
              left: A.Truth(Bool.or(N.missing(a),N.missing(b))) -> {x == bad : S.Value},
              middle: A.Truth(Bool.or(N.missing(a),N.missing(b))) -> {y == bad : S.Value},
              right: A.Truth(Bool.or(N.missing(a),N.missing(b))) -> {z == bad : S.Value},
              success: {both == good : S.Value}) ->
  {paths(a,b,x,y,z,both) == S.choose(N.test(a,b),bad,good) : S.Value}:
  match a b:
    case N.At{True{},p,i,r} _:
      left(Unit{})
    case N.At{False{},True{},i,r} _:
      middle(Unit{})
    case N.At{False{},False{},i,r} N.At{True{},q,j,s}:
      middle(Unit{})
    case N.At{False{},False{},i,r} N.At{False{},True{},j,s}:
      right(Unit{})
    case N.At{False{},False{},i,r} N.At{False{},False{},j,s}:
      success

def different(+c: Context) ->
  {cases(yes(),no(),c) == N.plain(False{},data(c),first(c),second(c)) : S.Value}:
  decisions(first(c),second(c),unknown(yes(),no(),begin(Negative{},c),m(c)),
    unknown(yes(),no(),begin(Past{},c),m(c)),unknown(yes(),no(),begin(Present{},c),m(c)),
    known(no(),previous(c),m(c)),literal_pair(c),J.present(data(c),N.token(first(c)),N.token(second(c))),
    h => absent(c,Negative{},h),h => absent(c,Past{},h),h => absent(c,Present{},h),ordinary(c))

def join(+eq: Bool, +x: S.Value, +y: S.Value, proof: {x == y : S.Value}) ->
  {S.choose(S.bit(Bool.not(eq)),x,S.bit(True{})) == S.choose(S.bit(eq),S.bit(True{}),y) : S.Value}:
  %proof : {S.choose(S.bit(Bool.not(eq)),x,S.bit(True{})) == S.choose(S.bit(eq),S.bit(True{}),_) : S.Value}
  Q.reverse(eq,S.bit(True{}),x)

def correct(+c: Context) ->
  {W.run(routine(),args(c),m(c)) == N.plain(Nat.is_eq(i(c),j(c)),data(c),first(c),second(c)) : S.Value}:
  +x = cases(yes(),no(),c)
  +eq = Nat.is_eq(i(c),j(c))
  %Equal.sym(S.Value,W.run(routine(),args(c),m(c)),S.choose(S.bit(Nat.is_ne(i(c),j(c))),x,S.bit(True{})),entry(c)) :
    {_ == N.plain(eq,data(c),first(c),second(c)) : S.Value}
  join(eq,x,N.plain(False{},data(c),first(c),second(c)),different(c))

def specialize(+ls: W.Locals, +n: Nat, +c: Context, same: {ls == args(c) : W.Locals}, modulus: {n == m(c) : Nat},
               +out: S.Value, source: {out == N.plain(Nat.is_eq(i(c),j(c)),data(c),first(c),second(c)) : S.Value}) ->
  {W.run(routine(),ls,n) == out : S.Value}:
  %Equal.sym(W.Locals,ls,args(c),same) : {W.run(routine(),_,n) == out : S.Value}
  %Equal.sym(Nat,n,m(c),modulus) : {W.run(routine(),args(c),_) == out : S.Value}
  %Equal.sym(S.Value,out,N.plain(Nat.is_eq(i(c),j(c)),data(c),first(c),second(c)),source) :
    {W.run(routine(),args(c),m(c)) == _ : S.Value}
  correct(c)
