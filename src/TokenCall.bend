import Base
import ./Bounds.bend as A
import ./Iteration.bend as I
import ./Refine.bend as R
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenCompare.bend as K
import ./TokenLoop.bend as L
import ./TokenSite.bend as D
import ./TokenWindow.bend as X
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

type Input is Data:
  At{data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, id: Nat, program: Nat,
     data_header: Nat, table: Nat, table_header: Nat}

def data(x: Input) -> List<&2,Nat>:
  match x:
    case At{xs,ys,i,r,h,p,q}: xs

def rows(x: Input) -> List<&2,List<&2,Nat>>:
  match x:
    case At{xs,ys,i,r,h,p,q}: ys

def id(x: Input) -> Nat:
  match x:
    case At{xs,ys,i,r,h,p,q}: i

def record(x: Input) -> Nat:
  match x:
    case At{xs,ys,i,r,h,p,q}: r

def text(x: Input) -> Nat:
  match x:
    case At{xs,ys,i,r,h,p,q}: h

def token(x: Input) -> Nat:
  match x:
    case At{xs,ys,i,r,h,p,q}: p

def table(x: Input) -> Nat:
  match x:
    case At{xs,ys,i,r,h,p,q}: q

def current(+x: Input) -> List<&2,Nat>:
  S.row_at(rows(x),id(x))

def part(+x: Input) -> V.Range:
  K.part(data(x),current(x))

def pool(+x: Input) -> W.Slot:
  W.Rows{token(x),32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}},rows(x)}

def header(+x: Input) -> W.Slot:
  W.Header{table(x),pool(x)}

def buffer(+x: Input, c: M.Context) -> W.Slot:
  W.Header{text(x),I.packed(M.left(c),data(x))}

def program(+x: Input, c: M.Context) -> W.Slot:
  W.Record{record(x),0n,W.Cell{0n,buffer(x,c),W.Cell{12n,header(x),W.Unknown{}}}}

def owner(r: L.Allocation, +x: Input, c: M.Context) -> W.Slot:
  W.Record{record(x),0n,W.Cell{0n,buffer(x,c),W.Cell{12n,header(x),L.extra(r)}}}

def row(+x: Input) -> W.Slot:
  +r = current(x)
  cells : W.Slot = W.Cell{8n,W.Full32{S.cell(r,1n)},W.Cell{12n,W.Full32{S.cell(r,2n)},W.Unknown{}}}
  W.Record{Nat.add(token(x),Nat.mul(id(x),32n)),0n,W.RowData{32n,cells}}

# The caller of an edited record reads the token number from a node. These
# reads leave a header, a table and a row number in reused registers.
def spilled(r: L.Allocation, ls: W.Locals) -> W.Locals:
  match r:
    case L.Edited{rest,fields,steps,head,table,node}: W.SetAt{13n,node,W.SetAt{12n,table,W.SetAt{9n,head,ls}}}
    case _: ls

def begin(+r: L.Allocation, +x: Input, +c: M.Context, ys: List<&2,Nat>, ls: W.Locals) -> W.Locals:
  W.SetAt{L.outer(r),W.Flag{False{}},W.SetAt{L.right(r),I.packed(M.right(c),ys),
  W.SetAt{L.left(r),W.Long{id(x)},spilled(r,W.SetAt{L.program(r),owner(r,x,c),ls})}}}

def checked(r: L.Allocation, x: Input, ls: W.Locals) -> W.Locals:
  W.SetAt{L.scratch(r),header(x),ls}

def missing(+r: L.Allocation, c: M.Context, ys: List<&2,Nat>, ls: W.Locals) -> W.Locals:
  W.SetAt{L.empty(r),W.Flag{False{}},W.SetAt{L.limit(r),I.packed(M.right(c),ys),
  W.SetAt{L.counter(r),W.EmptySlice{0n,92n,1n},ls}}}

def cell(r: L.Allocation, b: Bool, ls: W.Locals) -> W.Locals:
  W.SetAt{L.out(r),W.Flag{b},ls}

def empty(+r: L.Allocation, c: M.Context, ys: List<&2,Nat>, ls: W.Locals) -> W.Flow:
  L.active(r,cell(r,False{},missing(r,c,ys,ls)))

def previous(+r: L.Allocation, +x: Input, +c: M.Context, ls: W.Locals) -> W.Locals:
  +n = L.counter(r)
  +a = L.left(r)
  +row_reg = D.row(r)
  +entry = current(x)
  W.SetAt{L.inner(r),W.Flag{False{}},W.SetAt{a,M.slot(M.left(c),part(x)),
  W.SetAt{L.limit(r),W.Long{T.stop(entry)},W.SetAt{n,W.Long{T.start(entry)},
  W.SetAt{a,I.packed(M.left(c),data(x)),W.SetAt{L.program(r),buffer(x,c),
  W.SetAt{row_reg,row(x),W.SetAt{n,pool(x),W.SetAt{row_reg,header(x),ls}}}}}}}}}

def finish(+r: L.Allocation, c: M.Context, f: W.Flow) -> W.Flow:
  P.path(W.leave(L.exec(r,D.finish(r,L.result(r),0n),f,M.policy(c))))

def guarded(bad: Bool, fits: Bool, hit: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,bad,W.Trap{},Bool.pick(W.Flow,fits,hit,W.Trap{}))

def access(+order: Cmp, hit: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(order),hit,W.Trap{}))

def paths(negative: Bool, past: Bool, low: W.Flow, high: W.Flow, hit: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,negative,low,Bool.pick(W.Flow,Bool.not(past),hit,high))

def machine(+r: L.Allocation, +x: Input, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals, cmp: W.Flow) -> W.Flow:
  +i = id(x)
  +n = S.rows(rows(x))
  +start = begin(r,x,c,ys,ls)
  paths(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)),empty(r,c,ys,start),empty(r,c,ys,checked(r,x,start)),
    access(Nat.cmp(i,n),guarded(K.reject(data(x),current(x)),V.fits(part(x)),finish(r,c,cmp))))

def frame(+r: L.Allocation, +x: Input, +c: M.Context, ys: List<&2,Nat>, ls: W.Locals) -> W.Locals:
  previous(r,x,c,checked(r,x,begin(r,x,c,ys,ls)))

def evaluate(+r: L.Allocation, x: Input, +c: M.Context, ys: List<&2,Nat>, ls: W.Locals) -> W.Flow:
  W.leave(L.exec(r,D.body(r),L.active(r,begin(r,x,c,ys,ls)),M.policy(c)))

def front(+r: L.Allocation, +x: Input, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals) -> W.Flow:
  +a = part(x)
  +m = M.policy(c)
  +regs = frame(r,x,c,ys,ls)
  ready = L.ready(r,a,c,ys,0n,L.initial(r,a,c,regs))
  body = L.rounds(r,V.size(a),ready,m)
  machine(r,x,c,ys,ls,L.choice(r,a,ys,regs,W.leave(L.exec(r,L.set(r,W.True32{},0n),
    W.leave(L.exec(r,W.End{},body,m)),m))))

def enter(+r: L.Allocation, +x: Input, +c: M.Context, +y: Nat, +ys: List<&2,Nat>, +ls: W.Locals) ->
  {P.path(evaluate(r,x,c,y <> ys,ls)) == front(r,x,c,y <> ys,ls) : W.Flow}:
  match r:
    case L.Flat{L.Source{}}: {==}
    case L.Flat{L.SourceNext{}}: {==}
    case L.Flat{L.SourceThird{}}: {==}
    case L.Flat{L.SourceLast{}}: {==}
    case L.Flat{L.Assert{}}: {==}
    case L.Flat{L.Parser{}}: {==}
    case L.Flat{L.ParserNext{}}: {==}
    case L.Flat{L.ParserThird{}}: {==}
    case L.Flat{L.ParserFourth{}}: {==}
    case L.Flat{L.ParserLast{}}: {==}
    case L.FirstTag{rest,row}: {==}
    case L.NextTag{rest,row}: {==}
    case L.LastTag{rest,row}: {==}
    case L.Edited{rest,fields,steps,head,table,node}: {==}

# Both exiting arms of token_is restore the alias global and retain
# the caller's two parameters, stack pointer and static images.
def preserved(sp: Nat, ls: W.Locals) -> W.Locals:
  L.preserved(sp,ls)

def expected(ls: W.Locals) -> W.Locals:
  L.expected(ls)

def Retained(+r: L.Allocation, base: W.Locals, ls: W.Locals) -> Type:
  {L.retain(r,ls) == L.base_frame(r,base) : W.Locals}

def Held(sp: Nat, base: W.Locals, ls: W.Locals) -> Type:
  {preserved(sp,ls) == expected(base) : W.Locals}

def Returned(+r: L.Allocation, c: M.Context, value: S.Value, +f: W.Flow) -> Type:
  match value:
    case S.Good{S.Bit{b}}:
      &ls: W.Locals ->
        {f == L.active(r,cell(r,b,ls)) : W.Flow} & Retained(r,M.saved(c),ls)
    case S.Fault{}: {f == W.Trap{} : W.Flow}
    case _: Empty

def before(+r: L.Allocation, +x: Input, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals) ->
  {L.frame(r,frame(r,x,c,ys,ls)) == W.SetAt{3n,W.Flag{False{}},L.retain(r,ls)} : W.Locals}:
  match r:
    case L.Flat{L.Source{}}: {==}
    case L.Flat{L.SourceNext{}}: {==}
    case L.Flat{L.SourceThird{}}: {==}
    case L.Flat{L.SourceLast{}}: {==}
    case L.Flat{L.Assert{}}: {==}
    case L.Flat{L.Parser{}}: {==}
    case L.Flat{L.ParserNext{}}: {==}
    case L.Flat{L.ParserThird{}}: {==}
    case L.Flat{L.ParserFourth{}}: {==}
    case L.Flat{L.ParserLast{}}: {==}
    case L.FirstTag{rest,row}: {==}
    case L.NextTag{rest,row}: {==}
    case L.LastTag{rest,row}: {==}
    case L.Edited{rest,fields,steps,head,table,node}: {==}

def saved(+r: L.Allocation, +x: Input, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals,
          ok: Retained(r,M.saved(c),ls)) ->
  L.Frame(r,c,frame(r,x,c,ys,ls)):
  %ok : {L.frame(r,frame(r,x,c,ys,ls)) == W.SetAt{3n,W.Flag{False{}},_} : W.Locals}
  before(r,x,c,ys,ls)

def smaller(ls: W.Locals) -> W.Locals:
  match ls:
    case W.SetAt{i,v,old}: old
    case _: W.BaseLocals{}

def unchanged(+r: L.Allocation, +ls: W.Locals, +b: Bool) ->
  {L.retain(r,W.SetAt{L.result(r),W.Flag{b},ls}) == smaller(L.frame(r,ls)) : W.Locals}:
  match r:
    case L.Flat{L.Source{}}: {==}
    case L.Flat{L.SourceNext{}}: {==}
    case L.Flat{L.SourceThird{}}: {==}
    case L.Flat{L.SourceLast{}}: {==}
    case L.Flat{L.Assert{}}: {==}
    case L.Flat{L.Parser{}}: {==}
    case L.Flat{L.ParserNext{}}: {==}
    case L.Flat{L.ParserThird{}}: {==}
    case L.Flat{L.ParserFourth{}}: {==}
    case L.Flat{L.ParserLast{}}: {==}
    case L.FirstTag{rest,row}: {==}
    case L.NextTag{rest,row}: {==}
    case L.LastTag{rest,row}: {==}
    case L.Edited{rest,fields,steps,head,table,node}: {==}

def restored(+r: L.Allocation, +c: M.Context, +ls: W.Locals, +b: Bool,
             ok: L.Frame(r,c,ls)) ->
  Retained(r,M.saved(c),W.SetAt{L.result(r),W.Flag{b},ls}):
  %ok : {L.retain(r,W.SetAt{L.result(r),W.Flag{b},ls}) == smaller(_) : W.Locals}
  unchanged(r,ls,b)

def alias(+r: L.Allocation, +c: M.Context, +ls: W.Locals, ok: L.Frame(r,c,ls)) ->
  {W.get(ls,L.outer(r)) == W.Flag{False{}} : W.Slot}:
  %ok : {W.get(ls,L.outer(r)) == W.get(_,3n) : W.Slot}
  {==}

def restore(+r: L.Allocation, +b: Bool, +ls: W.Locals, m: Nat, flag: W.Slot) -> W.Flow:
  +regs = cell(r,b,W.SetAt{L.result(r),W.Flag{b},ls})
  W.leave(L.exec(r,D.line([W.RestoreAliases{},W.Br{0n}]),
    W.push(flag,regs,W.EmptyStack{},L.state(r)),m))

def stored(+r: L.Allocation, +b: Bool, +ls: W.Locals, +m: Nat) ->
  {W.leave(L.exec(r,D.finish(r,L.result(r),0n),L.answer(r,b,ls),m)) ==
   restore(r,b,ls,m,W.get(ls,L.outer(r))) : W.Flow}:
  match r:
    case L.Flat{L.Source{}}: {==}
    case L.Flat{L.SourceNext{}}: {==}
    case L.Flat{L.SourceThird{}}: {==}
    case L.Flat{L.SourceLast{}}: {==}
    case L.Flat{L.Assert{}}: {==}
    case L.Flat{L.Parser{}}: {==}
    case L.Flat{L.ParserNext{}}: {==}
    case L.Flat{L.ParserThird{}}: {==}
    case L.Flat{L.ParserFourth{}}: {==}
    case L.Flat{L.ParserLast{}}: {==}
    case L.FirstTag{rest,row}: {==}
    case L.NextTag{rest,row}: {==}
    case L.LastTag{rest,row}: {==}
    case L.Edited{rest,fields,steps,head,table,node}: {==}

def exit(+r: L.Allocation, +c: M.Context, +b: Bool, +ls: W.Locals, ok: L.Frame(r,c,ls)) ->
  {W.leave(L.exec(r,D.finish(r,L.result(r),0n),L.answer(r,b,ls),M.policy(c))) ==
   L.active(r,cell(r,b,W.SetAt{L.result(r),W.Flag{b},ls})) : W.Flow}:
  %alias(r,c,ls,ok) :
    {W.leave(L.exec(r,D.finish(r,L.result(r),0n),L.answer(r,b,ls),M.policy(c))) ==
     restore(r,b,ls,M.policy(c),_) : W.Flow}
  stored(r,b,ls,M.policy(c))

def follow(+r: L.Allocation, +tail: W.Code, +f: W.Flow, +m: Nat, +g: W.Flow, done: {P.path(f) == g : W.Flow}) ->
  {P.path(W.leave(L.exec(r,tail,f,m))) == P.path(W.leave(L.exec(r,tail,g,m))) : W.Flow}:
  +out = L.exec(r,tail,g,m)
  %Equal.sym(W.Flow,P.path(W.leave(out)),P.path(W.leave(P.path(out))),P.leaving(out)) :
    {P.path(W.leave(L.exec(r,tail,f,m))) == _ : W.Flow}
  P.leave(L.exec(r,tail,f,m),P.path(L.exec(r,tail,g,m)),P.exec_limit(tail,f,m,g,L.budget(r),L.depth(r),done))

def complete(+r: L.Allocation, +c: M.Context, +b: Bool, +f: W.Flow, +ls: W.Locals,
             done: {P.path(f) == L.answer(r,b,ls) : W.Flow},
             ok: L.Frame(r,c,ls) & L.Frame(r,c,ls)) ->
  Returned(r,c,S.bit(b),finish(r,c,f)):
  (control,live) = ok
  +tail = D.finish(r,L.result(r),0n)
  +reg : W.Locals = W.SetAt{L.result(r),W.Flag{b},ls}
  +m = M.policy(c)
  (reg,
    %exit(r,c,b,ls,control) :
      {finish(r,c,f) == P.path(_) : W.Flow}
    follow(r,tail,f,m,L.answer(r,b,ls),done),
    restored(r,c,ls,b,live))

def found(+r: L.Allocation, +c: M.Context, +b: Bool, +f: W.Flow, hit: L.Found(r,c,b,P.path(f))) ->
  Returned(r,c,S.bit(b),finish(r,c,f)):
  (+ls,done,ok) = hit
  complete(r,c,b,f,ls,done,R.duplicate(W.Locals,L.frame(r,ls),L.kept(r,c),ok))

def compare(+r: L.Allocation, +c: M.Context, +a: V.Range, +ys: List<&2,Nat>, +ls: W.Locals,
            fit: V.Valid(a), ok: L.Frame(r,c,ls)) ->
  Returned(r,c,S.bit(V.same(a,V.whole(ys))),finish(r,c,L.compare_bytes(r,a,c,ys,ls))):
  found(r,c,V.same(a,V.whole(ys)),L.compare_bytes(r,a,c,ys,ls),L.checked(r,a,c,ys,ls,fit,ok))

def missing_frame(+r: L.Allocation, +x: Input, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals) ->
  {L.retain(r,missing(r,c,ys,begin(r,x,c,ys,ls))) == L.retain(r,ls) : W.Locals} &
  {L.retain(r,missing(r,c,ys,checked(r,x,begin(r,x,c,ys,ls)))) == L.retain(r,ls) : W.Locals}:
  match r:
    case L.Flat{L.Source{}}: ({==},{==})
    case L.Flat{L.SourceNext{}}: ({==},{==})
    case L.Flat{L.SourceThird{}}: ({==},{==})
    case L.Flat{L.SourceLast{}}: ({==},{==})
    case L.Flat{L.Assert{}}: ({==},{==})
    case L.Flat{L.Parser{}}: ({==},{==})
    case L.Flat{L.ParserNext{}}: ({==},{==})
    case L.Flat{L.ParserThird{}}: ({==},{==})
    case L.Flat{L.ParserFourth{}}: ({==},{==})
    case L.Flat{L.ParserLast{}}: ({==},{==})
    case L.FirstTag{rest,row}: ({==},{==})
    case L.NextTag{rest,row}: ({==},{==})
    case L.LastTag{rest,row}: ({==},{==})
    case L.Edited{rest,fields,steps,head,table,node}: ({==},{==})

def absent(+r: L.Allocation, +x: Input, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals,
           ok: Retained(r,M.saved(c),ls)) ->
  Retained(r,M.saved(c),missing(r,c,ys,begin(r,x,c,ys,ls))) &
  Retained(r,M.saved(c),missing(r,c,ys,checked(r,x,begin(r,x,c,ys,ls)))):
  +p = begin(r,x,c,ys,ls)
  %ok : {L.retain(r,missing(r,c,ys,p)) == _ : W.Locals} &
        {L.retain(r,missing(r,c,ys,checked(r,x,p))) == _ : W.Locals}
  missing_frame(r,x,c,ys,ls)

def slice(+r: L.Allocation, +c: M.Context, +bad: Bool, +ok: Bool, +value: S.Value, +hit: W.Flow,
          body: A.Truth(ok) -> Returned(r,c,value,hit)) ->
  Returned(r,c,K.guarded(bad,ok,value),guarded(bad,ok,hit)):
  match bad ok:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: body(Unit{})

def bounds(+r: L.Allocation, +c: M.Context, +order: Cmp, +value: S.Value, +hit: W.Flow,
           body: Returned(r,c,value,hit)) ->
  Returned(r,c,K.checked(order,value),access(order,hit)):
  match order:
    case LT{}: body
    case EQ{}: {==}
    case GT{}: {==}

def choose(+r: L.Allocation, +c: M.Context, +neg: Bool, +past: Bool, +y: Nat, +ys: List<&2,Nat>,
           +low: W.Locals, +high: W.Locals, +value: S.Value, +hit: W.Flow,
           vacant: Retained(r,M.saved(c),missing(r,c,y <> ys,low)) &
                   Retained(r,M.saved(c),missing(r,c,y <> ys,high)),
           body: Returned(r,c,value,hit)) ->
  Returned(r,c,K.paths(neg,past,y <> ys,value),paths(neg,past,empty(r,c,y <> ys,low),empty(r,c,y <> ys,high),hit)):
  match neg past:
    case True{} _:
      (a,_) = vacant
      (missing(r,c,y <> ys,low),{==},a)
    case False{} True{}:
      (_,b) = vacant
      (missing(r,c,y <> ys,high),{==},b)
    case False{} False{}: body

def result(+r: L.Allocation, +x: Input, +c: M.Context, +y: Nat, +ys: List<&2,Nat>, +ls: W.Locals,
           ok: Retained(r,M.saved(c),ls) & Retained(r,M.saved(c),ls)) ->
  Returned(r,c,X.same(data(x),rows(x),id(x),y <> ys),
    machine(r,x,c,y <> ys,ls,L.compare_bytes(r,part(x),c,y <> ys,frame(r,x,c,y <> ys,ls)))):
  (short,live) = ok
  +i = id(x)
  +n = S.rows(rows(x))
  +data = data(x)
  +rows = rows(x)
  +key : List<&2,Nat> = y <> ys
  +a = part(x)
  +first = begin(r,x,c,key,ls)
  +regs = frame(r,x,c,key,ls)
  +cmp = L.compare_bytes(r,a,c,key,regs)
  +f = finish(r,c,cmp)
  +value = S.bit(V.same(a,V.whole(key)))
  +bad = K.reject(data,current(x))
  +fits = V.fits(a)
  +g = K.guarded(bad,fits,value)
  +pass = guarded(bad,fits,f)
  +ord = Nat.cmp(i,n)
  %K.result(data,rows,i,key,value,p => {==}) : Returned(r,c,_,machine(r,x,c,key,ls,cmp))
  choose(r,c,Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)),y,ys,first,checked(r,x,first),
    K.checked(ord,g),access(ord,pass),absent(r,x,c,key,ls,short),
    bounds(r,c,ord,g,pass,slice(r,c,bad,fits,value,f,
      fit => compare(r,c,a,key,regs,fit,saved(r,x,c,key,ls,live)))))

def opened(+r: L.Allocation, +x: Input, +c: M.Context, +y: Nat, +ys: List<&2,Nat>, +ls: W.Locals) ->
  {P.path(evaluate(r,x,c,y <> ys,ls)) ==
   machine(r,x,c,y <> ys,ls,L.compare_bytes(r,part(x),c,y <> ys,frame(r,x,c,y <> ys,ls))) : W.Flow}:
  +key : List<&2,Nat> = y <> ys
  +a = part(x)
  +m = M.policy(c)
  +regs = frame(r,x,c,key,ls)
  +body = L.rounds(r,V.size(a),L.ready(r,a,c,key,0n,L.initial(r,a,c,regs)),m)
  %P.end_limit(body,m,L.budget(r),L.depth(r)) :
    {P.path(evaluate(r,x,c,key,ls)) == machine(r,x,c,key,ls,L.choice(r,a,key,regs,
      W.leave(L.exec(r,L.set(r,W.True32{},0n),W.leave(_),m)))) : W.Flow}
  enter(r,x,c,y,ys,ls)

def execute(+r: L.Allocation, +x: Input, +c: M.Context, +y: Nat, +ys: List<&2,Nat>, +ls: W.Locals,
            ok: Retained(r,M.saved(c),ls)) ->
  Returned(r,c,X.same(data(x),rows(x),id(x),y <> ys),P.path(evaluate(r,x,c,y <> ys,ls))):
  +key : List<&2,Nat> = y <> ys
  +cmp = L.compare_bytes(r,part(x),c,key,frame(r,x,c,key,ls))
  %Equal.sym(W.Flow,P.path(evaluate(r,x,c,key,ls)),machine(r,x,c,key,ls,cmp),opened(r,x,c,y,ys,ls)) :
    Returned(r,c,X.same(data(x),rows(x),id(x),key),_)
  result(r,x,c,y,ys,ls,R.duplicate(W.Locals,L.retain(r,ls),L.base_frame(r,M.saved(c)),ok))
