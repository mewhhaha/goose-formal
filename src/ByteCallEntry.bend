import Base
import ./ByteCallCode.bend as C
import ./ByteCallLoop.bend as L
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteGuard.bend as H
import ./ByteTests.bend as X
import ./FieldMachine.bend as F
import ./FieldMemo.bend as P
import ./Memo.bend as M
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def types(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,h,_}}}: h
    case _: W.Unknown{}

def params(p: W.Slot,i: Nat,f: Bool) -> W.Locals:
  W.SetAt{0n,p,W.SetAt{1n,W.Long{i},T.policy(f)}}

# The registers in front of the loop header. The three memo misses
# leave different words in locals 6 to 8.
def frame(+p: W.Slot,+ys: List<&2,List<&2,Nat>>,+i: Nat,f: Bool,+bits: Nat,+known: W.Slot) -> W.Locals:
  +header = types(p)
  +r = T.table(header)
  init : W.Locals = W.SetAt{4n,W.Flag{False{}},W.SetAt{9n,W.Long{i},W.SetAt{3n,p,params(p,i,f)}}}
  ty : W.Locals = W.SetAt{6n,W.Long{D.cell(ys,i,0n)},W.SetAt{10n,r,W.SetAt{3n,header,W.SetAt{5n,header,init}}}}
  read : W.Locals = W.SetAt{5n,W.Flag{False{}},W.SetAt{4n,W.Flag{False{}},W.SetAt{6n,W.Long{i},W.SetAt{3n,p,ty}}}}
  old : W.Locals = W.SetAt{9n,W.Long{D.cell(ys,i,23n)},W.SetAt{9n,r,W.SetAt{3n,header,read}}}
  slot : W.Locals = W.SetAt{6n,known,W.SetAt{7n,known,W.SetAt{6n,W.Long{bits},W.SetAt{8n,W.Long{bits},old}}}}
  W.SetAt{6n,r,W.SetAt{3n,header,slot}}

def raw(+u: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,f: Bool,m: Nat,mode: C.Mode) -> S.Value:
  C.observe(xs,C.exec(C.whole(u),C.start(params(T.owner(a,xs),i,f),ys),m,mode))

def scan(+u: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,f: Bool,
         +m: Nat,+mode: C.Mode,bits: Nat,known: W.Slot) -> S.Value:
  +m = m
  +mode = mode
  out = C.exec(u,C.start(T.cursor(D.cell(ys,i,4n),frame(T.owner(a,xs),ys,i,f,bits,known)),ys),m,mode)
  sent = C.exec(C.rest(),W.leave(C.exec(W.End{},W.leave(out),m,mode)),m,mode)
  C.observe(xs,C.exec(C.last(),W.leave(sent),m,mode))

def body(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+no: S.Value,
         x: S.Value,y: S.Value,z: S.Value) -> S.Value:
  +record = D.record(xs,ys)
  +o = Nat.cmp(i,n)
  +row = S.row_at(ys,i)
  read = H.memo(record,o,D.cell(ys,i,23n),S.sum(64n,i,1n),H.root(xs,row,Z.compare(i,0n),o,no,Q.load(1n,o,x)),
    H.root(xs,row,Z.compare(i,0n),o,no,Q.load(1n,o,y)),H.root(xs,row,Z.compare(i,0n),o,no,Q.load(1n,o,z)))
  H.gates(D.early(i),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)),o,
    Nat.is_eq(D.cell(ys,i,0n),8n),record,read)

def loops(+n: Nat,+u: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
          +m: Nat,+mode: C.Mode) -> S.Value:
  +bits = M.extract(D.cell(ys,i,23n),0n)
  body(n,xs,ys,i,T.write(n,xs,ys,i,f,False{}),
    scan(u,a,xs,ys,i,f,m,mode,bits,W.Long{S.signed_shift(bits,1n)}),
    scan(u,a,xs,ys,i,f,m,mode,bits,W.Limit{True{},0n}),
    scan(u,a,xs,ys,i,f,m,mode,0n,W.Limit{True{},0n}))

def enter(+u: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+m: Nat,+mode: C.Mode) ->
  {raw(u,a,xs,ys,i,f,m,mode) == loops(S.rows(T.initial(a)),u,a,xs,ys,i,f,m,mode) : S.Value}:
  match a f mode:
    case T.At{r,d,h,e,g,zs} True{} C.Top{_}: {==}
    case T.At{r,d,h,e,g,zs} True{} C.Round{}: {==}
    case T.At{r,d,h,e,g,zs} False{} C.Top{_}: {==}
    case T.At{r,d,h,e,g,zs} False{} C.Round{}: {==}

def scanned(+n: Nat,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
            +m: Nat,+mode: C.Mode,+bits: Nat,+known: W.Slot,length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {scan(W.unroll(n,C.ops()),a,xs,ys,i,f,m,mode,bits,known) == L.goal(n,a,xs,ys,i,D.cell(ys,i,4n),f) : S.Value}:
  +base = frame(T.owner(a,xs),ys,i,f,bits,known)
  +j = D.cell(ys,i,4n)
  +flow = W.leave(C.exec(W.unroll(n,C.ops()),C.start(T.cursor(j,base),ys),m,mode))
  %Equal.sym(W.Flow,C.exec(W.End{},flow,m,mode),flow,C.ended(flow,m,mode)) :
    {C.observe(xs,C.exec(C.last(),W.leave(C.exec(C.rest(),W.leave(_),m,mode)),m,mode)) == L.goal(n,a,xs,ys,i,j,f) : S.Value}
  L.simulate(n,a,xs,ys,i,j,f,base,m,mode,length,{==},{==},{==})

def written(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+v: Bool,+m: Nat,
            length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {L.out(a,xs,ys,i,f,v) == P.source(xs,ys,i,f,v,False{},S.Modulo{m}) : S.Value}:
  %length : {T.write(_,xs,ys,i,f,v) == P.source(xs,ys,i,f,v,False{},S.Modulo{m}) : S.Value}
  F.execution(f,xs,ys,i,v,m)

def settled(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+m: Nat,+mode: C.Mode,
            +length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {loops(S.rows(ys),W.unroll(1n+S.rows(xs),C.ops()),a,xs,ys,i,f,m,mode) ==
   X.expression(xs,ys,i,False{},S.Modulo{m},L.out(a,xs,ys,i,f,True{}),L.out(a,xs,ys,i,f,False{})) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +u = W.unroll(n,C.ops())
  +bits = M.extract(D.cell(ys,i,23n),0n)
  +value : W.Slot = W.Long{S.signed_shift(bits,1n)}
  +unknown : W.Slot = W.Limit{True{},0n}
  +yes = L.out(a,xs,ys,i,f,True{})
  +no = L.out(a,xs,ys,i,f,False{})
  %Equal.sym(Nat,S.rows(ys),S.rows(T.initial(a)),length) :
    {body(S.rows(ys),xs,ys,i,T.write(_,xs,ys,i,f,False{}),scan(u,a,xs,ys,i,f,m,mode,bits,value),
      scan(u,a,xs,ys,i,f,m,mode,bits,unknown),scan(u,a,xs,ys,i,f,m,mode,0n,unknown)) ==
     X.expression(xs,ys,i,False{},S.Modulo{m},yes,no) : S.Value}
  H.select(xs,ys,i,no,yes,scan(u,a,xs,ys,i,f,m,mode,bits,value),scan(u,a,xs,ys,i,f,m,mode,bits,unknown),
    scan(u,a,xs,ys,i,f,m,mode,0n,unknown),m,scanned(n,a,xs,ys,i,f,m,mode,bits,value,length),
    scanned(n,a,xs,ys,i,f,m,mode,bits,unknown,length),scanned(n,a,xs,ys,i,f,m,mode,0n,unknown,length))

# The compiled query agrees with the source rule for every table,
# including faults. The receiver header can name an older type table.
def execution(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+m: Nat,+mode: C.Mode,
              +length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {raw(W.unroll(1n+S.rows(xs),C.ops()),a,xs,ys,i,f,m,mode) == X.source(xs,ys,i,f,False{},S.Modulo{m}) : S.Value}:
  +u = W.unroll(1n+S.rows(xs),C.ops())
  +p : S.Policy = S.Modulo{m}
  +start = raw(u,a,xs,ys,i,f,m,mode)
  %written(a,xs,ys,i,f,True{},m,length) :
    {start == X.expression(xs,ys,i,False{},p,_,P.source(xs,ys,i,f,False{},False{},p)) : S.Value}
  %written(a,xs,ys,i,f,False{},m,length) :
    {start == X.expression(xs,ys,i,False{},p,L.out(a,xs,ys,i,f,True{}),_) : S.Value}
  %settled(a,xs,ys,i,f,m,mode,length) : {start == _ : S.Value}
  %Equal.sym(Nat,S.rows(ys),S.rows(T.initial(a)),length) : {start == loops(_,u,a,xs,ys,i,f,m,mode) : S.Value}
  enter(u,a,xs,ys,i,f,m,mode)
