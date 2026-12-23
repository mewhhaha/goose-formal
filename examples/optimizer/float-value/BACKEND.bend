import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./RowMemory.bend as Mem
import ./CallPath.bend as Path
import ./CallResult.bend as Out
import ./SelectedFlow.bend as P
import ./FloatSource.bend as FS
import ./Signed.bend as Z
import ./ScalarCall.bend as A
import ./RowRange.bend as D
import ./NumericRange.bend as NR
import ./NumericState.bend as NS
import ./NumericForm.bend as NF
import ./NumericChoice.bend as NC
import ./NumericMachine.bend as NA
import ./NumericBranches.bend as NX

# The query runs in its own frame, with the record and the type.
def frame(+xs: List<&2,List<&2,Nat>>,id: Nat,r: Nat,p: Nat,h: Nat) -> W.Locals:
  W.SetAt{0n,W.get(T.inputs(xs,0n,0n,r,p,h),0n),W.SetAt{1n,W.Long{id},W.BaseLocals{}}}

def query(+xs: List<&2,List<&2,Nat>>,id: Nat,r: Nat,p: Nat,h: Nat,m: Nat) -> W.Flow:
  W.limited(Out.callee(T.code()),W.Run{frame(xs,id,r,p,h),W.EmptyStack{},W.Plain{W.Saved{}}},m,1n+S.rows(xs))

def called(+xs: List<&2,List<&2,Nat>>,+id: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {Out.exact(query(xs,id,r,p,h,m)) == NC.run(xs,id,S.Modulo{m}) : S.Value}:
  %NX.open(True{},xs,id,Mem.At{r,p,h},frame(xs,id,r,p,h),m) : {Out.exact(query(xs,id,r,p,h,m)) == _ : S.Value}
  {==}

# The instructions after the call: the conversions, the unchanged value
# and the shared return.
def convert() -> W.Code:
  W.Step{W.Const64{10n},W.Step{W.Ne64{},W.Step{W.BrIf{0n},W.Step{W.Get{2n},W.Step{W.Demote{},
    W.Step{W.Promote{},W.Step{W.Set{3n},W.Step{W.Br{1n},W.End{}}}}}}}}}

def keep() -> W.Code:
  W.Step{W.Get{2n},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}

def leave() -> W.Code:
  W.Step{W.Get{4n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}}

def rest(f: W.Flow,+m: Nat,+n: Nat) -> W.Flow:
  W.limited(leave(),W.leave(W.limited(keep(),W.leave(W.limited(convert(),f,m,n)),m,n)),m,n)

def caller(+xs: List<&2,List<&2,Nat>>,ty: Nat,x: Nat,r: Nat,p: Nat,h: Nat) -> W.Locals:
  W.SetAt{4n,W.Saved{},T.inputs(xs,ty,x,r,p,h)}

def enter(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+x: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ty,x,r,p,h),m,xs) ==
   W.observe(rest(W.resume(query(xs,S.bits64(ty),r,p,h,m),caller(xs,ty,x,r,p,h)),m,1n+S.rows(xs))) : S.Value}:
  {==}

def through(+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {P.path(f) == g : W.Flow}) ->
  {W.observe(rest(f,m,n)) == W.observe(rest(g,m,n)) : S.Value}:
  +a = W.limited(convert(),f,m,n)
  +b = W.limited(convert(),g,m,n)
  +x = W.limited(keep(),W.leave(a),m,n)
  +y = W.limited(keep(),W.leave(b),m,n)
  Path.observe(rest(f,m,n),rest(g,m,n),
    Path.block_at(leave(),x,y,m,n,Path.block_at(keep(),a,b,m,n,P.exec_at(convert(),f,m,n,g,ok))))

# The query returns a word or traps, so no other state reaches the caller.
def Settled(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Word{_}}: Unit
    case _: Empty

def either(b: Bool,x: S.Value,y: S.Value,yes: Settled(x),no: Settled(y)) -> Settled(S.choose(S.bit(b),x,y)):
  match b:
    case True{}: yes
    case False{}: no

def found(order: Cmp,v: Nat,x: Nat,i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},S.within(Cmp.is_lt(order),S.word(v)),S.word(x)),S.word(i),tail)

def hits(+order: Cmp,+v: Nat,+x: Nat,+i: Nat,+tail: S.Value,ok: Settled(tail)) ->
  Settled(found(order,v,x,i,tail)):
  match order:
    case LT{}: either(Nat.is_eq(v,x),S.word(i),tail,Unit{},ok)
    case EQ{}: Unit{}
    case GT{}: Unit{}

def scanned(n: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,+m: Nat) ->
  Settled(NR.scan(n,xs,id,NR.field(xs,id),first,i,S.Modulo{m})):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +w = NR.field(xs,id)
      +tail = NR.scan(k,xs,id,w,first,D.next(i),S.Modulo{m})
      +order = Nat.cmp(i,S.rows(xs))
      either(Cmp.is_lt(Z.compare(i,NS.limit(first))),found(order,NR.field(xs,i),w,i,tail),S.word(id),
        hits(order,NR.field(xs,i),w,i,tail,scanned(k,xs,id,first,D.next(i),m)),Unit{})

def inside(b: Bool,v: S.Value,ok: Settled(v)) -> Settled(S.within(b,v)):
  match b:
    case True{}: ok
    case False{}: Unit{}

def word(+xs: List<&2,List<&2,Nat>>,+id: Nat,+m: Nat) -> Settled(NC.run(xs,id,S.Modulo{m})):
  +p : S.Policy = S.Modulo{m}
  +r = S.row_at(xs,id)
  +n : Nat = 1n+S.rows(xs)
  +w = NR.field(xs,id)
  +six = NR.scan(n,xs,id,w,6n,6n,p)
  +two = NR.scan(n,xs,id,w,2n,2n,p)
  +tail = S.choose(S.bit(NC.unsigned(r)),six,two)
  +single = S.choose(S.bit(Nat.is_eq(S.cell(r,2n),32n)),S.word(10n),S.word(11n))
  +stored = S.choose(S.bit(Nat.is_eq(S.cell(r,10n),1n)),S.word(5n),tail)
  +other = S.choose(S.bit(Nat.is_ne(S.cell(r,0n),3n)),S.word(id),stored)
  +read = S.choose(S.bit(Nat.is_eq(S.cell(r,0n),4n)),single,other)
  +body = S.within(Nat.is_lt(id,S.rows(xs)),read)
  either(Cmp.is_lt(Z.compare(id,0n)),S.word(id),S.choose(S.bit(Cmp.is_le(Z.compare(id,11n))),S.word(id),body),Unit{},
    either(Cmp.is_le(Z.compare(id,11n)),S.word(id),body,Unit{},
      inside(Nat.is_lt(id,S.rows(xs)),read,
        either(Nat.is_eq(S.cell(r,0n),4n),single,other,
          either(Nat.is_eq(S.cell(r,2n),32n),S.word(10n),S.word(11n),Unit{},Unit{}),
          either(Nat.is_ne(S.cell(r,0n),3n),S.word(id),stored,Unit{},
            either(Nat.is_eq(S.cell(r,10n),1n),S.word(5n),tail,Unit{},
              either(NC.unsigned(r),six,two,scanned(n,xs,id,6n,6n,m),scanned(n,xs,id,2n,2n,m))))))))

def arms(+single: Bool,+wide: Bool,+y: Nat,+x: Nat) ->
  {S.choose(S.bit(Bool.not(single)),S.f64(x),
     S.choose(S.bit(wide),S.choose(S.bit(S.ordered32(y)),S.f64(S.promoted32(y)),S.Fault{}),S.Fault{})) ==
   S.choose(S.bit(single),S.promote(S.choose(S.bit(wide),S.f32(y),S.Fault{})),S.f64(x)) : S.Value}:
  match single wide:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def after(+v: S.Value,+f: W.Flow,+xs: List<&2,List<&2,Nat>>,+ty: Nat,+x: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat,+n: Nat,
          scalar: Settled(v),ok: Out.Returns(v,caller(xs,ty,x,r,p,h),W.EmptyStack{},P.path(f))) ->
  {W.observe(rest(f,m,n)) == FS.branch(v,x,S.Modulo{m}) : S.Value}:
  match v:
    case S.Fault{}: through(f,W.Trap{},m,n,ok)
    case S.Good{S.Word{+k}}:
      +g = A.push(S.Word{k},caller(xs,ty,x,r,p,h),W.EmptyStack{})
      %Equal.sym(S.Value,W.observe(rest(f,m,n)),W.observe(rest(g,m,n)),through(f,g,m,n,ok)) :
        {_ == FS.branch(S.word(k),x,S.Modulo{m}) : S.Value}
      arms(Nat.is_eq(k,10n),S.ordered64(x),S.demoted64(x),x)
    case S.Good{S.Bit{_}}:
      match scalar:
    case S.Good{S.Limit{_,_}}:
      match scalar:
    case S.Good{S.Power{_}}:
      match scalar:
    case S.Good{S.Flags{_}}:
      match scalar:
    case S.Good{S.Int{_,_}}:
      match scalar:
    case S.Good{S.Float{_,_}}:
      match scalar:
    case S.Good{S.View{_,_,_}}:
      match scalar:
    case S.Good{S.Pair{_,_}}:
      match scalar:
    case S.Good{S.Buffer{_,_}}:
      match scalar:
    case S.Good{S.Table{_}}:
      match scalar:
    case S.Good{S.Row{_}}:
      match scalar:
    case S.Good{S.PendingRow{_}}:
      match scalar:
    case S.Good{S.EmptyRecord{}}:
      match scalar:
    case S.Good{S.Field{_,_,_}}:
      match scalar:

def T.execution(xs,ty,x,r,p,h,m):
  +xs = xs
  +ty = ty
  +x = x
  +r = r
  +p = p
  +h = h
  +m = m
  +id = S.bits64(ty)
  +ls = caller(xs,ty,x,r,p,h)
  +n : Nat = 1n+S.rows(xs)
  +f = W.resume(query(xs,id,r,p,h,m),ls)
  +v = NC.run(xs,id,S.Modulo{m})
  +mod : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,W.walk(T.code(),T.inputs(xs,ty,x,r,p,h),m,xs),W.observe(rest(f,m,n)),enter(xs,ty,x,r,p,h,m)) :
    {_ == G.eval(C.tree(),C.inputs(xs,ty,x),mod) : S.Value}
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ty,x),mod),FS.branch(NF.run(xs,id,mod),x,mod),FS.raw(xs,ty,x,mod)) :
    {W.observe(rest(f,m,n)) == _ : S.Value}
  %Equal.sym(S.Value,NF.run(xs,id,mod),v,NC.normal(xs,id,mod)) :
    {W.observe(rest(f,m,n)) == FS.branch(_,x,mod) : S.Value}
  after(v,f,xs,ty,x,r,p,h,m,n,word(xs,id,m),
    %called(xs,id,r,p,h,m) : Out.Returns(_,ls,W.EmptyStack{},P.path(f))
    Out.resume(query(xs,id,r,p,h,m),ls,W.EmptyStack{}))
