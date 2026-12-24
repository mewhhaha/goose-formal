import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./CallPath.bend as Path
import ./CallResult.bend as Out
import ./SelectedFlow.bend as P
import ./FloatSource.bend as FS
import ./ScalarCall.bend as A
import ./NumericState.bend as NS
import ./NumericForm.bend as NF
import ./NumericChoice.bend as NC
import ./NumericBranches.bend as NX
import ./NumericWord.bend as NW

# The query runs in its own frame, with the record and the type.
def frame(+xs: List<&2,List<&2,Nat>>,id: Nat,r: Nat,p: Nat,h: Nat) -> W.Locals:
  W.SetAt{0n,W.get(T.inputs(xs,0n,0n,r,p,h),0n),W.SetAt{1n,W.Long{id},W.BaseLocals{}}}

def query(+xs: List<&2,List<&2,Nat>>,id: Nat,r: Nat,p: Nat,h: Nat,m: Nat) -> W.Flow:
  W.limited(Out.callee(T.code()),W.Run{frame(xs,id,r,p,h),W.EmptyStack{},W.Plain{W.Saved{}}},m,1n+S.rows(xs))

def called(+xs: List<&2,List<&2,Nat>>,+id: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {Out.exact(query(xs,id,r,p,h,m)) == NC.run(xs,id,S.Modulo{m}) : S.Value}:
  %NX.open(True{},xs,id,NS.Alone{r,p,h},frame(xs,id,r,p,h),m) : {Out.exact(query(xs,id,r,p,h,m)) == _ : S.Value}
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

def arms(+single: Bool,+wide: Bool,+y: Nat,+x: Nat) ->
  {S.choose(S.bit(Bool.not(single)),S.f64(x),
     S.choose(S.bit(wide),S.choose(S.bit(S.ordered32(y)),S.f64(S.promoted32(y)),S.Fault{}),S.Fault{})) ==
   S.choose(S.bit(single),S.promote(S.choose(S.bit(wide),S.f32(y),S.Fault{})),S.f64(x)) : S.Value}:
  match single wide:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def after(+v: S.Value,+f: W.Flow,+xs: List<&2,List<&2,Nat>>,+ty: Nat,+x: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat,+n: Nat,
          scalar: NW.Settled(v),ok: Out.Returns(v,caller(xs,ty,x,r,p,h),W.EmptyStack{},P.path(f))) ->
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
  after(v,f,xs,ty,x,r,p,h,m,n,NW.word(xs,id,m),
    %called(xs,id,r,p,h,m) : Out.Returns(_,ls,W.EmptyStack{},P.path(f))
    Out.resume(query(xs,id,r,p,h,m),ls,W.EmptyStack{}))
