import Base
import ./DiagnosticLoad.bend as Rows
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./DiagnosticIndex.bend as I
import ./DiagnosticWord.bend as U
import ./DiagnosticGrid.bend as D
import ./TripCopy.bend as C

# Keep the resolver call on both reads, including the repeated read
# when the first comparison admits a better candidate.
def load(tail: W.Code) -> W.Code:
  W.Step{W.Small32{8n},W.Call{W.Groups{125n,23n},2n,T.callee3069(),W.Step{W.Load64{},tail}}}

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(W.looped_within(code,f,m,3120n))

def lookup(k: Nat,j: Nat,ls: W.Locals,rows: W.WordSpans,+m: Nat,tail: W.Code) -> W.Flow:
  args : W.Stack = W.Push{W.Scaled{j,8n},W.Push{W.Frame{Nat.mul(k,8n)},W.EmptyStack{}}}
  run(load(tail),W.step_with(W.Add32{},args,ls,U.live(rows),m,0n),m)

def checked(+k: Nat,+j: Nat,ls: W.Locals,rows: W.WordSpans,m: Nat,tail: W.Code) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ge(j,65n),W.Trap{},lookup(k,j,ls,rows,m,tail))

def access(+k: Nat,+j: Nat,+v: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,+tail: W.Code,
           fit: {Nat.is_lt(j,65n) == True{} : Bool},
           address: {I.indexed(Nat.mul(k,8n),j,3120n,rows,ls,m) ==
                     I.computed(I.address(k,j),3120n,rows,ls) : W.Flow},
           read: {U.read(I.address(k,j),ls,rows,m) == U.loaded(v,ls,rows) : W.Flow}) ->
  {checked(k,j,ls,rows,m,tail) == run(tail,U.loaded(v,ls,rows),m) : W.Flow}:
  +finished = run(tail,U.loaded(v,ls,rows),m)
  +at = I.address(k,j)
  +p = run(load(tail),I.computed(at,3120n,rows,ls),m)
  %Equal.sym(Bool,Nat.is_ge(j,65n),False{},C.below(j,fit)) :
    {Bool.pick(W.Flow,_,W.Trap{},lookup(k,j,ls,rows,m,tail)) == finished : W.Flow}
  %Equal.sym(W.Flow,lookup(k,j,ls,rows,m,tail),p,C.address(load(tail),k,j,ls,rows,m,address)) :
    {_ == finished : W.Flow}
  C.read(tail,at,v,ls,rows,m,read)

def loaded(+r: Rows.Row,+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+tail: W.Code,
           +fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {checked(Rows.base(r),j,ls,C.rows(g),m,tail) ==
   run(tail,U.loaded(Rows.value(r,j,g),ls,C.rows(g)),m) : W.Flow}:
  match r g:
    case Rows.Prev2{} D.Rows{+a,+b,+c,+x,+y,+z}:
      access(0n,j,W.word_value(Nat.mul(j,8n),a),ls,I.rows(a,b,c,x,y,z),m,tail,fit,
        I.prev2(j,ls,m,a,b,c,x,y,z,U.valid(j,fit)),
        U.prev2_read(j,0n,ls,m,a,b,c,x,y,z,fit))
    case Rows.Prev{} D.Rows{+a,+b,+c,+x,+y,+z}:
      access(65n,j,W.word_value(Nat.mul(j,8n),b),ls,I.rows(a,b,c,x,y,z),m,tail,fit,
        I.prev(j,ls,m,a,b,c,x,y,z,U.valid(j,fit)),
        U.prev_read(j,0n,ls,m,a,b,c,x,y,z,fit))
    case Rows.Curr{} D.Rows{+a,+b,+c,+x,+y,+z}:
      access(130n,j,W.word_value(Nat.mul(j,8n),c),ls,I.rows(a,b,c,x,y,z),m,tail,fit,
        I.curr(j,ls,m,a,b,c,x,y,z,U.valid(j,fit)),
        U.curr_read(j,0n,ls,m,a,b,c,x,y,z,fit))
