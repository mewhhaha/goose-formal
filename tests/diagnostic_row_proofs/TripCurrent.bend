import Base
import ./Wasm.bend as W
import ./Signed.bend as Z
import ./DiagnosticGrid.bend as D
import ./TripLoop.bend as T
import ./TripRestore.bend as R

# The source rotation returns only the previous two arrays. A new
# outer iteration keeps the same curr argument. Prove the exact word
# history retained for this third row on every successful loop exit.
def retained(before:W.WordWrites,out:R.Finish) -> W.WordWrites:
  match out:
    case R.SweepFault{}: before
    case R.SweepDone{j,ls,g}: D.curr(g)

def Preserves(+g:D.Grid,out:R.Finish) -> Type:
  {retained(D.curr(g),out) == D.curr(g) : W.WordWrites}

def step(+s:T.Stage,+i:Nat,+g:D.Grid) ->
  {D.curr(T.updated(s,i,g)) == D.curr(g) : W.WordWrites}:
  match s g:
    case T.Seed{} D.Rows{a,b,c,x,y,z}: {==}
    case T.Rotate{} D.Rows{a,b,c,x,y,z}: {==}

def previous(+s:T.Stage,+i:Nat,+g:D.Grid,+out:R.Finish,ok:Preserves(T.updated(s,i,g),out)) ->
  Preserves(g,out):
  match out:
    case R.SweepFault{}: {==}
    case R.SweepDone{j,ls,+here}:
      Equal.trans(W.WordWrites,D.curr(here),D.curr(T.updated(s,i,g)),D.curr(g),ok,step(s,i,g))

def selected(+g:D.Grid,+a:R.Finish,+b:R.Finish,yes:Bool,left:Preserves(g,a),right:Preserves(g,b)) ->
  Preserves(g,Bool.pick(R.Finish,yes,a,b)):
  match yes:
    case True{}: left
    case False{}: right

def complete(k:Nat,+s:T.Stage,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid) ->
  Preserves(g,R.finish(k,s,i,n,p,xs,ls,g)):
  match k:
    case 0n: {==}
    case 1n++t:
      +writes = T.writes(s,i,g,T.args(s,i,n,p,xs,ls))
      +rows = T.updated(s,i,g)
      +next = R.finish(t,s,1n+i,n,p,xs,writes,rows)
      +valid = Nat.is_lt(i,65n)
      selected(g,R.SweepDone{i,ls,g},Bool.pick(R.Finish,valid,next,R.SweepFault{}),Cmp.is_ge(Z.compare(i,n)),{==},
        selected(g,next,R.SweepFault{},valid,previous(s,i,g,next,complete(t,s,1n+i,n,p,xs,writes,rows)),{==}))
