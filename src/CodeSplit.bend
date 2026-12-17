import Base
import ./Wasm.bend as W

# Split a linked quote at a structured instruction boundary. Each proof
# that uses a split checks the reconstructed term against the whole quote.
def after(k: Nat,c: W.Code) -> W.Code:
  match k c:
    case 0n rest: rest
    case 1n+n W.Step{_,t}: after(n,t)
    case 1n+n W.Call{_,_,_,t}: after(n,t)
    case 1n+n W.Block{_,t}: after(n,t)
    case 1n+n W.Loop{_,t}: after(n,t)
    case 1n+n W.If32{_,_,t}: after(n,t)
    case 1n+n W.If64{_,_,t}: after(n,t)
    case 1n+n W.IfElse{_,_,t}: after(n,t)
    case 1n+n W.IfVoid{_,t}: after(n,t)
    case _ _: W.End{}

def take(k: Nat,c: W.Code,next: W.Code) -> W.Code:
  match k c:
    case 0n _: next
    case 1n+n W.Step{i,t}: W.Step{i,take(n,t,next)}
    case 1n+n W.Call{idx,a,b,t}: W.Call{idx,a,b,take(n,t,next)}
    case 1n+n W.Block{b,t}: W.Block{b,take(n,t,next)}
    case 1n+n W.Loop{b,t}: W.Loop{b,take(n,t,next)}
    case 1n+n W.If32{y,z,t}: W.If32{y,z,take(n,t,next)}
    case 1n+n W.If64{y,z,t}: W.If64{y,z,take(n,t,next)}
    case 1n+n W.IfElse{y,z,t}: W.IfElse{y,z,take(n,t,next)}
    case 1n+n W.IfVoid{y,t}: W.IfVoid{y,take(n,t,next)}
    case _ _: W.End{}

def body(c: W.Code) -> W.Code:
  match c:
    case W.Block{b,t}: b
    case W.Loop{b,t}: b
    case _: W.End{}

def block(k: Nat,c: W.Code) -> W.Code:
  body(after(k,c))

def swap(+k: Nat,+c: W.Code,b: W.Code) -> W.Code:
  take(k,c,W.Block{b,after(1n+k,c)})
