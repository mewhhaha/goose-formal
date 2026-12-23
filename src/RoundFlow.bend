import Base
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Wasm.bend as W

# SelectedFlow for code inside a loop round, for the rounds that
# follow it, and for the table that the function finally returns.
def inner(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.machine(~W.nested,code,f,m,0n,0n,0n)

def ended(f: W.Flow,m: Nat) -> {inner(W.End{},f,m) == f : W.Flow}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code,+b: Bool,+yes: W.Flow,+no: W.Flow,+m: Nat) ->
  {inner(code,W.Fork{b,yes,no},m) == W.Fork{b,inner(code,yes,m),inner(code,no,m)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,inner(W.End{},yes,m),yes,ended(yes,m)) :
        {W.Fork{b,yes,no} == W.Fork{b,_,inner(W.End{},no,m)} : W.Flow}
      %Equal.sym(W.Flow,inner(W.End{},no,m),no,ended(no,m)) : {W.Fork{b,yes,no} == W.Fork{b,yes,_} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def through(+code: W.Code,+f: W.Flow,+m: Nat) -> {G.path(inner(code,f,m)) == G.path(inner(code,G.path(f),m)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      %Equal.sym(W.Flow,inner(code,W.Fork{True{},yes,no},m),W.Fork{True{},inner(code,yes,m),inner(code,no,m)},split(code,True{},yes,no,m)) :
        {G.path(_) == G.path(inner(code,G.path(yes),m)) : W.Flow}
      through(code,yes,m)
    case W.Fork{False{},+yes,+no}:
      %Equal.sym(W.Flow,inner(code,W.Fork{False{},yes,no},m),W.Fork{False{},inner(code,yes,m),inner(code,no,m)},split(code,False{},yes,no,m)) :
        {G.path(_) == G.path(inner(code,G.path(no),m)) : W.Flow}
      through(code,no,m)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Trap{}: {==}

def exec(+code: W.Code,+f: W.Flow,+m: Nat,+g: W.Flow,ok: {G.path(f) == g : W.Flow}) ->
  {G.path(inner(code,f,m)) == G.path(inner(code,g,m)) : W.Flow}:
  %ok : {G.path(inner(code,f,m)) == G.path(inner(code,_,m)) : W.Flow}
  through(code,f,m)

def turning(+f: W.Flow,+n: Nat,+body: W.Code,+m: Nat) ->
  {G.path(W.rounds(n,body,f,m)) == G.path(W.rounds(n,body,G.path(f),m)) : W.Flow}:
  match f n:
    case W.Fork{True{},yes,no} 0n: turning(yes,0n,body,m)
    case W.Fork{True{},yes,no} 1n+ +k: turning(yes,1n+k,body,m)
    case W.Fork{False{},yes,no} 0n: turning(no,0n,body,m)
    case W.Fork{False{},yes,no} 1n+ +k: turning(no,1n+k,body,m)
    case W.Run{ls,s,st} _: {==}
    case W.Jump{d,ls,st} _: {==}
    case W.Exited{x,st} _: {==}
    case W.Trap{} _: {==}

def rounds(+n: Nat,+body: W.Code,+f: W.Flow,+m: Nat,+g: W.Flow,ok: {G.path(f) == g : W.Flow}) ->
  {G.path(W.rounds(n,body,f,m)) == G.path(W.rounds(n,body,g,m)) : W.Flow}:
  %ok : {G.path(W.rounds(n,body,f,m)) == G.path(W.rounds(n,body,_,m)) : W.Flow}
  turning(f,n,body,m)

def table(+f: W.Flow,+k: Nat,+r: S.Value) -> {W.revision_result(f,k,r) == W.revision_result(G.path(f),k,r) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: table(yes,k,r)
    case W.Fork{False{},yes,no}: table(no,k,r)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Trap{}: {==}

def result(+f: W.Flow,+k: Nat,+r: S.Value,+g: W.Flow,ok: {G.path(f) == g : W.Flow}) ->
  {W.revision_result(f,k,r) == W.revision_result(g,k,r) : S.Value}:
  %ok : {W.revision_result(f,k,r) == W.revision_result(_,k,r) : S.Value}
  table(f,k,r)
