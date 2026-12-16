import Base
import ./Capture.bend as C
import ./EventAllocation.bend as A
import ./EventMachine.bend as E
import ./EventReturn.bend as D
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def program(+fuel: Nat, +events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>,
            +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat,
            +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {W.emit_with(Target.code(),Target.inputs(events,enabled,code,locals,params,ty,r,d,h,b,k,p,q),m,11n,fuel) ==
   D.machine(events,enabled,code,locals,ty,A.slot(params,locals),L.opcode(),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},fuel,k,m) : S.Value}:
  {==}

# Abstract the continuation to keep the allocation proof independent of
# the byte writer. Check the reconstructed expression before executing it.
def prefix(body: G.Expr) -> G.Expr:
  G.Block{G.Let{26n,G.Call{1n,G.Let{2n,G.Name{0n},G.Let{3n,G.Name{1n},C.body1()}}},
    G.Let{5n,G.First{G.Name{26n}},body}}}

def tail(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.Let{_,_,G.Let{_,_,body}}}:
      body
    case _:
      G.Abort{}

def body(env: G.Env) -> G.Expr:
  G.prepare(tail(C.tree()),env)

def split(+env: G.Env) ->
  {G.prepare(C.tree(),env) == prefix(body(env)) : G.Expr}:
  {==}

def rest(after: G.Expr, inputs: G.Env, +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat, +m: Nat) -> S.Value:
  local : S.Value = S.Good{A.added(locals,ty,slot)}
  G.execute(after,G.Bind{5n,S.word(slot),G.Bind{26n,local,inputs}},S.Modulo{m})

def allocated(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>,
              +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat, +m: Nat, +after: G.Expr) ->
  {G.execute(prefix(after),C.inputs(events,enabled,code,locals,params,ty),S.Modulo{m}) ==
   rest(after,C.inputs(events,enabled,code,locals,params,ty),locals,ty,A.slot(params,locals),m) : S.Value}:
  {==}

def emitted(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>,
            +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat, +slot: Nat, +m: Nat) ->
  {rest(body(C.inputs(events,enabled,code,locals,params,ty)),C.inputs(events,enabled,code,locals,params,ty),locals,ty,slot,m) ==
   D.source(events,enabled,code,locals,ty,slot,L.opcode()) : S.Value}:
  {==}

def run(+tree: G.Expr, +env: G.Env, +m: Nat, +after: G.Expr, +mid: S.Value, +out: S.Value,
        eq: {G.prepare(tree,env) == prefix(after) : G.Expr},
        first: {G.execute(prefix(after),env,S.Modulo{m}) == mid : S.Value},
        last: {mid == out : S.Value}) ->
  {G.eval(tree,env,S.Modulo{m}) == out : S.Value}:
  %Equal.sym(G.Expr,G.prepare(tree,env),prefix(after),eq) : {G.execute(_,env,S.Modulo{m}) == out : S.Value}
  Equal.trans(S.Value,G.execute(prefix(after),env,S.Modulo{m}),mid,out,first,last)

def captured(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>,
             +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(events,enabled,code,locals,params,ty),S.Modulo{m}) ==
   D.source(events,enabled,code,locals,ty,A.slot(params,locals),L.opcode()) : S.Value}:
  +env = C.inputs(events,enabled,code,locals,params,ty)
  run(C.tree(),env,m,body(env),rest(body(env),env,locals,ty,A.slot(params,locals),m),
    D.source(events,enabled,code,locals,ty,A.slot(params,locals),L.opcode()),split(env),
    allocated(events,enabled,code,locals,params,ty,m,body(env)),
    emitted(events,enabled,code,locals,params,ty,A.slot(params,locals),m))

def Target.execution(events,enabled,code,locals,params,ty,r,d,h,b,k,p,q,m):
  +events = events
  +enabled = enabled
  +code = code
  +locals = locals
  +params = params
  +ty = ty
  +r = r
  +d = d
  +h = h
  +b = b
  +k = k
  +p = p
  +q = q
  +m = m
  E.link(Target.code(),Target.inputs(events,enabled,code,locals,params,ty,r,d,h,b,k,p,q),m,
    D.machine(events,enabled,code,locals,ty,A.slot(params,locals),L.opcode(),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},10n,k,m),
    G.eval(C.tree(),C.inputs(events,enabled,code,locals,params,ty),S.Modulo{m}),
    D.source(events,enabled,code,locals,ty,A.slot(params,locals),L.opcode()),
    program(10n,events,enabled,code,locals,params,ty,r,d,h,b,k,p,q,m),
    D.completed(events,enabled,code,locals,ty,A.slot(params,locals),L.opcode(),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},k,m,
      F.all(E.fields(L.opcode(),A.slot(params,locals)),k,m)),
    captured(events,enabled,code,locals,params,ty,m))
