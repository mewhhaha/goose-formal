import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Emission.bend as N
import ./EmissionRoom.bend as Room
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./Goose.bend as G
import ./Immediate.bend as U
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Parts.bend as P
import ./CallSteps.bend as Steps
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# Each callee is a variable of this tree, so no step of the caller runs one.
def shape(+b: G.Expr, +c: G.Expr) -> G.Expr:
  G.Block{G.Let{26n, G.Share{G.Call{1n, G.Let{4n, G.Name{1n}, G.Let{5n, G.Integer{0n}, b}}}}, G.Let{1n, G.Update{1n, 0n, G.First{G.Name{26n}}}, G.Let{1n, G.Update{1n, 2n, G.Settle{G.Second{G.Name{26n}}}}, G.If{G.Name{2n}, G.Block{G.Let{27n, G.Share{G.Call{1n, G.Let{4n, G.Name{1n}, G.Let{5n, G.Integer{1n}, b}}}}, G.Let{1n, G.Update{1n, 0n, G.First{G.Name{27n}}}, G.Let{1n, G.Update{1n, 2n, G.Settle{G.Second{G.Name{27n}}}}, G.Let{28n, G.Share{G.Call{1n, G.Let{4n, G.Name{1n}, G.Let{5n, G.Name{3n}, b}}}}, G.Let{1n, G.Update{1n, 0n, G.First{G.Name{28n}}}, G.Let{1n, G.Update{1n, 2n, G.Settle{G.Second{G.Name{28n}}}}, G.Let{1n, G.Update{1n, 2n, G.Settle{G.Call{3n, G.Let{9n, G.Member{1n, 2n}, G.Let{10n, G.Integer{16n}, G.Let{11n, G.Member{0n, 76n}, c}}}}}}, G.Name{1n}}}}}}}}}, G.Block{G.Let{1n, G.Update{1n, 2n, G.Settle{G.Call{3n, G.Let{9n, G.Member{1n, 2n}, G.Let{10n, G.Integer{16n}, G.Let{11n, G.Member{0n, 65n}, c}}}}}}, G.Name{1n}}}}}}}}

# The body of cg_get, with or without the test of its conditions.
def access(checked: Bool) -> G.Expr:
  match checked:
    case False{}: G.expand(C.body1(),G.EmptyEnv{})
    case True{}: G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Widen32{G.Narrow{32n, G.Length{G.Member{4n, 2n}}}}, G.Length{G.Member{4n, 2n}}}, G.Binary{S.Eq{}, G.Widen32{G.Narrow{32n, G.Name{5n}}}, G.Name{5n}}},G.expand(K.enforce(C.body1(),Requires.rules()),G.EmptyEnv{}),G.Abort{}}

# The body of wb_op. It has no condition.
def operation() -> G.Expr:
  G.expand(C.body3(),G.EmptyEnv{})

def tree(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,K.enforce(C.tree(),Requires.rules()),C.tree())

def ready(checked: Bool, +env: G.Env) -> {G.prepare(tree(checked),env) == shape(access(checked),operation()) : G.Expr}:
  match checked:
    case True{}: {==}
    case False{}: {==}

# The rows and bytes after one more access.
def rows(+events: List<&2,List<&2,Nat>>, +on: Bool, +params: Nat, +code: List<&2,Nat>, +slot: Nat) -> List<&2,List<&2,Nat>>:
  N.logged(events,on,params,code,32n,slot)

def more(+code: List<&2,Nat>, +slot: Nat) -> List<&2,Nat>:
  S.concat(code,B.low(8n,32n) <> P.unsigned(slot))

# What cg_get does with any environment around its arguments.
def got_in(checked: Bool, +p: S.Policy, +env: G.Env, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat) -> S.Value:
  G.execute(access(checked),G.Bind{5n,S.word(slot),G.Bind{4n,N.state(events,on,code,params),env}},p)

def wrapped(+m: Nat, +env: G.Env, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat) ->
  {got_in(False{},S.Modulo{m},env,events,on,code,params,slot) == N.accessed(events,on,params,code,32n,slot) : S.Value}:
  N.registered(events,on,code,params,slot,32n)

def guarded(+env: G.Env, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat,
            +ok: {E.both(E.fits(S.count(code)),E.fits(slot)) == S.bit(True{}) : S.Value}) ->
  {got_in(True{},S.Exact{},env,events,on,code,params,slot) == N.accessed(events,on,params,code,32n,slot) : S.Value}:
  +a = E.fits(S.count(code))
  +c = E.fits(slot)
  Equal.trans(S.Value,got_in(True{},S.Exact{},env,events,on,code,params,slot),I.source(events,I.access(params,slot),on,code,32n,slot),N.accessed(events,on,params,code,32n,slot),
    N.guarded(a,c,I.access(params,slot),on,events,I.row(events,code,32n,slot),S.bind(P.cast(32n),+v => U.op(code,v,slot)),T.yes(E.both(a,c),ok)),
    I.read(events,on,code,params,slot,32n,ok,{==}))

def fitting(+n: Nat, +slot: Nat, small: {E.fits(n) == True{} : Bool}, fits: {E.fits(slot) == True{} : Bool}) ->
  {E.both(E.fits(n),E.fits(slot)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,E.fits(slot),True{},fits) : {E.both(E.fits(n),_) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,E.fits(n),True{},small) : {E.both(_,True{}) == S.bit(True{}) : S.Value}
  {==}

# What one access needs. Wrapping numbers need nothing.
def Allowed(checked: Bool, p: S.Policy, +n: Nat, +slot: Nat) -> Type:
  match checked p:
    case _ S.Exact{}: {E.fits(n) == True{} : Bool} & {E.fits(slot) == True{} : Bool}
    case True{} S.Modulo{_}: Empty
    case False{} S.Modulo{_}: Unit

def granted(checked: Bool, +n: Nat, +slot: Nat, small: {E.fits(n) == True{} : Bool}, fits: {E.fits(slot) == True{} : Bool}) -> Allowed(checked,S.Exact{},n,slot):
  match checked:
    case True{}: (small,fits)
    case False{}: (small,fits)

def both_of(checked: Bool, +p: S.Policy, +env: G.Env, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat,
            exact: Allowed(checked,p,S.count(code),slot)) ->
  {got_in(checked,p,env,events,on,code,params,slot) == N.accessed(events,on,params,code,32n,slot) : S.Value}:
  match checked p:
    case False{} S.Exact{}:
      (small,fits) = exact
      I.read(events,on,code,params,slot,32n,fitting(S.count(code),slot,small,fits),{==})
    case True{} S.Exact{}:
      (small,fits) = exact
      guarded(env,events,on,code,params,slot,fitting(S.count(code),slot,small,fits))
    case False{} S.Modulo{m}: wrapped(m,env,events,on,code,params,slot)
    case True{} S.Modulo{_}: match exact:

def operated(p: S.Policy, +env: G.Env, +code: List<&2,Nat>, +tag: Nat, +x: Nat) -> S.Value:
  G.execute(operation(),G.Bind{11n,S.word(x),G.Bind{10n,S.word(tag),G.Bind{9n,S.buffer(code),env}}},p)

def called(p: S.Policy, +env: G.Env, +code: List<&2,Nat>, +x: Nat) ->
  {operated(p,env,code,16n,x) == S.Good{S.Buffer{code,B.low(8n,16n) <> P.unsigned(x)}} : S.Value}:
  match p:
    case S.Exact{}: U.instruction(code,16n,x)
    case S.Modulo{m}: U.instruction(code,16n,x)

# The path "safe": accesses to 0n, 1n, at, then a call of spc.
def safe_code1(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> List<&2,Nat>:
  more(code,0n)

def safe_rows1(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> List<&2,List<&2,Nat>>:
  rows(events,on,params,code,0n)

def safe_code2(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> List<&2,Nat>:
  more(safe_code1(spans,spc,events,on,code,params,at),1n)

def safe_rows2(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> List<&2,List<&2,Nat>>:
  rows(safe_rows1(spans,spc,events,on,code,params,at),on,params,safe_code1(spans,spc,events,on,code,params,at),1n)

def safe_code3(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> List<&2,Nat>:
  more(safe_code2(spans,spc,events,on,code,params,at),at)

def safe_rows3(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> List<&2,List<&2,Nat>>:
  rows(safe_rows2(spans,spc,events,on,code,params,at),on,params,safe_code2(spans,spc,events,on,code,params,at),at)

def safe_end(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> S.Atom:
  N.record(safe_rows3(spans,spc,events,on,code,params,at),on,S.concat(safe_code3(spans,spc,events,on,code,params,at),B.low(8n,16n) <> P.unsigned(spc)),params)

# The rest of the run before each call, for any callee.
def safe_at3(+b: G.Expr, +c: G.Expr, +p: S.Policy, +e: G.Env, +r: S.Value, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> S.Value:
  Steps.bytes(S.seq(S.member(r,2n),G.execute(c,G.Bind{11n,S.word(spc),G.Bind{10n,S.word(16n),G.Bind{9n,S.member(r,2n),e}}},p)),r)

def safe_at2(+b: G.Expr, +c: G.Expr, +p: S.Policy, +e: G.Env, +r: S.Value, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> S.Value:
  Steps.both(S.seq(r,G.execute(b,G.Bind{5n,S.word(at),G.Bind{4n,r,e}},p)),r,+s => +q => +v => safe_at3(b,c,p,G.Bind{1n,s,G.Bind{1n,q,G.Bind{28n,v,e}}},s,spans,spc,events,on,code,params,at))

def safe_at1(+b: G.Expr, +c: G.Expr, +p: S.Policy, +e: G.Env, +r: S.Value, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> S.Value:
  Steps.both(S.seq(r,G.execute(b,G.Bind{5n,S.word(1n),G.Bind{4n,r,e}},p)),r,+s => +q => +v => safe_at2(b,c,p,G.Bind{1n,s,G.Bind{1n,q,G.Bind{27n,v,e}}},s,spans,spc,events,on,code,params,at))

def safe_at0(+b: G.Expr, +c: G.Expr, +p: S.Policy, +e: G.Env, +r: S.Value, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> S.Value:
  Steps.both(S.seq(r,G.execute(b,G.Bind{5n,S.word(0n),G.Bind{4n,r,e}},p)),r,+s => +q => +v => safe_at1(b,c,p,G.Bind{1n,s,G.Bind{1n,q,G.Bind{26n,v,e}}},s,spans,spc,events,on,code,params,at))

def safe_env1(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> G.Env:
  G.Bind{1n,N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),G.Bind{1n,N.state(safe_rows1(spans,spc,events,on,code,params,at),on,code,params),G.Bind{26n,N.appended(safe_rows1(spans,spc,events,on,code,params,at),code,B.low(8n,32n) <> P.unsigned(0n)),C.inputs(spans,spc,events,on,code,params,True{},at)}}}

def safe_env2(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> G.Env:
  G.Bind{1n,N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),G.Bind{1n,N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),G.Bind{27n,N.appended(safe_rows2(spans,spc,events,on,code,params,at),safe_code1(spans,spc,events,on,code,params,at),B.low(8n,32n) <> P.unsigned(1n)),safe_env1(spans,spc,events,on,code,params,at)}}}

def safe_env3(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> G.Env:
  G.Bind{1n,N.state(safe_rows3(spans,spc,events,on,code,params,at),on,safe_code3(spans,spc,events,on,code,params,at),params),G.Bind{1n,N.state(safe_rows3(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),G.Bind{28n,N.appended(safe_rows3(spans,spc,events,on,code,params,at),safe_code2(spans,spc,events,on,code,params,at),B.low(8n,32n) <> P.unsigned(at)),safe_env2(spans,spc,events,on,code,params,at)}}}

def safe_opened(+b: G.Expr, +c: G.Expr, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) ->
  {G.execute(shape(b,c),C.inputs(spans,spc,events,on,code,params,True{},at),p) == safe_at0(b,c,p,C.inputs(spans,spc,events,on,code,params,True{},at),N.state(events,on,code,params),spans,spc,events,on,code,params,at) : S.Value}:
  {==}

def safe_step0(+b: G.Expr, +c: G.Expr, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat,
    done: {G.execute(b,G.Bind{5n,S.word(0n),G.Bind{4n,N.state(events,on,code,params),C.inputs(spans,spc,events,on,code,params,True{},at)}},p) == N.accessed(events,on,params,code,32n,0n) : S.Value}) ->
  {safe_at0(b,c,p,C.inputs(spans,spc,events,on,code,params,True{},at),N.state(events,on,code,params),spans,spc,events,on,code,params,at) == safe_at1(b,c,p,safe_env1(spans,spc,events,on,code,params,at),N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at) : S.Value}:
  Steps.event(S.seq(N.state(events,on,code,params),G.execute(b,G.Bind{5n,S.word(0n),G.Bind{4n,N.state(events,on,code,params),C.inputs(spans,spc,events,on,code,params,True{},at)}},p)),+s => +q => +v => safe_at1(b,c,p,G.Bind{1n,s,G.Bind{1n,q,G.Bind{26n,v,C.inputs(spans,spc,events,on,code,params,True{},at)}}},s,spans,spc,events,on,code,params,at),
    events,on,code,params,safe_rows1(spans,spc,events,on,code,params,at),B.low(8n,32n),P.unsigned(0n),done)

def safe_step1(+b: G.Expr, +c: G.Expr, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat,
    done: {G.execute(b,G.Bind{5n,S.word(1n),G.Bind{4n,N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),safe_env1(spans,spc,events,on,code,params,at)}},p) == N.accessed(safe_rows1(spans,spc,events,on,code,params,at),on,params,safe_code1(spans,spc,events,on,code,params,at),32n,1n) : S.Value}) ->
  {safe_at1(b,c,p,safe_env1(spans,spc,events,on,code,params,at),N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at) == safe_at2(b,c,p,safe_env2(spans,spc,events,on,code,params,at),N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at) : S.Value}:
  Steps.event(S.seq(N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),G.execute(b,G.Bind{5n,S.word(1n),G.Bind{4n,N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),safe_env1(spans,spc,events,on,code,params,at)}},p)),+s => +q => +v => safe_at2(b,c,p,G.Bind{1n,s,G.Bind{1n,q,G.Bind{27n,v,safe_env1(spans,spc,events,on,code,params,at)}}},s,spans,spc,events,on,code,params,at),
    safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params,safe_rows2(spans,spc,events,on,code,params,at),B.low(8n,32n),P.unsigned(1n),done)

def safe_step2(+b: G.Expr, +c: G.Expr, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat,
    done: {G.execute(b,G.Bind{5n,S.word(at),G.Bind{4n,N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),safe_env2(spans,spc,events,on,code,params,at)}},p) == N.accessed(safe_rows2(spans,spc,events,on,code,params,at),on,params,safe_code2(spans,spc,events,on,code,params,at),32n,at) : S.Value}) ->
  {safe_at2(b,c,p,safe_env2(spans,spc,events,on,code,params,at),N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at) == safe_at3(b,c,p,safe_env3(spans,spc,events,on,code,params,at),N.state(safe_rows3(spans,spc,events,on,code,params,at),on,safe_code3(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at) : S.Value}:
  Steps.event(S.seq(N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),G.execute(b,G.Bind{5n,S.word(at),G.Bind{4n,N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),safe_env2(spans,spc,events,on,code,params,at)}},p)),+s => +q => +v => safe_at3(b,c,p,G.Bind{1n,s,G.Bind{1n,q,G.Bind{28n,v,safe_env2(spans,spc,events,on,code,params,at)}}},s,spans,spc,events,on,code,params,at),
    safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params,safe_rows3(spans,spc,events,on,code,params,at),B.low(8n,32n),P.unsigned(at),done)

def safe_run(+b: G.Expr, +c: G.Expr, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat,
    done0: {G.execute(b,G.Bind{5n,S.word(0n),G.Bind{4n,N.state(events,on,code,params),C.inputs(spans,spc,events,on,code,params,True{},at)}},p) == N.accessed(events,on,params,code,32n,0n) : S.Value},
    done1: {G.execute(b,G.Bind{5n,S.word(1n),G.Bind{4n,N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),safe_env1(spans,spc,events,on,code,params,at)}},p) == N.accessed(safe_rows1(spans,spc,events,on,code,params,at),on,params,safe_code1(spans,spc,events,on,code,params,at),32n,1n) : S.Value},
    done2: {G.execute(b,G.Bind{5n,S.word(at),G.Bind{4n,N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),safe_env2(spans,spc,events,on,code,params,at)}},p) == N.accessed(safe_rows2(spans,spc,events,on,code,params,at),on,params,safe_code2(spans,spc,events,on,code,params,at),32n,at) : S.Value},
    last: {G.execute(c,G.Bind{11n,S.word(spc),G.Bind{10n,S.word(16n),G.Bind{9n,S.buffer(safe_code3(spans,spc,events,on,code,params,at)),safe_env3(spans,spc,events,on,code,params,at)}}},p) == S.Good{S.Buffer{safe_code3(spans,spc,events,on,code,params,at),B.low(8n,16n) <> P.unsigned(spc)}} : S.Value}) ->
  {G.execute(shape(b,c),C.inputs(spans,spc,events,on,code,params,True{},at),p) == S.Good{safe_end(spans,spc,events,on,code,params,at)} : S.Value}:
  %Equal.sym(S.Value,G.execute(shape(b,c),C.inputs(spans,spc,events,on,code,params,True{},at),p),safe_at0(b,c,p,C.inputs(spans,spc,events,on,code,params,True{},at),N.state(events,on,code,params),spans,spc,events,on,code,params,at),safe_opened(b,c,p,spans,spc,events,on,code,params,at)) : {_ == S.Good{safe_end(spans,spc,events,on,code,params,at)} : S.Value}
  %Equal.sym(S.Value,safe_at0(b,c,p,C.inputs(spans,spc,events,on,code,params,True{},at),N.state(events,on,code,params),spans,spc,events,on,code,params,at),safe_at1(b,c,p,safe_env1(spans,spc,events,on,code,params,at),N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at),safe_step0(b,c,p,spans,spc,events,on,code,params,at,done0)) : {_ == S.Good{safe_end(spans,spc,events,on,code,params,at)} : S.Value}
  %Equal.sym(S.Value,safe_at1(b,c,p,safe_env1(spans,spc,events,on,code,params,at),N.state(safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at),safe_at2(b,c,p,safe_env2(spans,spc,events,on,code,params,at),N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at),safe_step1(b,c,p,spans,spc,events,on,code,params,at,done1)) : {_ == S.Good{safe_end(spans,spc,events,on,code,params,at)} : S.Value}
  %Equal.sym(S.Value,safe_at2(b,c,p,safe_env2(spans,spc,events,on,code,params,at),N.state(safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at),safe_at3(b,c,p,safe_env3(spans,spc,events,on,code,params,at),N.state(safe_rows3(spans,spc,events,on,code,params,at),on,safe_code3(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at),safe_step2(b,c,p,spans,spc,events,on,code,params,at,done2)) : {_ == S.Good{safe_end(spans,spc,events,on,code,params,at)} : S.Value}
  Steps.byte(S.seq(S.member(N.state(safe_rows3(spans,spc,events,on,code,params,at),on,safe_code3(spans,spc,events,on,code,params,at),params),2n),G.execute(c,G.Bind{11n,S.word(spc),G.Bind{10n,S.word(16n),G.Bind{9n,S.member(N.state(safe_rows3(spans,spc,events,on,code,params,at),on,safe_code3(spans,spc,events,on,code,params,at),params),2n),safe_env3(spans,spc,events,on,code,params,at)}}},p)),safe_rows3(spans,spc,events,on,code,params,at),on,safe_code3(spans,spc,events,on,code,params,at),params,B.low(8n,16n),P.unsigned(spc),last)

def safe_meant(+checked: Bool, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat,
    need0: Allowed(checked,p,S.count(code),0n), need1: Allowed(checked,p,S.count(safe_code1(spans,spc,events,on,code,params,at)),1n), need2: Allowed(checked,p,S.count(safe_code2(spans,spc,events,on,code,params,at)),at)) ->
  {G.eval(tree(checked),C.inputs(spans,spc,events,on,code,params,True{},at),p) == S.Good{safe_end(spans,spc,events,on,code,params,at)} : S.Value}:
  %Equal.sym(G.Expr,G.prepare(tree(checked),C.inputs(spans,spc,events,on,code,params,True{},at)),shape(access(checked),operation()),ready(checked,C.inputs(spans,spc,events,on,code,params,True{},at))) : {G.execute(_,C.inputs(spans,spc,events,on,code,params,True{},at),p) == S.Good{safe_end(spans,spc,events,on,code,params,at)} : S.Value}
  safe_run(access(checked),operation(),p,spans,spc,events,on,code,params,at,
    both_of(checked,p,C.inputs(spans,spc,events,on,code,params,True{},at),events,on,code,params,0n,need0),
    both_of(checked,p,safe_env1(spans,spc,events,on,code,params,at),safe_rows1(spans,spc,events,on,code,params,at),on,safe_code1(spans,spc,events,on,code,params,at),params,1n,need1),
    both_of(checked,p,safe_env2(spans,spc,events,on,code,params,at),safe_rows2(spans,spc,events,on,code,params,at),on,safe_code2(spans,spc,events,on,code,params,at),params,at,need2),
    called(p,safe_env3(spans,spc,events,on,code,params,at),safe_code3(spans,spc,events,on,code,params,at),spc))

# The path "bare": accesses to 0n, then a call of spans.
def bare_code1(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> List<&2,Nat>:
  more(code,0n)

def bare_rows1(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> List<&2,List<&2,Nat>>:
  rows(events,on,params,code,0n)

def bare_end(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> S.Atom:
  N.record(bare_rows1(spans,spc,events,on,code,params,at),on,S.concat(bare_code1(spans,spc,events,on,code,params,at),B.low(8n,16n) <> P.unsigned(spans)),params)

# The rest of the run before each call, for any callee.
def bare_at1(+b: G.Expr, +c: G.Expr, +p: S.Policy, +e: G.Env, +r: S.Value, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> S.Value:
  Steps.bytes(S.seq(S.member(r,2n),G.execute(c,G.Bind{11n,S.word(spans),G.Bind{10n,S.word(16n),G.Bind{9n,S.member(r,2n),e}}},p)),r)

def bare_at0(+b: G.Expr, +c: G.Expr, +p: S.Policy, +e: G.Env, +r: S.Value, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> S.Value:
  Steps.both(S.seq(r,G.execute(b,G.Bind{5n,S.word(0n),G.Bind{4n,r,e}},p)),r,+s => +q => +v => bare_at1(b,c,p,G.Bind{1n,s,G.Bind{1n,q,G.Bind{26n,v,e}}},s,spans,spc,events,on,code,params,at))

def bare_env1(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) -> G.Env:
  G.Bind{1n,N.state(bare_rows1(spans,spc,events,on,code,params,at),on,bare_code1(spans,spc,events,on,code,params,at),params),G.Bind{1n,N.state(bare_rows1(spans,spc,events,on,code,params,at),on,code,params),G.Bind{26n,N.appended(bare_rows1(spans,spc,events,on,code,params,at),code,B.low(8n,32n) <> P.unsigned(0n)),C.inputs(spans,spc,events,on,code,params,False{},at)}}}

def bare_opened(+b: G.Expr, +c: G.Expr, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat) ->
  {G.execute(shape(b,c),C.inputs(spans,spc,events,on,code,params,False{},at),p) == bare_at0(b,c,p,C.inputs(spans,spc,events,on,code,params,False{},at),N.state(events,on,code,params),spans,spc,events,on,code,params,at) : S.Value}:
  {==}

def bare_step0(+b: G.Expr, +c: G.Expr, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat,
    done: {G.execute(b,G.Bind{5n,S.word(0n),G.Bind{4n,N.state(events,on,code,params),C.inputs(spans,spc,events,on,code,params,False{},at)}},p) == N.accessed(events,on,params,code,32n,0n) : S.Value}) ->
  {bare_at0(b,c,p,C.inputs(spans,spc,events,on,code,params,False{},at),N.state(events,on,code,params),spans,spc,events,on,code,params,at) == bare_at1(b,c,p,bare_env1(spans,spc,events,on,code,params,at),N.state(bare_rows1(spans,spc,events,on,code,params,at),on,bare_code1(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at) : S.Value}:
  Steps.event(S.seq(N.state(events,on,code,params),G.execute(b,G.Bind{5n,S.word(0n),G.Bind{4n,N.state(events,on,code,params),C.inputs(spans,spc,events,on,code,params,False{},at)}},p)),+s => +q => +v => bare_at1(b,c,p,G.Bind{1n,s,G.Bind{1n,q,G.Bind{26n,v,C.inputs(spans,spc,events,on,code,params,False{},at)}}},s,spans,spc,events,on,code,params,at),
    events,on,code,params,bare_rows1(spans,spc,events,on,code,params,at),B.low(8n,32n),P.unsigned(0n),done)

def bare_run(+b: G.Expr, +c: G.Expr, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat,
    done0: {G.execute(b,G.Bind{5n,S.word(0n),G.Bind{4n,N.state(events,on,code,params),C.inputs(spans,spc,events,on,code,params,False{},at)}},p) == N.accessed(events,on,params,code,32n,0n) : S.Value},
    last: {G.execute(c,G.Bind{11n,S.word(spans),G.Bind{10n,S.word(16n),G.Bind{9n,S.buffer(bare_code1(spans,spc,events,on,code,params,at)),bare_env1(spans,spc,events,on,code,params,at)}}},p) == S.Good{S.Buffer{bare_code1(spans,spc,events,on,code,params,at),B.low(8n,16n) <> P.unsigned(spans)}} : S.Value}) ->
  {G.execute(shape(b,c),C.inputs(spans,spc,events,on,code,params,False{},at),p) == S.Good{bare_end(spans,spc,events,on,code,params,at)} : S.Value}:
  %Equal.sym(S.Value,G.execute(shape(b,c),C.inputs(spans,spc,events,on,code,params,False{},at),p),bare_at0(b,c,p,C.inputs(spans,spc,events,on,code,params,False{},at),N.state(events,on,code,params),spans,spc,events,on,code,params,at),bare_opened(b,c,p,spans,spc,events,on,code,params,at)) : {_ == S.Good{bare_end(spans,spc,events,on,code,params,at)} : S.Value}
  %Equal.sym(S.Value,bare_at0(b,c,p,C.inputs(spans,spc,events,on,code,params,False{},at),N.state(events,on,code,params),spans,spc,events,on,code,params,at),bare_at1(b,c,p,bare_env1(spans,spc,events,on,code,params,at),N.state(bare_rows1(spans,spc,events,on,code,params,at),on,bare_code1(spans,spc,events,on,code,params,at),params),spans,spc,events,on,code,params,at),bare_step0(b,c,p,spans,spc,events,on,code,params,at,done0)) : {_ == S.Good{bare_end(spans,spc,events,on,code,params,at)} : S.Value}
  Steps.byte(S.seq(S.member(N.state(bare_rows1(spans,spc,events,on,code,params,at),on,bare_code1(spans,spc,events,on,code,params,at),params),2n),G.execute(c,G.Bind{11n,S.word(spans),G.Bind{10n,S.word(16n),G.Bind{9n,S.member(N.state(bare_rows1(spans,spc,events,on,code,params,at),on,bare_code1(spans,spc,events,on,code,params,at),params),2n),bare_env1(spans,spc,events,on,code,params,at)}}},p)),bare_rows1(spans,spc,events,on,code,params,at),on,bare_code1(spans,spc,events,on,code,params,at),params,B.low(8n,16n),P.unsigned(spans),last)

def bare_meant(+checked: Bool, +p: S.Policy, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat,
    need0: Allowed(checked,p,S.count(code),0n)) ->
  {G.eval(tree(checked),C.inputs(spans,spc,events,on,code,params,False{},at),p) == S.Good{bare_end(spans,spc,events,on,code,params,at)} : S.Value}:
  %Equal.sym(G.Expr,G.prepare(tree(checked),C.inputs(spans,spc,events,on,code,params,False{},at)),shape(access(checked),operation()),ready(checked,C.inputs(spans,spc,events,on,code,params,False{},at))) : {G.execute(_,C.inputs(spans,spc,events,on,code,params,False{},at),p) == S.Good{bare_end(spans,spc,events,on,code,params,at)} : S.Value}
  bare_run(access(checked),operation(),p,spans,spc,events,on,code,params,at,
    both_of(checked,p,C.inputs(spans,spc,events,on,code,params,False{},at),events,on,code,params,0n,need0),
    called(p,bare_env1(spans,spc,events,on,code,params,at),bare_code1(spans,spc,events,on,code,params,at),spans))

# Each access adds at most eleven bytes.
def safe_room0(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +cap: Nat, +small: {Nat.is_lt(Nat.add(22n,S.count(code)),cap) == True{} : Bool}) -> Z.Below(Nat.add(22n,S.count(code)),cap):
  Room.inside(Nat.add(22n,S.count(code)),cap,small)

def safe_room1(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +cap: Nat, +small: {Nat.is_lt(Nat.add(22n,S.count(code)),cap) == True{} : Bool}) -> Z.Below(Nat.add(11n,S.count(safe_code1(spans,spc,events,on,code,params,at))),cap):
  Room.grown(code,B.low(8n,32n) <> P.unsigned(0n),11n,11n,cap,Room.access_size(32n,0n),safe_room0(spans,spc,events,on,code,params,at,cap,small))

def safe_room2(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +cap: Nat, +small: {Nat.is_lt(Nat.add(22n,S.count(code)),cap) == True{} : Bool}) -> Z.Below(Nat.add(0n,S.count(safe_code2(spans,spc,events,on,code,params,at))),cap):
  Room.grown(safe_code1(spans,spc,events,on,code,params,at),B.low(8n,32n) <> P.unsigned(1n),11n,0n,cap,Room.access_size(32n,1n),safe_room1(spans,spc,events,on,code,params,at,cap,small))

def safe_exact(+checked: Bool, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +small: {Nat.is_lt(Nat.add(22n,S.count(code)),Z.weight(31n)) == True{} : Bool}, +fit_at: {E.fits(at) == True{} : Bool}) ->
  {G.eval(tree(checked),C.inputs(spans,spc,events,on,code,params,True{},at),S.Exact{}) == S.Good{safe_end(spans,spc,events,on,code,params,at)} : S.Value}:
  safe_meant(checked,S.Exact{},spans,spc,events,on,code,params,at,
    granted(checked,S.count(code),0n,Room.fits(S.count(code),Room.start(22n,S.count(code),Z.weight(31n),safe_room0(spans,spc,events,on,code,params,at,Z.weight(31n),small))),{==}),
    granted(checked,S.count(safe_code1(spans,spc,events,on,code,params,at)),1n,Room.fits(S.count(safe_code1(spans,spc,events,on,code,params,at)),Room.start(11n,S.count(safe_code1(spans,spc,events,on,code,params,at)),Z.weight(31n),safe_room1(spans,spc,events,on,code,params,at,Z.weight(31n),small))),{==}),
    granted(checked,S.count(safe_code2(spans,spc,events,on,code,params,at)),at,Room.fits(S.count(safe_code2(spans,spc,events,on,code,params,at)),Room.start(0n,S.count(safe_code2(spans,spc,events,on,code,params,at)),Z.weight(31n),safe_room2(spans,spc,events,on,code,params,at,Z.weight(31n),small))),fit_at))

# Each access adds at most eleven bytes.
def bare_room0(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +cap: Nat, +small: {Nat.is_lt(Nat.add(22n,S.count(code)),cap) == True{} : Bool}) -> Z.Below(Nat.add(22n,S.count(code)),cap):
  Room.inside(Nat.add(22n,S.count(code)),cap,small)

def bare_exact(+checked: Bool, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +at: Nat, +small: {Nat.is_lt(Nat.add(22n,S.count(code)),Z.weight(31n)) == True{} : Bool}, +fit_at: {E.fits(at) == True{} : Bool}) ->
  {G.eval(tree(checked),C.inputs(spans,spc,events,on,code,params,False{},at),S.Exact{}) == S.Good{bare_end(spans,spc,events,on,code,params,at)} : S.Value}:
  bare_meant(checked,S.Exact{},spans,spc,events,on,code,params,at,
    granted(checked,S.count(code),0n,Room.fits(S.count(code),Room.start(22n,S.count(code),Z.weight(31n),bare_room0(spans,spc,events,on,code,params,at,Z.weight(31n),small))),{==}))

def answer(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +checked: Bool, +at: Nat) -> S.Atom:
  L.after(Bool.pick(List<&2,Nat>,checked,[0n,1n,at],[0n]),Bool.pick(Nat,checked,spc,spans),events,on,code,params)

def exact(+t: Bool, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +checked: Bool, +at: Nat, +small: {Nat.is_lt(Nat.add(22n,S.count(code)),Z.weight(31n)) == True{} : Bool}, +fit_at: {E.fits(at) == True{} : Bool}) ->
  {G.eval(tree(t),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}) == S.Good{answer(spans,spc,events,on,code,params,checked,at)} : S.Value}:
  match checked:
    case True{}: safe_exact(t,spans,spc,events,on,code,params,at,small,fit_at)
    case False{}: bare_exact(t,spans,spc,events,on,code,params,at,small,fit_at)

def modelled(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +checked: Bool, +at: Nat) -> {Model.run(spans,spc,events,on,code,params,checked,at) == G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}) : S.Value}:
  match checked:
    case True{}: {==}
    case False{}: {==}

def wrapping(+spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +checked: Bool, +at: Nat, +m: Nat) -> {G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,checked,at),S.Modulo{m}) == S.Good{answer(spans,spc,events,on,code,params,checked,at)} : S.Value}:
  match checked:
    case True{}: safe_meant(False{},S.Modulo{m},spans,spc,events,on,code,params,at,Unit{},Unit{},Unit{})
    case False{}: bare_meant(False{},S.Modulo{m},spans,spc,events,on,code,params,at,Unit{})

def conditions(+t: Bool, +spans: Nat, +spc: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +checked: Bool, +at: Nat, +allowed: {G.eval(Requires.entry(),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(t),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}) == S.Good{answer(spans,spc,events,on,code,params,checked,at)} : S.Value}:
  +more0 = Steps.others(Bool.not(Z.high(31n,Nat.add(22n,S.count(code)))),S.bit(E.fits(at)),allowed)
  exact(t,spans,spc,events,on,code,params,checked,at,Steps.short(Nat.add(22n,S.count(code)),Steps.first(Bool.not(Z.high(31n,Nat.add(22n,S.count(code)))),S.bit(E.fits(at)),allowed)),Room.holds(E.fits(at),more0))

def L.written(spans,spc,events,on,code,params,checked,at,allowed):
  +spans = spans
  +spc = spc
  +events = events
  +on = on
  +code = code
  +params = params
  +checked = checked
  +at = at
  Equal.trans(S.Value,Model.run(spans,spc,events,on,code,params,checked,at),G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}),S.Good{answer(spans,spc,events,on,code,params,checked,at)},modelled(spans,spc,events,on,code,params,checked,at),conditions(False{},spans,spc,events,on,code,params,checked,at,allowed))

def Safety.total(spans,spc,events,on,code,params,checked,at,allowed):
  +spans = spans
  +spc = spc
  +events = events
  +on = on
  +code = code
  +params = params
  +checked = checked
  +at = at
  (answer(spans,spc,events,on,code,params,checked,at),L.written(spans,spc,events,on,code,params,checked,at,allowed))

def Safety.satisfiable():
  (1n,(1n,(Nil{},(True{},([11n],(1n,(True{},(1n,{==}))))))))

def Safety.calls(spans,spc,events,on,code,params,checked,at,allowed):
  +spans = spans
  +spc = spc
  +events = events
  +on = on
  +code = code
  +params = params
  +checked = checked
  +at = at
  +allowed = allowed
  Equal.trans(S.Value,G.eval(tree(True{}),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}),S.Good{answer(spans,spc,events,on,code,params,checked,at)},G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}),conditions(True{},spans,spc,events,on,code,params,checked,at,allowed),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}),S.Good{answer(spans,spc,events,on,code,params,checked,at)},conditions(False{},spans,spc,events,on,code,params,checked,at,allowed)))
