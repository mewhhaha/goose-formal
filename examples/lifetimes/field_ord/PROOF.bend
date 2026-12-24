import Base
import ./Bits.bend as B
import ./Bounds.bend as Bounds
import ./ByteCursor.bend as Y
import ./CacheProgram.bend as P
import ./CacheRound.bend as C
import ./CacheSource.bend as A
import ./CacheSteps.bend as U
import ./Capture.bend as Q
import ./Contracts.bend as Contracts
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LoopSize.bend as Size
import ./HashWords.bend as H
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeLoad.bend as Load
import ./SpongeModel.bend as M
import ./SpongeBlocks.bend as Blocks
import ./SpongeLaw.bend as Law
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./SpongeWindow.bend as V
import ./Token.bend as K
import ./TokenWindow.bend as KW
import ./Wasm.bend as W

# The same call in the captured source, in any environment.
def suffix() -> G.Expr:
  P.after(5n,P.body(Q.body2()))

def begun(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: S.Atom, +env: G.Env, +p: S.Policy, +rest: G.Expr) ->
  {G.execute(P.before(5n,P.body(Q.body2()),rest),G.Bind{6n,A.state(a,b,c,d,e),env},p) ==
   G.execute(rest,P.middle(6n,a,b,c,d,e,G.Bind{6n,A.state(a,b,c,d,e),env}),p) : S.Value}:
  {==}

def ended(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: S.Atom, env: G.Env, p: S.Policy) ->
  {G.execute(suffix(),P.middle(6n,a,b,c,d,e,env),p) == S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  {==}

def rounded(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: S.Atom, +env: G.Env, +p: S.Policy) ->
  {G.execute(Q.body2(),G.Bind{6n,A.state(a,b,c,d,e),env},p) == S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  +input : G.Env = G.Bind{6n,A.state(a,b,c,d,e),env}
  +split = P.before(5n,P.body(Q.body2()),suffix())
  +out : S.Value = S.Good{C.state(C.round(a,b,c,d),e)}
  P.executed(Q.body2(),input,p,split,out,{==},
    Equal.trans(S.Value,G.execute(split,input,p),G.execute(suffix(),P.middle(6n,a,b,c,d,e,input),p),out,
      begun(a,b,c,d,e,env,p,suffix()),ended(a,b,c,d,e,input,p)))

def scope(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat, env: G.Env) -> G.Env:
  G.Bind{3n,A.state(a,b,c,B.exclusive(64n,d,v),U.words(k)),G.Bind{5n,S.word(v),
    G.Bind{4n,S.word(v),G.Bind{3n,A.state(a,b,c,d,U.words(k)),env}}}}

def concluded(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat, +env: G.Env, +p: S.Policy, +code: G.Expr,
  fits: {G.execute(code,G.Bind{6n,A.state(a,b,c,B.exclusive(64n,d,v),U.words(k)),scope(a,b,c,d,k,v,env)},p) ==
    S.Good{C.state(C.round(a,b,c,B.exclusive(64n,d,v)),U.words(k))} : S.Value}) ->
  {G.execute(P.word(3n,4n,5n,6n,2n,code),G.Bind{4n,S.word(v),G.Bind{3n,A.state(a,b,c,d,U.words(k)),env}},p) ==
    S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  +z = B.exclusive(64n,d,v)
  U.post(G.execute(code,G.Bind{6n,A.state(a,b,c,z,U.words(k)),scope(a,b,c,d,k,v,env)},p),a,b,c,z,k,v,p,fits)

def hashed(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(P.word(3n,4n,5n,6n,2n,Q.body2()),G.Bind{4n,S.word(v),G.Bind{3n,A.state(a,b,c,d,U.words(k)),env}},p) ==
    S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  concluded(a,b,c,d,k,v,env,p,Q.body2(),rounded(a,b,c,B.exclusive(64n,d,v),U.words(k),scope(a,b,c,d,k,v,env),p))

def named() -> {P.word(3n,4n,5n,6n,2n,Q.body2()) == Q.body1() : G.Expr}:
  {==}

# Keep the code open, or the second checker runs it at every step.
def restated(+code: G.Expr, +target: G.Expr, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat, +env: G.Env, +p: S.Policy,
             +name: {code == target : G.Expr},
             +fits: {G.execute(code,G.Bind{4n,S.word(v),G.Bind{3n,A.state(a,b,c,d,U.words(k)),env}},p) == S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}) ->
  {G.execute(target,G.Bind{4n,S.word(v),G.Bind{3n,S.Good{T.record(T.Lanes{a,b,c,d,k})},env}},p) ==
    S.Good{T.record(T.feed(T.Lanes{a,b,c,d,k},v))} : S.Value}:
  +input : G.Env = G.Bind{4n,S.word(v),G.Bind{3n,A.state(a,b,c,d,U.words(k)),env}}
  %Equal.sym(S.Atom,T.record(T.feed(T.Lanes{a,b,c,d,k},v)),C.absorb(a,b,c,d,k,v),M.fed(a,b,c,d,k,v)) :
    {G.execute(target,input,p) == S.Good{_} : S.Value}
  %name : {G.execute(_,input,p) == S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}
  fits

def source_word(+s: T.Sponge, +v: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(Q.body1(),G.Bind{4n,S.word(v),G.Bind{3n,S.Good{T.record(s)},env}},p) ==
    S.Good{T.record(T.feed(s,v))} : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      restated(P.word(3n,4n,5n,6n,2n,Q.body2()),Q.body1(),a,b,c,d,k,v,env,p,named(),hashed(a,b,c,d,k,v,env,p))

# The captured loops, taken from the actual source tree.
def branch(e: G.Expr, yes: Bool) -> G.Expr:
  match e yes:
    case G.If{c,x,y} True{}: x
    case G.If{c,x,y} False{}: y
    case G.Across{k,x} _: x
    case _ _: G.Abort{}

def block_loop() -> G.Expr: branch(P.after(8n,P.body(Q.body4())),True{})
def tail_loop() -> G.Expr: branch(P.after(2n,branch(P.after(5n,branch(block_loop(),False{})),True{})),True{})

def settled(fits: Bool, +y: Nat) -> {S.checked(fits,y) == S.choose(S.bit(fits),S.word(y),S.Fault{}) : S.Value}:
  match fits:
    case True{}: {==}
    case False{}: {==}

def step_one(+p: S.Policy, +at: Nat) ->
  {S.calculate(S.Plus{},False{},p,S.word(at),S.word(1n)) == S.choose(S.bit(R.fits(p,at,1n)),S.word(S.sum(64n,at,1n)),S.Fault{}) : S.Value}:
  match p:
    case S.Exact{}: settled(S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n))
    case S.Modulo{m}: {==}

def step_eight(+p: S.Policy, +at: Nat) ->
  {S.calculate(S.Plus{},False{},p,S.word(at),S.word(8n)) == S.choose(S.bit(R.fits(p,at,8n)),S.word(S.sum(64n,at,8n)),S.Fault{}) : S.Value}:
  match p:
    case S.Exact{}: settled(S.safe(S.Plus{},63n,at,8n),S.sum(64n,at,8n))
    case S.Modulo{m}: {==}

def last_block(+p: S.Policy, +n: Nat) ->
  {S.calculate(S.Minus{},False{},p,S.word(n),S.word(8n)) == S.choose(S.bit(R.room(p,n)),S.word(S.difference(64n,n,8n)),S.Fault{}) : S.Value}:
  match p:
    case S.Exact{}: settled(S.safe(S.Minus{},63n,n,8n),S.difference(64n,n,8n))
    case S.Modulo{m}: {==}

def tail_env(+env: G.Env, +at: S.Value, +word: S.Value, +shift: S.Value) -> G.Env:
  G.Bind{19n,at,G.Bind{23n,shift,G.Bind{22n,word,env}}}

# One trip of the tail loop. The next trip and the last call stay open.
def tail_code(+more: G.Expr, +last: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{},G.Name{19n},G.Length{G.Name{13n}}},
    G.Let{22n,G.Binary{S.BitOr{64n},G.Name{22n},G.Binary{S.ShiftLeft{64n},G.WidenUnsigned{8n,64n,G.Index{G.Name{13n},G.Name{19n}}},
        G.Narrow{6n,G.Name{23n}}}},
      G.Let{23n,G.Binary{S.WrapAdd{64n},G.Name{23n},G.Integer{8n}},
        G.Let{19n,G.Compute{S.Plus{},False{},G.Name{19n},G.Integer{1n}},more}}},
    G.Call{1n,G.Let{3n,G.Name{12n},G.Let{4n,G.Reinterpret{64n,G.Name{22n}},last}}}}}

def tail_named(+i: Nat) ->
  {tail_code(G.descend(i,0n,tail_loop()),Q.body1()) == G.descend(1n+i,0n,tail_loop()) : G.Expr}:
  {==}

def tail_next(+more: G.Expr, +env: G.Env, +p: S.Policy, +word: S.Value, +shift: S.Value, +x: S.Value, +at: S.Value) -> S.Value:
  S.bind(Load.fold(p,word,x,S.apply(~S.narrow,S.word(6n),shift)),+word =>
    S.bind(S.binary(S.WrapAdd{64n},p,shift,S.word(8n)),+shift =>
    S.bind(at,+at => G.execute(more,tail_env(env,at,word,shift),p))))

def tail_open(+more: G.Expr, +last: G.Expr, +env: G.Env, +p: S.Policy, +record: S.Value, +xs: S.Value, +at: S.Value,
              +word: S.Value, +shift: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},p,at,S.length(xs)),
    tail_next(more,env,p,word,shift,Load.load(xs,at),S.calculate(S.Plus{},False{},p,at,S.word(1n))),
    S.seq(record,S.seq(word,G.execute(last,G.Bind{4n,word,G.Bind{3n,record,env}},p))))

def tail_shape(+more: G.Expr, +last: G.Expr, +env: G.Env, +p: S.Policy) ->
  {G.execute(tail_code(more,last),env,p) ==
    tail_open(more,last,env,p,G.lookup(env,12n),G.lookup(env,13n),G.lookup(env,19n),G.lookup(env,22n),G.lookup(env,23n)) : S.Value}:
  {==}

def tail_more(+i: Nat, +env: G.Env, +p: S.Policy, +word: S.Value, +shift: S.Value, +x: S.Value, +at: S.Value) -> S.Value:
  tail_next(G.descend(i,0n,tail_loop()),env,p,word,shift,x,at)

def tail_form(+i: Nat, +env: G.Env, +p: S.Policy, +record: S.Value, +xs: S.Value, +at: S.Value, +word: S.Value, +shift: S.Value) -> S.Value:
  tail_open(G.descend(i,0n,tail_loop()),Q.body1(),env,p,record,xs,at,word,shift)

def tail_raw(+i: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(G.descend(1n+i,0n,tail_loop()),env,p) ==
    tail_form(i,env,p,G.lookup(env,12n),G.lookup(env,13n),G.lookup(env,19n),G.lookup(env,22n),G.lookup(env,23n)) : S.Value}:
  %tail_named(i) :
    {G.execute(_,env,p) ==
      tail_form(i,env,p,G.lookup(env,12n),G.lookup(env,13n),G.lookup(env,19n),G.lookup(env,22n),G.lookup(env,23n)) : S.Value}
  tail_shape(G.descend(i,0n,tail_loop()),Q.body1(),env,p)

def rotated(+p: S.Policy, +x: S.Value, +n: S.Value) -> S.Value:
  S.seq(x,S.seq(n,S.binary(S.BitOr{64n},p,S.binary(S.ShiftLeft{64n},p,x,S.apply(~S.narrow,S.word(6n),n)),
    S.apply(~S.shr,x,S.apply(~S.narrow,S.word(6n),S.binary(S.WrapSub{64n},p,S.word(64n),n))))))

def expanded(+xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>) -> G.Expr:
  G.expand(block_loop(),G.Bind{13n,V.part(lo,xs,text),G.EmptyEnv{}})

def again(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>) -> G.Expr:
  G.plug(P.after(1n,branch(expanded(xs,lo,text),True{})),0n,G.descend(i,0n,expanded(xs,lo,text)))

def block_stage3(go: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v12: S.Value, +v16: S.Value, +v17: S.Value, +v18: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      S.bind(S.binary(S.BitXor{64n},p,rotated(p,v12,S.word(17n)),v18),+v19 =>
      S.chain(rotated(p,v18,S.word(32n)),+v20 =>
      S.bind(S.binary(S.BitXor{64n},p,v16,v9),+v21 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v6,S.word(1n)),+v22 =>
      S.bind(at,+v23 =>
        G.execute(more,G.Bind{19n,v23,G.Bind{18n,v22,G.Bind{14n,v21,G.Bind{16n,v20,G.Bind{15n,v19,env}}}}},p))))))

def block_stage2(go: Bool, +gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v13: S.Value, +v14: S.Value, +v15: S.Value, +v12: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      S.bind(S.binary(S.WrapAdd{64n},p,v13,v15),+v16 =>
      S.bind(S.binary(S.BitXor{64n},p,rotated(p,v15,S.word(21n)),v16),+v17 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v14,v12),+v18 =>
        block_stage3(gate,more,G.Bind{16n,v18,G.Bind{17n,v17,G.Bind{14n,v16,env}}},p,v12,v16,v17,v18,v6,at,v9))))

def block_stage1(go: Bool, +gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v10: S.Value, +v11: S.Value, +v12: S.Value, +v4: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      S.chain(rotated(p,v11,S.word(32n)),+v13 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v4,v10),+v14 =>
      S.bind(S.binary(S.BitXor{64n},p,rotated(p,v10,S.word(16n)),v14),+v15 =>
        block_stage2(gate,gate,more,G.Bind{17n,v15,G.Bind{16n,v14,G.Bind{14n,v13,env}}},p,v13,v14,v15,v12,v6,at,v9))))

def block_stage0(go: Bool, +gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      S.bind(S.binary(S.BitXor{64n},p,v5,v9),+v10 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v2,v3),+v11 =>
      S.bind(S.binary(S.BitXor{64n},p,rotated(p,v3,S.word(13n)),v11),+v12 =>
        block_stage1(gate,gate,more,G.Bind{15n,v12,G.Bind{14n,v11,G.Bind{17n,v10,env}}},p,v10,v11,v12,v4,v6,at,v9))))

def block_more(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +p: S.Policy, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value,
               +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  block_stage0(True{},True{},G.descend(i,0n,expanded(xs,lo,text)),G.Bind{21n,v9,env},p,v2,v3,v4,v5,v6,at,v9)

def block_raw(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +p: S.Policy, +v: Nat) ->
  {G.execute(again(i,xs,lo,text),G.Bind{21n,S.word(v),env},p) == block_more(i,xs,lo,text,env,p,G.lookup(env,14n),G.lookup(env,15n),
    G.lookup(env,16n),G.lookup(env,17n),G.lookup(env,18n),S.calculate(S.Plus{},False{},p,G.lookup(env,19n),S.word(8n)),S.word(v)) : S.Value}:
  {==}

# The bindings after one trip. The later ones hide the earlier ones.
def block_env(env: G.Env, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v23: Nat, +v9: Nat) -> G.Env:
  +v10 = B.exclusive(64n,d,v9)
  +v11 = S.sum(64n,a,b)
  +v12 = B.exclusive(64n,C.rotate(b,13n,51n),v11)
  +v13 = C.rotate(v11,32n,32n)
  +v14 = S.sum(64n,c,v10)
  +v15 = B.exclusive(64n,C.rotate(v10,16n,48n),v14)
  +v16 = S.sum(64n,v13,v15)
  +v17 = B.exclusive(64n,C.rotate(v15,21n,43n),v16)
  +v18 = S.sum(64n,v14,v12)
  +v19 = B.exclusive(64n,C.rotate(v12,17n,47n),v18)
  +v20 = C.rotate(v18,32n,32n)
  +v21 = B.exclusive(64n,v16,v9)
  +v22 = S.sum(64n,k,1n)
  G.Bind{19n,S.word(v23),G.Bind{18n,S.word(v22),G.Bind{14n,S.word(v21),G.Bind{16n,S.word(v20),G.Bind{15n,S.word(v19),G.Bind{16n,S.word(v18),G.Bind{17n,S.word(v17),G.Bind{14n,S.word(v16),G.Bind{17n,S.word(v15),G.Bind{16n,S.word(v14),G.Bind{14n,S.word(v13),G.Bind{15n,S.word(v12),G.Bind{14n,S.word(v11),G.Bind{17n,S.word(v10),G.Bind{21n,S.word(v9),env}}}}}}}}}}}}}}}

def block_step3(+more: G.Expr, +env: G.Env, +p: S.Policy,
    +v12: Nat, +v16: Nat, +v17: Nat, +v18: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {block_stage3(True{},more,env,p,S.word(v12),S.word(v16),S.word(v17),S.word(v18),S.word(v6),S.word(at),S.word(v9)) == G.execute(more,G.Bind{19n,S.word(at),G.Bind{18n,S.word(S.sum(64n,v6,1n)),G.Bind{14n,S.word(B.exclusive(64n,v16,v9)),G.Bind{16n,S.word(C.rotate(v18,32n,32n)),G.Bind{15n,S.word(B.exclusive(64n,C.rotate(v12,17n,47n),v18)),env}}}}},p) : S.Value}:
  {==}

def block_step2(+gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v13: Nat, +v14: Nat, +v15: Nat, +v12: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {block_stage2(True{},gate,more,env,p,S.word(v13),S.word(v14),S.word(v15),S.word(v12),S.word(v6),S.word(at),S.word(v9)) == block_stage3(gate,more,G.Bind{16n,S.word(S.sum(64n,v14,v12)),G.Bind{17n,S.word(B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15))),G.Bind{14n,S.word(S.sum(64n,v13,v15)),env}}},p,S.word(v12),S.word(S.sum(64n,v13,v15)),S.word(B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15))),S.word(S.sum(64n,v14,v12)),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def block_step1(+gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v10: Nat, +v11: Nat, +v12: Nat, +v4: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {block_stage1(True{},gate,more,env,p,S.word(v10),S.word(v11),S.word(v12),S.word(v4),S.word(v6),S.word(at),S.word(v9)) == block_stage2(gate,gate,more,G.Bind{17n,S.word(B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,v4,v10))),G.Bind{16n,S.word(S.sum(64n,v4,v10)),G.Bind{14n,S.word(C.rotate(v11,32n,32n)),env}}},p,S.word(C.rotate(v11,32n,32n)),S.word(S.sum(64n,v4,v10)),S.word(B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,v4,v10))),S.word(v12),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def block_step0(+gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v2: Nat, +v3: Nat, +v4: Nat, +v5: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {block_stage0(True{},gate,more,env,p,S.word(v2),S.word(v3),S.word(v4),S.word(v5),S.word(v6),S.word(at),S.word(v9)) == block_stage1(gate,gate,more,G.Bind{15n,S.word(B.exclusive(64n,C.rotate(v3,13n,51n),S.sum(64n,v2,v3))),G.Bind{14n,S.word(S.sum(64n,v2,v3)),G.Bind{17n,S.word(B.exclusive(64n,v5,v9)),env}}},p,S.word(B.exclusive(64n,v5,v9)),S.word(S.sum(64n,v2,v3)),S.word(B.exclusive(64n,C.rotate(v3,13n,51n),S.sum(64n,v2,v3))),S.word(v4),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def block_values(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +p: S.Policy, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +at: Nat, +v: Nat) ->
  {block_more(i,xs,lo,text,env,p,S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(at),S.word(v)) ==
    G.execute(G.descend(i,0n,expanded(xs,lo,text)),block_env(env,a,b,c,d,k,at,v),p) : S.Value}:
  +v10 = B.exclusive(64n,d,v)
  +v11 = S.sum(64n,a,b)
  +v12 = B.exclusive(64n,C.rotate(b,13n,51n),v11)
  +v13 = C.rotate(v11,32n,32n)
  +v14 = S.sum(64n,c,v10)
  +v15 = B.exclusive(64n,C.rotate(v10,16n,48n),v14)
  +v16 = S.sum(64n,v13,v15)
  +v17 = B.exclusive(64n,C.rotate(v15,21n,43n),v16)
  +v18 = S.sum(64n,v14,v12)
  +more = G.descend(i,0n,expanded(xs,lo,text))
  +go = block_more(i,xs,lo,text,env,p,S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(at),S.word(v))
  +e1 : G.Env = G.Bind{15n,S.word(v12),G.Bind{14n,S.word(v11),G.Bind{17n,S.word(v10),G.Bind{21n,S.word(v),env}}}}
  +e2 : G.Env = G.Bind{17n,S.word(v15),G.Bind{16n,S.word(v14),G.Bind{14n,S.word(v13),e1}}}
  +e3 : G.Env = G.Bind{16n,S.word(v18),G.Bind{17n,S.word(v17),G.Bind{14n,S.word(v16),e2}}}
  %block_step3(more,e3,p,v12,v16,v17,v18,k,at,v) : {go == _ : S.Value}
  %block_step2(True{},more,e2,p,v13,v14,v15,v12,k,at,v) : {go == _ : S.Value}
  %block_step1(True{},more,e1,p,v10,v11,v12,c,k,at,v) : {go == _ : S.Value}
  block_step0(True{},more,G.Bind{21n,S.word(v),env},p,a,b,c,d,k,at,v)

def known(+env: G.Env) -> List<&2,S.Value>:
  [G.lookup(env,14n),G.lookup(env,15n),G.lookup(env,16n),G.lookup(env,17n),G.lookup(env,18n)]

def words(s: T.Sponge) -> List<&2,S.Value>:
  match s:
    case T.Lanes{a,b,c,d,k}: [S.word(a),S.word(b),S.word(c),S.word(d),S.word(k)]

def At(+env: G.Env, +i: Nat, +v: S.Value) -> Data:
  {G.lookup(env,i) == v : S.Value}

def Holds(+env: G.Env, +s: T.Sponge) -> Data:
  {known(env) == words(s) : List<&2,S.Value>}

def next(+env: G.Env, s: T.Sponge, +at: Nat, +v: Nat) -> G.Env:
  match s:
    case T.Lanes{a,b,c,d,k}: block_env(env,a,b,c,d,k,at,v)

def holds(+env: G.Env, +s: T.Sponge, +at: Nat, +v: Nat) -> Holds(next(env,s,at,v),T.feed(s,v)):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

def Outer(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +limit: Nat) -> Data:
  {[G.lookup(env,12n),G.lookup(env,13n),G.lookup(env,20n)] == [S.Good{T.record(r)},V.part(lo,xs,text),S.word(limit)] : List<&2,S.Value>}

def kept(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +limit: Nat, +s: T.Sponge, +at: Nat, +v: Nat, e: Outer(env,r,xs,lo,text,limit)) ->
  Outer(next(env,s,at,v),r,xs,lo,text,limit):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: e

def reached(+env: G.Env, +s: T.Sponge, +at: Nat, +v: Nat) -> At(next(env,s,at,v),19n,S.word(at)):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

# The tail loop reads its cursor, word and shift from the last bindings.
def tail_values(+i: Nat, +env: G.Env, +p: S.Policy, +word: Nat, +shift: Nat, +held: Bool, +x: Nat, +fits: Bool, +at: Nat) ->
  {tail_more(i,env,p,S.word(word),S.word(shift),Load.byte(held,x),S.choose(S.bit(fits),S.word(at),S.Fault{})) ==
    S.choose(S.bit(held),S.choose(S.bit(fits),G.execute(G.descend(i,0n,tail_loop()),
      tail_env(env,S.word(at),S.word(R.place(B.low(6n,shift),word,x)),S.word(S.sum(64n,shift,8n))),p),S.Fault{}),S.Fault{}) : S.Value}:
  match held fits:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def tail_walk(+n: Nat, +env: G.Env, +p: S.Policy, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +ok: V.Cut(lo,xs,text), +s: T.Sponge, +at: Nat, +word: Nat, +shift: Nat,
              +e0: At(env,12n,S.Good{T.record(s)}), +e1: At(env,13n,V.part(lo,xs,text)), +e13: At(env,19n,S.word(at)),
              +e16: At(env,22n,S.word(word)), +e17: At(env,23n,S.word(shift))) ->
  {G.execute(G.descend(n,0n,tail_loop()),env,p) == R.tail(n,p,xs,s,at,word,shift) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +i:
      +go = G.execute(G.descend(1n+i,0n,tail_loop()),env,p)
      +more = Cmp.is_lt(Z.compare(at,S.count(xs)))
      +held = R.held(xs,at)
      +fits = R.fits(p,at,1n)
      +to = S.sum(64n,at,1n)
      +x = W.byte(xs,at)
      +w2 = R.place(B.low(6n,shift),word,x)
      +s2 = S.sum(64n,shift,8n)
      +end : S.Value = S.Good{T.record(T.feed(s,word))}
      +record : S.Value = S.Good{T.record(s)}
      %tail_walk(i,tail_env(env,S.word(to),S.word(w2),S.word(s2)),p,xs,lo,text,ok,s,to,w2,s2,e0,e1,{==},{==},{==}) :
        {go == S.choose(S.bit(more),S.choose(S.bit(held),S.choose(S.bit(fits),_,S.Fault{}),S.Fault{}),end) : S.Value}
      %tail_values(i,env,p,word,shift,held,x,fits,to) : {go == S.choose(S.bit(more),_,end) : S.Value}
      %step_one(p,at) : {go == S.choose(S.bit(more),tail_more(i,env,p,S.word(word),S.word(shift),Load.byte(held,x),_),end) : S.Value}
      +moved = S.calculate(S.Plus{},False{},p,S.word(at),S.word(1n))
      %V.checked(lo,xs,text,ok,at) : {go == S.choose(S.bit(more),tail_more(i,env,p,S.word(word),S.word(shift),_,moved),end) : S.Value}
      %source_word(s,word,env,p) :
        {go == S.choose(S.bit(more),tail_more(i,env,p,S.word(word),S.word(shift),Load.load(V.part(lo,xs,text),S.word(at)),moved),_) : S.Value}
      %e0 : {go == tail_form(i,env,p,_,V.part(lo,xs,text),S.word(at),S.word(word),S.word(shift)) : S.Value}
      %e1 : {go == tail_form(i,env,p,G.lookup(env,12n),_,S.word(at),S.word(word),S.word(shift)) : S.Value}
      %e13 : {go == tail_form(i,env,p,G.lookup(env,12n),G.lookup(env,13n),_,S.word(word),S.word(shift)) : S.Value}
      %e16 : {go == tail_form(i,env,p,G.lookup(env,12n),G.lookup(env,13n),G.lookup(env,19n),_,S.word(shift)) : S.Value}
      %e17 : {go == tail_form(i,env,p,G.lookup(env,12n),G.lookup(env,13n),G.lookup(env,19n),G.lookup(env,22n),_) : S.Value}
      tail_raw(i,env,p)

# The statements after the block loop. Each store of a field is one step,
# with the statements that follow it left open.
def store_form(+i: Nat, +rest: G.Expr, +env: G.Env, +p: S.Policy, +v: S.Value, +record: S.Value) -> S.Value:
  +next = S.update(v,record,i)
  S.seq(next,G.execute(rest,G.Bind{12n,next,env},p))

def store_raw(+i: Nat, +j: Nat, +rest: G.Expr, +env: G.Env, +p: S.Policy) ->
  {G.execute(G.Let{12n,G.Update{12n,i,G.Name{j}},rest},env,p) == store_form(i,rest,env,p,G.lookup(env,j),G.lookup(env,12n)) : S.Value}:
  {==}

def store(+i: Nat, +j: Nat, +rest: G.Expr, +env: G.Env, +p: S.Policy, +r: S.Atom, +q: S.Atom, +x: Nat,
          +e0: At(env,12n,S.Good{r}), +ej: At(env,j,S.word(x)), +set: {S.update(S.word(x),S.Good{r},i) == S.Good{q} : S.Value}) ->
  {G.execute(G.Let{12n,G.Update{12n,i,G.Name{j}},rest},env,p) == G.execute(rest,G.Bind{12n,S.Good{q},env},p) : S.Value}:
  +go = G.execute(G.Let{12n,G.Update{12n,i,G.Name{j}},rest},env,p)
  %set : {go == S.seq(_,G.execute(rest,G.Bind{12n,_,env},p)) : S.Value}
  %e0 : {go == store_form(i,rest,env,p,S.word(x),_) : S.Value}
  %ej : {go == store_form(i,rest,env,p,_,G.lookup(env,12n)) : S.Value}
  store_raw(i,j,rest,env,p)

def stores(+rest: G.Expr) -> G.Expr:
  G.Let{12n,G.Update{12n,0n,G.Name{14n}},G.Let{12n,G.Update{12n,1n,G.Name{15n}},G.Let{12n,G.Update{12n,2n,G.Name{16n}},
    G.Let{12n,G.Update{12n,3n,G.Name{17n}},G.Let{12n,G.Update{12n,4n,G.Name{18n}},rest}}}}}

def partial(+loop: G.Expr) -> G.Expr:
  G.If{G.Binary{S.SignedLt{},G.Name{19n},G.Length{G.Name{13n}}},
    G.Let{22n,G.Integer{0n},G.Let{23n,G.Integer{0n},loop}},G.Name{12n}}

def rest_code(+xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>) -> {branch(expanded(xs,lo,text),False{}) == stores(partial(G.Expanded{G.descend(1n+S.count(xs),0n,tail_loop())})) : G.Expr}:
  {==}

def rest_env(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +f: Nat, +g: Nat, +h: Nat, +i: Nat, +j: Nat, env: G.Env) -> G.Env:
  G.Bind{12n,S.Good{T.record(T.Lanes{a,b,c,d,k})},G.Bind{12n,S.Good{T.record(T.Lanes{a,b,c,d,j})},
    G.Bind{12n,S.Good{T.record(T.Lanes{a,b,c,i,j})},G.Bind{12n,S.Good{T.record(T.Lanes{a,b,h,i,j})},
      G.Bind{12n,S.Good{T.record(T.Lanes{a,g,h,i,j})},env}}}}}

def stored_all(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +f: Nat, +g: Nat, +h: Nat, +i: Nat, +j: Nat, +rest: G.Expr, +env: G.Env, +p: S.Policy,
               +e0: At(env,12n,S.Good{T.record(T.Lanes{f,g,h,i,j})}), +ea: At(env,14n,S.word(a)), +eb: At(env,15n,S.word(b)),
               +ec: At(env,16n,S.word(c)), +ed: At(env,17n,S.word(d)), +ek: At(env,18n,S.word(k))) ->
  {G.execute(stores(rest),env,p) == G.execute(rest,rest_env(a,b,c,d,k,f,g,h,i,j,env),p) : S.Value}:
  +go = G.execute(stores(rest),env,p)
  +r0 = T.record(T.Lanes{f,g,h,i,j})
  +r1 = T.record(T.Lanes{a,g,h,i,j})
  +r2 = T.record(T.Lanes{a,b,h,i,j})
  +r3 = T.record(T.Lanes{a,b,c,i,j})
  +r4 = T.record(T.Lanes{a,b,c,d,j})
  +r5 = T.record(T.Lanes{a,b,c,d,k})
  +n1 : G.Env = G.Bind{12n,S.Good{r1},env}
  +n2 : G.Env = G.Bind{12n,S.Good{r2},n1}
  +n3 : G.Env = G.Bind{12n,S.Good{r3},n2}
  +n4 : G.Env = G.Bind{12n,S.Good{r4},n3}
  +c4 : G.Expr = G.Let{12n,G.Update{12n,4n,G.Name{18n}},rest}
  +c3 : G.Expr = G.Let{12n,G.Update{12n,3n,G.Name{17n}},c4}
  +c2 : G.Expr = G.Let{12n,G.Update{12n,2n,G.Name{16n}},c3}
  +c1 : G.Expr = G.Let{12n,G.Update{12n,1n,G.Name{15n}},c2}
  %store(4n,18n,rest,n4,p,r4,r5,k,{==},ek,{==}) : {go == _ : S.Value}
  %store(3n,17n,c4,n3,p,r3,r4,d,{==},ed,{==}) : {go == _ : S.Value}
  %store(2n,16n,c3,n2,p,r2,r3,c,{==},ec,{==}) : {go == _ : S.Value}
  %store(1n,15n,c2,n1,p,r1,r2,b,{==},eb,{==}) : {go == _ : S.Value}
  store(0n,14n,c1,env,p,r0,r1,a,e0,ea,{==})

def partial_form(+loop: G.Expr, +env: G.Env, +p: S.Policy, +data: S.Value, +at: S.Value, +record: S.Value) -> S.Value:
  +z = S.word(0n)
  S.choose(S.binary(S.SignedLt{},p,at,S.length(data)),G.execute(loop,G.Bind{23n,z,G.Bind{22n,z,env}},p),record)

def partial_raw(+loop: G.Expr, +env: G.Env, +p: S.Policy) ->
  {G.execute(partial(loop),env,p) == partial_form(loop,env,p,G.lookup(env,13n),G.lookup(env,19n),G.lookup(env,12n)) : S.Value}:
  {==}

def block_form(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +p: S.Policy, +data: S.Value, +at: S.Value, +limit: S.Value, +end: S.Value) -> S.Value:
  +v = Load.block(p,data,at)
  S.choose(S.binary(S.SignedLe{},p,at,limit),S.seq(v,G.execute(again(i,xs,lo,text),G.Bind{21n,v,env},p)),end)

# One trip of the block loop. The word, the rest of the trip and the
# statements after the loop stay open.
def block_code(+word: G.Expr, +trip: G.Expr, +last: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLe{},G.Name{19n},G.Name{20n}},G.Let{21n,word,trip},last}}

def assigned(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{k,x,y}: x
    case _: G.Abort{}

def joined(e: G.Expr, first: Bool) -> G.Expr:
  match e first:
    case G.Binary{op,x,y} True{}: x
    case G.Binary{op,x,y} False{}: y
    case _ _: G.Abort{}

def block_word() -> G.Expr: assigned(branch(block_loop(),True{}))

def block_named(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>) ->
  {block_code(block_word(),again(i,xs,lo,text),branch(expanded(xs,lo,text),False{})) == G.descend(1n+i,0n,expanded(xs,lo,text)) : G.Expr}:
  {==}

def block_open(+trip: G.Expr, +env: G.Env, +p: S.Policy, +at: S.Value, +limit: S.Value, +v: S.Value, +end: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLe{},p,at,limit),S.seq(v,G.execute(trip,G.Bind{21n,v,env},p)),end)

def block_shape(+x: G.Expr, +y: G.Expr, +trip: G.Expr, +last: G.Expr, +env: G.Env, +p: S.Policy) ->
  {G.execute(block_code(G.Binary{S.BitOr{64n},x,y},trip,last),env,p) ==
    block_open(trip,env,p,G.lookup(env,19n),G.lookup(env,20n),G.execute(G.Binary{S.BitOr{64n},x,y},env,p),G.execute(last,env,p)) : S.Value}:
  {==}

def block_loaded(+env: G.Env, +p: S.Policy) ->
  {G.execute(block_word(),env,p) == Load.block(p,G.lookup(env,13n),G.lookup(env,19n)) : S.Value}:
  {==}

def block_split(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +p: S.Policy) ->
  {G.execute(G.descend(1n+i,0n,expanded(xs,lo,text)),env,p) ==
    block_form(i,xs,lo,text,env,p,G.lookup(env,13n),G.lookup(env,19n),G.lookup(env,20n),G.execute(branch(expanded(xs,lo,text),False{}),env,p)) : S.Value}:
  +trip = again(i,xs,lo,text)
  +last = branch(expanded(xs,lo,text),False{})
  +end = G.execute(last,env,p)
  +out = block_form(i,xs,lo,text,env,p,G.lookup(env,13n),G.lookup(env,19n),G.lookup(env,20n),end)
  %block_named(i,xs,lo,text) : {G.execute(_,env,p) == out : S.Value}
  +go = G.execute(block_code(block_word(),trip,last),env,p)
  %block_loaded(env,p) : {go == block_open(trip,env,p,G.lookup(env,19n),G.lookup(env,20n),_,end) : S.Value}
  block_shape(joined(block_word(),True{}),joined(block_word(),False{}),trip,last,env,p)

def item(xs: List<&2,S.Value>, n: Nat) -> S.Value:
  match xs n:
    case Nil{} _: S.Fault{}
    case x <> rest 0n: x
    case x <> rest 1n+i: item(rest,i)



def owner(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +limit: Nat, e: Outer(env,r,xs,lo,text,limit)) -> At(env,12n,S.Good{T.record(r)}):
  %e : {G.lookup(env,12n) == item(_,0n) : S.Value}
  {==}

def source(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +limit: Nat, e: Outer(env,r,xs,lo,text,limit)) -> At(env,13n,V.part(lo,xs,text)):
  %e : {G.lookup(env,13n) == item(_,1n) : S.Value}
  {==}

def bound(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +limit: Nat, e: Outer(env,r,xs,lo,text,limit)) -> At(env,20n,S.word(limit)):
  %e : {G.lookup(env,20n) == item(_,2n) : S.Value}
  {==}

def lane(+env: G.Env, +s: T.Sponge, +held: Holds(env,s), +n: Nat) -> {item(known(env),n) == item(words(s),n) : S.Value}:
  %held : {item(known(env),n) == item(_,n) : S.Value}
  {==}

def finished(+env: G.Env, +p: S.Policy, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +ok: V.Cut(lo,xs,text), +s: T.Sponge, +r: T.Sponge, +at: Nat,
             +e0: At(env,12n,S.Good{T.record(r)}), +e1: At(env,13n,V.part(lo,xs,text)), +e13: At(env,19n,S.word(at)), +held: Holds(env,s)) ->
  {G.execute(branch(expanded(xs,lo,text),False{}),env,p) == R.finish(1n+S.count(xs),p,xs,s,at) : S.Value}:
  match s r:
    case T.Lanes{+a,+b,+c,+d,+k} T.Lanes{+f,+g,+h,+i,+j}:
      +full : T.Sponge = T.Lanes{a,b,c,d,k}
      +z = S.word(0n)
      +loop : G.Expr = G.Expanded{G.descend(1n+S.count(xs),0n,tail_loop())}
      +rest = partial(loop)
      +go = G.execute(stores(rest),env,p)
      +last = rest_env(a,b,c,d,k,f,g,h,i,j,env)
      +record : S.Value = S.Good{T.record(full)}
      %Equal.sym(G.Expr,branch(expanded(xs,lo,text),False{}),stores(rest),rest_code(xs,lo,text)) : {G.execute(_,env,p) == R.finish(1n+S.count(xs),p,xs,full,at) : S.Value}
      %tail_walk(1n+S.count(xs),G.Bind{23n,z,G.Bind{22n,z,last}},p,xs,lo,text,ok,full,at,0n,0n,{==},e1,e13,{==},{==}) :
        {go == S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.count(xs)))),_,record) : S.Value}
      %e13 : {go == partial_form(loop,last,p,V.part(lo,xs,text),_,record) : S.Value}
      %e1 : {go == partial_form(loop,last,p,_,G.lookup(env,19n),record) : S.Value}
      %partial_raw(loop,last,p) : {go == _ : S.Value}
      stored_all(a,b,c,d,k,f,g,h,i,j,rest,env,p,e0,lane(env,full,held,0n),lane(env,full,held,1n),lane(env,full,held,2n),
        lane(env,full,held,3n),lane(env,full,held,4n))

# A block trip on the values that its bindings hold.
def block_on(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +p: S.Policy, +vs: List<&2,S.Value>, +at: S.Value, +v: Nat) -> S.Value:
  match vs:
    case a <> b <> c <> d <> k <> Nil{}: block_more(i,xs,lo,text,env,p,a,b,c,d,k,at,S.word(v))
    case _: S.Fault{}

def block_next(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +p: S.Policy, +s: T.Sponge, +fits: Bool, +to: Nat, +v: Nat) ->
  {block_on(i,xs,lo,text,env,p,words(s),S.choose(S.bit(fits),S.word(to),S.Fault{}),v) ==
    S.choose(S.bit(fits),G.execute(G.descend(i,0n,expanded(xs,lo,text)),next(env,s,to,v),p),S.Fault{}) : S.Value}:
  match s fits:
    case T.Lanes{+a,+b,+c,+d,+k} True{}: block_values(i,xs,lo,text,env,p,a,b,c,d,k,to,v)
    case T.Lanes{+a,+b,+c,+d,+k} False{}: {==}

def block_trip(+i: Nat, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +p: S.Policy, +s: T.Sponge, +at: Nat, +v: Nat,
               +e13: At(env,19n,S.word(at)), +h: Holds(env,s)) ->
  {G.execute(again(i,xs,lo,text),G.Bind{21n,S.word(v),env},p) ==
    S.choose(S.bit(R.fits(p,at,8n)),G.execute(G.descend(i,0n,expanded(xs,lo,text)),next(env,s,S.sum(64n,at,8n),v),p),S.Fault{}) : S.Value}:
  +go = G.execute(again(i,xs,lo,text),G.Bind{21n,S.word(v),env},p)
  %block_next(i,xs,lo,text,env,p,s,R.fits(p,at,8n),S.sum(64n,at,8n),v) : {go == _ : S.Value}
  %step_eight(p,at) : {go == block_on(i,xs,lo,text,env,p,words(s),_,v) : S.Value}
  %e13 : {go == block_on(i,xs,lo,text,env,p,words(s),S.calculate(S.Plus{},False{},p,_,S.word(8n)),v) : S.Value}
  %h : {go == block_on(i,xs,lo,text,env,p,_,S.calculate(S.Plus{},False{},p,G.lookup(env,19n),S.word(8n)),v) : S.Value}
  block_raw(i,xs,lo,text,env,p,v)

def absent(+t: G.Expr, +env: G.Env, +p: S.Policy, +i: Bool, +j: Bool, +k: Bool, +l: Bool, +m: Bool, +o: Bool, +q: Bool, +u: Bool, +v: Nat) ->
  {S.seq(Load.nested(i,j,k,l,m,o,q,u,S.word(v)),G.execute(t,G.Bind{21n,Load.nested(i,j,k,l,m,o,q,u,S.word(v)),env},p)) ==
    Load.nested(i,j,k,l,m,o,q,u,G.execute(t,G.Bind{21n,S.word(v),env},p)) : S.Value}:
  match i j k l m o q u:
    case False{} _ _ _ _ _ _ _: {==}
    case True{} False{} _ _ _ _ _ _: {==}
    case True{} True{} False{} _ _ _ _ _: {==}
    case True{} True{} True{} False{} _ _ _ _: {==}
    case True{} True{} True{} True{} False{} _ _ _: {==}
    case True{} True{} True{} True{} True{} False{} _ _: {==}
    case True{} True{} True{} True{} True{} True{} False{} _: {==}
    case True{} True{} True{} True{} True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{} True{} True{} True{} True{}: {==}

def walk(+n: Nat, +env: G.Env, +p: S.Policy, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +ok: V.Cut(lo,xs,text), +r: T.Sponge, +s: T.Sponge, +limit: Nat, +at: Nat,
         +outer: Outer(env,r,xs,lo,text,limit), +h: Holds(env,s), +e13: At(env,19n,S.word(at))) ->
  {G.execute(G.descend(n,0n,expanded(xs,lo,text)),env,p) == R.blocks(n,1n+S.count(xs),p,xs,limit,s,at) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +i:
      +go = G.execute(G.descend(1n+i,0n,expanded(xs,lo,text)),env,p)
      +more = Cmp.is_le(Z.compare(at,limit))
      +v = R.block(xs,at)
      +to = S.sum(64n,at,8n)
      +end = R.finish(1n+S.count(xs),p,xs,s,at)
      +stop = G.execute(branch(expanded(xs,lo,text),False{}),env,p)
      +data = V.part(lo,xs,text)
      +e0 = owner(env,r,xs,lo,text,limit,outer)
      +e1 = source(env,r,xs,lo,text,limit,outer)
      %walk(i,next(env,s,to,v),p,xs,lo,text,ok,r,T.feed(s,v),limit,to,kept(env,r,xs,lo,text,limit,s,to,v,outer),holds(env,s,to,v),reached(env,s,to,v)) :
        {go == S.choose(S.bit(more),R.every(xs,at,S.choose(S.bit(R.fits(p,at,8n)),_,S.Fault{})),end) : S.Value}
      %block_trip(i,xs,lo,text,env,p,s,at,v,e13,h) : {go == S.choose(S.bit(more),R.every(xs,at,_),end) : S.Value}
      %absent(again(i,xs,lo,text),env,p,R.held(xs,at),R.held(xs,Nat.add(at,1n)),R.held(xs,Nat.add(at,2n)),R.held(xs,Nat.add(at,3n)),
          R.held(xs,Nat.add(at,4n)),R.held(xs,Nat.add(at,5n)),R.held(xs,Nat.add(at,6n)),R.held(xs,Nat.add(at,7n)),v) :
        {go == S.choose(S.bit(more),_,end) : S.Value}
      %V.gathered(p,lo,xs,text,ok,at) :
        {go == S.choose(S.bit(more),S.seq(_,G.execute(again(i,xs,lo,text),G.Bind{21n,_,env},p)),end) : S.Value}
      %finished(env,p,xs,lo,text,ok,s,r,at,e0,e1,e13,h) : {go == block_form(i,xs,lo,text,env,p,data,S.word(at),S.word(limit),_) : S.Value}
      %e1 : {go == block_form(i,xs,lo,text,env,p,_,S.word(at),S.word(limit),stop) : S.Value}
      %e13 : {go == block_form(i,xs,lo,text,env,p,G.lookup(env,13n),_,S.word(limit),stop) : S.Value}
      %bound(env,r,xs,lo,text,limit,outer) : {go == block_form(i,xs,lo,text,env,p,G.lookup(env,13n),G.lookup(env,19n),_,stop) : S.Value}
      block_split(i,xs,lo,text,env,p)

# The whole function, from the record that already holds the length.
def begin(+code: G.Expr, +p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, x: S.Value) -> S.Value:
  S.chain(x,+v => S.bind(S.member(v,0n),+a => S.bind(S.member(v,1n),+b => S.bind(S.member(v,2n),+c =>
    S.bind(S.member(v,3n),+d => S.bind(S.member(v,4n),+k => S.bind(S.word(0n),+at =>
    S.bind(S.calculate(S.Minus{},False{},p,S.word(S.count(xs)),S.word(8n)),+limit =>
      G.execute(code,
        G.Bind{20n,limit,G.Bind{19n,at,G.Bind{18n,k,G.Bind{17n,d,G.Bind{16n,c,G.Bind{15n,b,G.Bind{14n,a,G.Bind{12n,v,env}}}}}}}},p)))))))))

def ready(+env: G.Env, s: T.Sponge, +limit: S.Value) -> G.Env:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      G.Bind{20n,limit,G.Bind{19n,S.word(0n),G.Bind{18n,S.word(k),G.Bind{17n,S.word(d),G.Bind{16n,S.word(c),
        G.Bind{15n,S.word(b),G.Bind{14n,S.word(a),G.Bind{12n,S.Good{T.record(T.Lanes{a,b,c,d,k})},env}}}}}}}}

def opened_code(+code: G.Expr, +p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, +s: T.Sponge, +limit: S.Value) -> S.Value:
  S.seq(limit,G.execute(code,ready(env,s,limit),p))

def started(+p: S.Policy, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +env: G.Env, +s: T.Sponge, +limit: S.Value) -> S.Value:
  opened_code(G.descend(1n+S.count(xs),0n,expanded(xs,lo,text)),p,xs,env,s,limit)

def begin_words(+code: G.Expr, +p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, +s: T.Sponge) ->
  {begin(code,p,xs,env,S.Good{T.record(s)}) == opened_code(code,p,xs,env,s,S.calculate(S.Minus{},False{},p,S.word(S.count(xs)),S.word(8n))) : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

def ready_outer(+env: G.Env, +s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +limit: Nat, +e1: At(env,13n,V.part(lo,xs,text))) ->
  Outer(ready(env,s,S.word(limit)),s,xs,lo,text,limit):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      +record : S.Value = S.Good{T.record(T.Lanes{a,b,c,d,k})}
      %Equal.sym(S.Value,G.lookup(env,13n),V.part(lo,xs,text),e1) :
        {[record,_,S.word(limit)] == [record,V.part(lo,xs,text),S.word(limit)] : List<&2,S.Value>}
      {==}

def ready_holds(+env: G.Env, +s: T.Sponge, +limit: Nat) -> Holds(ready(env,s,S.word(limit)),s):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

def ready_at(+env: G.Env, +s: T.Sponge, +limit: Nat) -> At(ready(env,s,S.word(limit)),19n,S.word(0n)):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

def limited(+code: G.Expr, +p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, +s: T.Sponge, +limit: Nat, +fits: Bool) ->
  {opened_code(code,p,xs,env,s,S.choose(S.bit(fits),S.word(limit),S.Fault{})) ==
    S.choose(S.bit(fits),G.execute(code,ready(env,s,S.word(limit)),p),S.Fault{}) : S.Value}:
  match fits:
    case False{}: {==}
    case True{}: {==}

def run_words(+p: S.Policy, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +ok: V.Cut(lo,xs,text), +env: G.Env, +s: T.Sponge, +limit: Nat, +fits: Bool, +e1: At(env,13n,V.part(lo,xs,text))) ->
  {started(p,xs,lo,text,env,s,S.choose(S.bit(fits),S.word(limit),S.Fault{})) ==
    S.choose(S.bit(fits),R.blocks(1n+S.count(xs),1n+S.count(xs),p,xs,limit,s,0n),S.Fault{}) : S.Value}:
  +loop = G.descend(1n+S.count(xs),0n,expanded(xs,lo,text))
  %walk(1n+S.count(xs),ready(env,s,S.word(limit)),p,xs,lo,text,ok,s,s,limit,0n,ready_outer(env,s,xs,lo,text,limit,e1),ready_holds(env,s,limit),ready_at(env,s,limit)) :
    {started(p,xs,lo,text,env,s,S.choose(S.bit(fits),S.word(limit),S.Fault{})) == S.choose(S.bit(fits),_,S.Fault{}) : S.Value}
  limited(loop,p,xs,env,s,limit,fits)

def loops(+v: S.Value) -> G.Expr:
  G.descend(S.visits(v),0n,G.expand(block_loop(),G.Bind{13n,v,G.EmptyEnv{}}))

def text_code(+code: G.Expr,+loop: G.Expr) -> G.Expr:
  G.Block{G.Let{12n,G.Call{1n,G.Let{3n,G.Name{12n},G.Let{4n,G.Length{G.Name{13n}},code}}},
    G.Let{14n,G.Member{12n,0n},G.Let{15n,G.Member{12n,1n},G.Let{16n,G.Member{12n,2n},G.Let{17n,G.Member{12n,3n},
      G.Let{18n,G.Member{12n,4n},G.Let{19n,G.Integer{0n},
        G.Let{20n,G.Compute{S.Minus{},False{},G.Length{G.Name{13n}},G.Integer{8n}},G.Expanded{loop}}}}}}}}}}

def ge(a: G.Expr,b: G.Expr) -> G.Expr: G.Binary{S.SignedGe{},a,b}
def lt(a: G.Expr,b: G.Expr) -> G.Expr: G.Binary{S.SignedLt{},a,b}

def shell(+word: G.Expr,+body: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.Or{},lt(G.Name{2n},G.Integer{0n}),ge(G.Name{2n},G.Length{G.Member{0n,15n}})},
    G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Boundary{True{},0n},word}}}},
    G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},
    G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},word}}}},
    G.If{lt(G.Name{9n},G.Integer{0n}),
      G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},
        G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},
          G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},
            G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},
              G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},
          G.Name{1n}}},
      G.Name{1n}}}}}}

# The part of the text that one token spans.
def token(+tokens: List<&2,List<&2,Nat>>,+z: S.Value) -> S.Value: S.apply(~S.index,S.table(tokens),z)
def slice(+text: List<&2,Nat>,+v: S.Value) -> S.Value:
  S.apply(~S.subview,S.view(text),S.apply(~S.pair,S.widen32(S.member(v,1n)),S.widen32(S.member(v,2n))))
def entry(+nodes: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  S.widen32(S.apply(~S.column,S.table(nodes),S.apply(~S.pair,S.word(i),S.word(3n))))

# One call that absorbs a part of the text, in the captured source.
def inside_env(+env: G.Env,+s: T.Sponge,+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>) -> G.Env:
  G.Bind{13n,V.part(lo,xs,text),G.Bind{12n,S.Good{T.record(s)},env}}

def text_shape(+word: G.Expr,+loop: G.Expr,+env: G.Env,+s: T.Sponge,+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>,+p: S.Policy) ->
  {G.execute(text_code(word,loop),inside_env(env,s,xs,lo,text),p) ==
    begin(loop,p,xs,inside_env(env,s,xs,lo,text),
      G.execute(word,G.Bind{4n,S.word(S.count(xs)),G.Bind{3n,S.Good{T.record(s)},inside_env(env,s,xs,lo,text)}},p)) : S.Value}:
  {==}

def text_started(+env: G.Env,+s: T.Sponge,+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>,+p: S.Policy,+loop: G.Expr) ->
  {G.execute(text_code(Q.body1(),loop),inside_env(env,s,xs,lo,text),p) ==
    begin(loop,p,xs,inside_env(env,s,xs,lo,text),S.Good{T.record(T.feed(s,S.count(xs)))}) : S.Value}:
  +scope = inside_env(env,s,xs,lo,text)
  %source_word(s,S.count(xs),scope,p) :
    {G.execute(text_code(Q.body1(),loop),scope,p) == begin(loop,p,xs,scope,_) : S.Value}
  text_shape(Q.body1(),loop,env,s,xs,lo,text,p)

# The loops as the source sizes them and as the blocks are counted. Each step
# compares code or numbers, never results, so the kernel runs nothing.
def loops_open(+v: S.Value) -> {loops(v) == G.descend(S.visits(v),0n,G.expand(block_loop(),G.Bind{13n,v,G.EmptyEnv{}})) : G.Expr}: {==}

def visits_are(+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>) -> {S.visits(V.part(lo,xs,text)) == 1n+S.count(xs) : Nat}: {==}

def expanded_open(+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>) ->
  {G.expand(block_loop(),G.Bind{13n,V.part(lo,xs,text),G.EmptyEnv{}}) == expanded(xs,lo,text) : G.Expr}: {==}

def loops_count(+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>) ->
  {loops(V.part(lo,xs,text)) == G.descend(1n+S.count(xs),0n,expanded(xs,lo,text)) : G.Expr}:
  %visits_are(xs,lo,text) : {loops(V.part(lo,xs,text)) == G.descend(_,0n,expanded(xs,lo,text)) : G.Expr}
  %expanded_open(xs,lo,text) : {loops(V.part(lo,xs,text)) == G.descend(S.visits(V.part(lo,xs,text)),0n,_) : G.Expr}
  loops_open(V.part(lo,xs,text))

def opens_as(+p: S.Policy,+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>,+env: G.Env,+s: T.Sponge,+limit: S.Value) ->
  {opened_code(loops(V.part(lo,xs,text)),p,xs,env,s,limit) == started(p,xs,lo,text,env,s,limit) : S.Value}:
  %loops_count(xs,lo,text) : {opened_code(loops(V.part(lo,xs,text)),p,xs,env,s,limit) == opened_code(_,p,xs,env,s,limit) : S.Value}
  {==}

def text_run(+env: G.Env,+s: T.Sponge,+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>,+p: S.Policy,+ok: V.Cut(lo,xs,text)) ->
  {G.execute(text_code(Q.body1(),loops(V.part(lo,xs,text))),inside_env(env,s,xs,lo,text),p) == R.whole(1n+S.count(xs),p,xs,s) : S.Value}:
  +n = S.count(xs)
  +t = T.feed(s,n)
  +scope = inside_env(env,s,xs,lo,text)
  +loop = loops(V.part(lo,xs,text))
  +go = G.execute(text_code(Q.body1(),loop),scope,p)
  %run_words(p,xs,lo,text,ok,scope,t,S.difference(64n,n,8n),R.room(p,n),{==}) : {go == _ : S.Value}
  %last_block(p,n) : {go == started(p,xs,lo,text,scope,t,_) : S.Value}
  %opens_as(p,xs,lo,text,scope,t,S.calculate(S.Minus{},False{},p,S.word(n),S.word(8n))) : {go == _ : S.Value}
  %begin_words(loop,p,xs,scope,t) : {go == _ : S.Value}
  text_started(env,s,xs,lo,text,p,loop)

# The control flow leaves the two called functions open. The captured
# source and the model both reduce to it.
def Word3() -> Type: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value

def outside(lo: Cmp,hi: Cmp) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(lo)),S.bit(Cmp.is_ge(hi)))

def present(+z: Nat,+size: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(Z.compare(z,0n))),S.bit(Cmp.is_lt(Z.compare(z,size))))

def spelled(+p: S.Policy,+v: S.Value,+size: Nat) -> S.Value:
  S.binary(S.And{},p,S.binary(S.SignedGe{},p,v,S.word(0n)),S.binary(S.SignedLt{},p,v,S.word(size)))

def reading(+p: S.Policy,t: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,+node: S.Value,+size: Nat,+ord: S.Value,+v: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},p,ord,S.word(0n)),
    S.bind(node,+z => S.choose(spelled(p,z,size),t(v,ord,z),v)),v)

def frame(+p: S.Policy,f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,g: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,
    t: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,+h: H.State,+lo: Cmp,+hi: Cmp,+first: S.Value,+node: S.Value,+size: Nat) -> S.Value:
  S.choose(outside(lo,hi),H.store(f(H.parent(h),S.member(H.parent(h),0n),S.boundary(True{},0n)),H.parent(h)),
    S.bind(first,+ord => S.bind(H.store(g(H.parent(h),S.member(H.parent(h),0n),ord),H.parent(h)),+v => reading(p,t,node,size,ord,v))))

def fetched(+rows: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat) -> S.Value:
  S.widen32(S.within(Nat.is_lt(i,S.rows(rows)),S.word(S.cell(S.row_at(rows,i),k))))

def tables(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(1n,S.table(nodes),S.put(5n,S.table(tokens),S.put(6n,S.view(text),S.put(15n,S.table(canon),S.blank()))))

def model_word(+v: S.Value,+s: S.Value,+x: S.Value) -> S.Value: Model.callee0(s,x)

def model_text(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+v: S.Value,+s: S.Value,+x: S.Value) -> S.Value:
  S.bind(token(tokens,x),+r => H.store(Model.callee1(S.member(v,0n),slice(text,r)),v))

def model_shape(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat) ->
  {Model.fn346660(tables(nodes,tokens,text,canon),H.parent(H.Hash{a,b,c,d,k}),S.word(i)) ==
    frame(S.Exact{},model_word,model_word,+v => +s => +x => model_text(tokens,text,v,s,x),H.Hash{a,b,c,d,k},
      Z.compare(i,0n),Z.compare(i,S.rows(canon)),fetched(canon,i,0n),fetched(nodes,i,3n),S.rows(tokens)) : S.Value}:
  {==}

def base_env(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,+h: S.Value,+i: Nat) -> G.Env:
  G.Bind{2n,S.word(i),G.Bind{1n,h,G.Bind{0n,tables(nodes,tokens,text,canon),G.EmptyEnv{}}}}

def left_word(+code: G.Expr,+env: G.Env,+p: S.Policy,+v: S.Value,+s: S.Value,+x: S.Value) -> S.Value:
  S.seq(s,S.seq(x,G.execute(code,G.Bind{4n,x,G.Bind{3n,s,env}},p)))

def right_word(+code: G.Expr,+env: G.Env,+p: S.Policy,+v: S.Value,+s: S.Value,+x: S.Value) -> S.Value:
  S.seq(s,S.seq(x,G.execute(code,G.Bind{4n,x,G.Bind{3n,s,G.Bind{9n,x,env}}},p)))

def text_env(+env: G.Env,+v: S.Value,+s: S.Value,+x: S.Value,+r: S.Value) -> G.Env:
  G.Bind{11n,r,G.Bind{10n,x,G.Bind{1n,v,G.Bind{9n,s,env}}}}

def source_text(+body: G.Expr,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+env: G.Env,+p: S.Policy,+v: S.Value,+s: S.Value,+x: S.Value) -> S.Value:
  S.bind(token(tokens,x),+r => H.store(S.seq(S.member(v,0n),S.seq(slice(text,r),
    G.execute(body,G.Bind{13n,slice(text,r),G.Bind{12n,S.member(v,0n),text_env(env,v,s,x,r)}},p))),v))

def source_shape(+word: G.Expr,+body: G.Expr,+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,+p: S.Policy) ->
  {G.execute(shell(word,body),base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),p) ==
    frame(p,+v => +s => +x => left_word(word,base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),p,v,s,x),
      +v => +s => +x => right_word(word,base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),p,v,s,x),
      +v => +s => +x => source_text(body,tokens,text,base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),p,v,s,x),
      H.Hash{a,b,c,d,k},Z.compare(i,0n),Z.compare(i,S.rows(canon)),
      fetched(canon,i,0n),fetched(nodes,i,3n),S.rows(tokens)) : S.Value}:
  {==}

# The checked rule also asks for a length without a sign bit wherever
# the bytes are absorbed. Its other steps are the ones of the program.
type Rule is Data:
  Plain{policy: S.Policy}
  Checked{}

def policy(q: Rule) -> S.Policy:
  match q:
    case Plain{p}: p
    case Checked{}: S.Exact{}

def absorbing(q: Rule,+xs: List<&2,Nat>,+s: T.Sponge) -> S.Value:
  match q:
    case Plain{p}: R.whole(1n+S.count(xs),p,xs,s)
    case Checked{}: S.choose(S.bit(Cmp.is_ge(Z.compare(S.count(xs),0n))),R.whole(1n+S.count(xs),S.Exact{},xs,s),S.Fault{})

# What the function does to the hash, for every input. The two bounds
# of a token's text are checked before any byte is read.
def read_part(+q: Rule,+text: List<&2,Nat>,+r: List<&2,Nat>,+h: H.State) -> S.Value:
  S.within(Nat.is_le(K.stop(r),S.count(text)),S.within(Nat.is_le(K.start(r),K.stop(r)),
    H.store(absorbing(q,L.piece(text,r),L.sponge(h)),H.parent(h))))

def found(+q: Rule,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+z: Nat) -> S.Value:
  S.within(Nat.is_lt(z,S.rows(tokens)),read_part(q,text,S.row_at(tokens,z),h))

def looked(+out: S.Value,+size: Nat,+h: H.State,+y: Nat,+inside: Bool,+z: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(y,0n))),S.within(inside,S.choose(present(z,size),out,H.parent(h))),H.parent(h))

def outcome(+q: Rule,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+lo: Cmp,+hi: Cmp,+first: Bool,+y: Nat,
    +inside: Bool,+z: Nat) -> S.Value:
  S.choose(outside(lo,hi),H.parent(H.absorb(h,H.Ones{})),
    S.within(first,looked(found(q,tokens,text,H.absorb(h,H.Cell{y}),z),S.rows(tokens),H.absorb(h,H.Cell{y}),y,inside,z)))

def widened(inside: Bool,+x: Nat,-f: @+v:S.Value -> S.Value) ->
  {S.bind(S.widen32(S.within(inside,S.word(x))),f) == S.within(inside,f(S.word(L.wide(x)))) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def below(p: S.Policy,+y: Nat) -> {S.binary(S.SignedLt{},p,S.word(y),S.word(0n)) == S.bit(Cmp.is_lt(Z.compare(y,0n))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def ranged(p: S.Policy,+z: Nat,+size: Nat) -> {spelled(p,S.word(z),size) == present(z,size) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def held(inside: Bool,-a: S.Value,-b: S.Value,same: Bounds.Truth(inside) -> {a == b : S.Value}) ->
  {S.within(inside,a) == S.within(inside,b) : S.Value}:
  match inside:
    case True{}:
      %Equal.sym(S.Value,a,b,same(Unit{})) : {_ == b : S.Value}
      {==}
    case False{}: {==}

def Finds(-t: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,+h: H.State,+y: Nat,+z: Nat,+inside: Bool,+out: S.Value) -> Type:
  Bounds.Truth(inside) -> {t(H.parent(h),S.word(y),S.word(z)) == out : S.Value}

def chosen(+p: S.Policy,-t: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,+h: H.State,+y: Nat,+z: Nat,+size: Nat,+out: S.Value,
    same: {t(H.parent(h),S.word(y),S.word(z)) == out : S.Value}) ->
  {S.choose(spelled(p,S.word(z),size),t(H.parent(h),S.word(y),S.word(z)),H.parent(h)) ==
    S.choose(present(z,size),out,H.parent(h)) : S.Value}:
  %Equal.sym(S.Value,t(H.parent(h),S.word(y),S.word(z)),out,same) :
    {S.choose(spelled(p,S.word(z),size),_,H.parent(h)) == S.choose(present(z,size),out,H.parent(h)) : S.Value}
  %Equal.sym(S.Value,spelled(p,S.word(z),size),present(z,size),ranged(p,z,size)) :
    {S.choose(_,out,H.parent(h)) == S.choose(present(z,size),out,H.parent(h)) : S.Value}
  {==}

def read_ok(+p: S.Policy,-t: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,+h: H.State,+y: Nat,+inside: Bool,+x: Nat,+size: Nat,+out: S.Value,
    same: Finds(t,h,y,L.wide(x),inside,out)) ->
  {reading(p,t,S.widen32(S.within(inside,S.word(x))),size,S.word(y),H.parent(h)) == looked(out,size,h,y,inside,L.wide(x)) : S.Value}:
  +goal = looked(out,size,h,y,inside,L.wide(x))
  +low = S.binary(S.SignedLt{},p,S.word(y),S.word(0n))
  -a = S.choose(spelled(p,S.word(L.wide(x)),size),t(H.parent(h),S.word(y),S.word(L.wide(x))),H.parent(h))
  +b = S.choose(present(L.wide(x),size),out,H.parent(h))
  %Equal.sym(S.Value,S.bind(S.widen32(S.within(inside,S.word(x))),+z => S.choose(spelled(p,z,size),t(H.parent(h),S.word(y),z),H.parent(h))),
      S.within(inside,a),widened(inside,x,+z => S.choose(spelled(p,z,size),t(H.parent(h),S.word(y),z),H.parent(h)))) :
    {S.choose(low,_,H.parent(h)) == goal : S.Value}
  %Equal.sym(S.Value,S.within(inside,a),S.within(inside,b),held(inside,a,b,u => chosen(p,t,h,y,L.wide(x),size,out,same(u)))) :
    {S.choose(low,_,H.parent(h)) == goal : S.Value}
  %Equal.sym(S.Value,low,S.bit(Cmp.is_lt(Z.compare(y,0n))),below(p,y)) :
    {S.choose(_,S.within(inside,b),H.parent(h)) == goal : S.Value}
  {==}

def turned(-g: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,-r: @+v:S.Value -> S.Value,calls: H.Calls(g),+h: H.State,+y: Nat,+out: S.Value,
    same: {r(H.parent(H.absorb(h,H.Cell{y}))) == out : S.Value}) ->
  {S.bind(H.store(g(H.parent(h),S.member(H.parent(h),0n),S.word(y)),H.parent(h)),r) == out : S.Value}:
  %Equal.sym(S.Value,H.store(g(H.parent(h),S.member(H.parent(h),0n),S.word(y)),H.parent(h)),H.parent(H.absorb(h,H.Cell{y})),
      H.turn(g,calls,h,H.Cell{y})) : {S.bind(_,r) == out : S.Value}
  same

def framed(+q: Rule,+p: S.Policy,-f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,-g: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,
    -t: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,left: H.Calls(f),right: H.Calls(g),
    +tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+lo: Cmp,+hi: Cmp,+first: Bool,+w: Nat,+inside: Bool,+x: Nat,
    same: Finds(t,H.absorb(h,H.Cell{L.wide(w)}),L.wide(w),L.wide(x),inside,found(q,tokens,text,H.absorb(h,H.Cell{L.wide(w)}),L.wide(x)))) ->
  {frame(p,f,g,t,h,lo,hi,S.widen32(S.within(first,S.word(w))),S.widen32(S.within(inside,S.word(x))),S.rows(tokens)) ==
    outcome(q,tokens,text,h,lo,hi,first,L.wide(w),inside,L.wide(x)) : S.Value}:
  +y = L.wide(w)
  +k = H.absorb(h,H.Cell{y})
  +size = S.rows(tokens)
  +node = S.widen32(S.within(inside,S.word(x)))
  +goal = outcome(q,tokens,text,h,lo,hi,first,y,inside,L.wide(x))
  -one = H.store(f(H.parent(h),S.member(H.parent(h),0n),S.boundary(True{},0n)),H.parent(h))
  -a = S.bind(H.store(g(H.parent(h),S.member(H.parent(h),0n),S.word(y)),H.parent(h)),+v => reading(p,t,node,size,S.word(y),v))
  +b = looked(found(q,tokens,text,k,L.wide(x)),size,k,y,inside,L.wide(x))
  %Equal.sym(S.Value,S.bind(S.widen32(S.within(first,S.word(w))),
        +ord => S.bind(H.store(g(H.parent(h),S.member(H.parent(h),0n),ord),H.parent(h)),+v => reading(p,t,node,size,ord,v))),S.within(first,a),
      widened(first,w,+ord => S.bind(H.store(g(H.parent(h),S.member(H.parent(h),0n),ord),H.parent(h)),+v => reading(p,t,node,size,ord,v)))) :
    {S.choose(outside(lo,hi),one,_) == goal : S.Value}
  %Equal.sym(S.Value,a,b,turned(g,+v => reading(p,t,node,size,S.word(y),v),right,h,y,b,
      read_ok(p,t,k,y,inside,x,size,found(q,tokens,text,k,L.wide(x)),same))) :
    {S.choose(outside(lo,hi),one,S.within(first,_)) == goal : S.Value}
  %Equal.sym(S.Value,one,H.parent(H.absorb(h,H.Ones{})),H.turn(f,left,h,H.Ones{})) :
    {S.choose(outside(lo,hi),_,S.within(first,b)) == goal : S.Value}
  {==}

# Both languages take the token first and then its part of the text.
def taken(inside: Bool,+r: S.Atom,-f: @+v:S.Value -> S.Value) ->
  {S.bind(S.within(inside,S.Good{r}),f) == S.within(inside,f(S.Good{r})) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def cutting(hi: Bool,lo: Bool,-c: @+v:S.Value -> S.Value,+part: S.Atom,+h: H.State,+out: S.Value,none: {c(S.Fault{}) == S.Fault{} : S.Value},
    some: Bounds.Truth(hi) -> Bounds.Truth(lo) -> {c(S.Good{part}) == out : S.Value}) ->
  {H.store(c(S.within(hi,S.within(lo,S.Good{part}))),H.parent(h)) == S.within(hi,S.within(lo,H.store(out,H.parent(h)))) : S.Value}:
  match hi lo:
    case True{} True{}:
      %Equal.sym(S.Value,c(S.Good{part}),out,some(Unit{},Unit{})) : {H.store(_,H.parent(h)) == H.store(out,H.parent(h)) : S.Value}
      {==}
    case True{} False{}:
      %Equal.sym(S.Value,c(S.Fault{}),S.Fault{},none) : {H.store(_,H.parent(h)) == S.Fault{} : S.Value}
      {==}
    case False{} _:
      %Equal.sym(S.Value,c(S.Fault{}),S.Fault{},none) : {H.store(_,H.parent(h)) == S.Fault{} : S.Value}
      {==}

def Runs(-c: @+v:S.Value -> S.Value,+q: Rule,+text: List<&2,Nat>,+h: H.State) -> Type:
  @+xs:List<&2,Nat> -> @+lo:Nat -> @+ok:V.Cut(lo,xs,text) -> {c(V.part(lo,xs,text)) == absorbing(q,xs,L.sponge(h)) : S.Value}

def counted(+text: List<&2,Nat>,+r: List<&2,Nat>,hi: Bounds.Truth(Nat.is_le(K.stop(r),S.count(text))),
    lo: Bounds.Truth(Nat.is_le(K.start(r),K.stop(r)))) ->
  {S.count(L.piece(text,r)) == Nat.sub(K.stop(r),K.start(r)) : Nat}:
  V.sized(K.start(r),Nat.sub(K.stop(r),K.start(r)),text,KW.fit(K.start(r),K.stop(r),S.count(text),(lo,hi)))

def pieced(-c: @+v:S.Value -> S.Value,+q: Rule,+text: List<&2,Nat>,+r: List<&2,Nat>,+h: H.State,
    +size: {S.count(L.piece(text,r)) == Nat.sub(K.stop(r),K.start(r)) : Nat},run: Runs(c,q,text,h)) ->
  {c(S.Good{S.View{K.start(r),Nat.sub(K.stop(r),K.start(r)),text}}) == absorbing(q,L.piece(text,r),L.sponge(h)) : S.Value}:
  %size : {c(S.Good{S.View{K.start(r),_,text}}) == absorbing(q,L.piece(text,r),L.sponge(h)) : S.Value}
  run(L.piece(text,r),K.start(r),V.whole(Nat.sub(K.stop(r),K.start(r)),K.start(r),text,size))

def part_read(-c: @+v:S.Value -> S.Value,+q: Rule,+text: List<&2,Nat>,+r: List<&2,Nat>,+h: H.State,
    none: {c(S.Fault{}) == S.Fault{} : S.Value},run: Runs(c,q,text,h)) ->
  {H.store(c(slice(text,S.Good{S.Row{r}})),H.parent(h)) == read_part(q,text,r,h) : S.Value}:
  cutting(Nat.is_le(K.stop(r),S.count(text)),Nat.is_le(K.start(r),K.stop(r)),c,
    S.View{K.start(r),Nat.sub(K.stop(r),K.start(r)),text},h,absorbing(q,L.piece(text,r),L.sponge(h)),none,
    hi => lo => pieced(c,q,text,r,h,counted(text,r,hi,lo),run))

def token_read(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+z: Nat,-c: @+r:S.Value -> @+v:S.Value -> S.Value,+q: Rule,+h: H.State,
    none: {c(S.Good{S.Row{S.row_at(tokens,z)}},S.Fault{}) == S.Fault{} : S.Value},
    run: Runs(+v => c(S.Good{S.Row{S.row_at(tokens,z)}},v),q,text,h)) ->
  {S.bind(token(tokens,S.word(z)),+r => H.store(c(r,slice(text,r)),H.parent(h))) == found(q,tokens,text,h,z) : S.Value}:
  +inside = Nat.is_lt(z,S.rows(tokens))
  +r = S.row_at(tokens,z)
  %part_read(+v => c(S.Good{S.Row{r}},v),q,text,r,h,none,run) :
    {S.bind(token(tokens,S.word(z)),+r => H.store(c(r,slice(text,r)),H.parent(h))) == S.within(inside,_) : S.Value}
  taken(inside,S.Row{r},+r => H.store(c(r,slice(text,r)),H.parent(h)))

def model_words() -> H.Calls(model_word):
  +v => h => +t => H.called(h,t)

def model_runs(+text: List<&2,Nat>,+h: H.State,+xs: List<&2,Nat>,+lo: Nat,+ok: V.Cut(lo,xs,text)) ->
  {Model.callee1(S.member(H.parent(h),0n),V.part(lo,xs,text)) == R.whole(1n+S.count(xs),S.Exact{},xs,L.sponge(h)) : S.Value}:
  match h:
    case H.Hash{+a,+b,+c,+d,+k}: M.absorbs(T.Lanes{a,b,c,d,k},xs,lo,text,ok)

def model_reads(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+y: Nat,+z: Nat) ->
  {model_text(tokens,text,H.parent(h),S.word(y),S.word(z)) == found(Plain{S.Exact{}},tokens,text,h,z) : S.Value}:
  token_read(tokens,text,z,+r => +v => Model.callee1(S.member(H.parent(h),0n),v),Plain{S.Exact{}},h,{==},
    +xs => +lo => +ok => model_runs(text,h,xs,lo,ok))

def result(+q: Rule,+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +h: H.State,+i: Nat) -> S.Value:
  outcome(q,tokens,text,h,Z.compare(i,0n),Z.compare(i,S.rows(canon)),Nat.is_lt(i,S.rows(canon)),L.wide(S.cell(S.row_at(canon,i),0n)),
    Nat.is_lt(i,S.rows(nodes)),L.wide(S.cell(S.row_at(nodes,i),3n)))

def modelled(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat) ->
  {Model.fn346660(tables(nodes,tokens,text,canon),H.parent(H.Hash{a,b,c,d,k}),S.word(i)) ==
    result(Plain{S.Exact{}},nodes,tokens,text,canon,H.Hash{a,b,c,d,k},i) : S.Value}:
  +h : H.State = H.Hash{a,b,c,d,k}
  +w = S.cell(S.row_at(canon,i),0n)
  +x = S.cell(S.row_at(nodes,i),3n)
  %Equal.sym(S.Value,Model.fn346660(tables(nodes,tokens,text,canon),H.parent(H.Hash{a,b,c,d,k}),S.word(i)),
      frame(S.Exact{},model_word,model_word,+v => +s => +x => model_text(tokens,text,v,s,x),h,Z.compare(i,0n),Z.compare(i,S.rows(canon)),
        fetched(canon,i,0n),fetched(nodes,i,3n),S.rows(tokens)),model_shape(nodes,tokens,text,canon,a,b,c,d,k,i)) :
    {_ == result(Plain{S.Exact{}},nodes,tokens,text,canon,h,i) : S.Value}
  framed(Plain{S.Exact{}},S.Exact{},model_word,model_word,+v => +s => +x => model_text(tokens,text,v,s,x),model_words(),model_words(),tokens,text,h,
    Z.compare(i,0n),Z.compare(i,S.rows(canon)),Nat.is_lt(i,S.rows(canon)),w,Nat.is_lt(i,S.rows(nodes)),x,
    u => model_reads(tokens,text,H.absorb(h,H.Cell{L.wide(w)}),L.wide(w),L.wide(x)))

# The captured word, in any environment that its caller has.
def word_runs(h: H.State,+t: H.Item,+env: G.Env,+p: S.Policy) ->
  {G.execute(Q.body1(),G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},env}},p) == S.Good{H.atom(H.absorb(h,t))} : S.Value}:
  +h = h
  +input : G.Env = G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},env}}
  %named() : {G.execute(_,input,p) == S.Good{H.atom(H.absorb(h,t))} : S.Value}
  H.absorbed(h,t,env,p,Q.body2(),+a => +b => +c => +d => +k => +scope => rounded(a,b,c,d,U.words(k),scope,p))

def word_entered(h: H.State,t: H.Item,+env: G.Env,+p: S.Policy,+code: G.Expr,
    run: @h:H.State -> @+t:H.Item -> {G.execute(code,G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},env}},p) == S.Good{H.atom(H.absorb(h,t))} : S.Value}) ->
  {S.seq(S.Good{H.atom(h)},S.seq(H.value(t),G.execute(code,G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},env}},p))) ==
    S.Good{H.atom(H.absorb(h,t))} : S.Value}:
  match t:
    case H.Marker{+bits}: run(h,H.Marker{bits})
    case H.Ones{}: run(h,H.Ones{})
    case H.Cell{+x}: run(h,H.Cell{x})

# The loops are sized by the same part of the text that the call gets.
def text_body(q: Rule,+code: G.Expr,+part: S.Value) -> G.Expr:
  match q:
    case Plain{p}: text_code(code,loops(part))
    case Checked{}: G.If{ge(G.Length{G.Name{13n}},G.Integer{0n}),text_code(code,loops(part)),G.Abort{}}

def opened_call(+body: G.Expr,+p: S.Policy,+env: G.Env,+v: S.Value,+s: S.Value,+x: S.Value,+r: S.Value,+part: S.Value) -> S.Value:
  S.seq(S.member(v,0n),S.seq(part,G.execute(body,G.Bind{13n,part,G.Bind{12n,S.member(v,0n),text_env(env,v,s,x,r)}},p)))

def text_call(+q: Rule,+code: G.Expr,+env: G.Env,+v: S.Value,+s: S.Value,+x: S.Value,+r: S.Value,+part: S.Value) -> S.Value:
  opened_call(text_body(q,code,part),policy(q),env,v,s,x,r,part)

# A body that is still a variable stops the run right after the call opens.
def call_opens(+body: G.Expr,+p: S.Policy,+env: G.Env,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+s: S.Value,+x: S.Value,+r: S.Value,
    +xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>) ->
  {opened_call(body,p,env,H.parent(H.Hash{a,b,c,d,k}),s,x,r,V.part(lo,xs,text)) == G.execute(body,inside_env(text_env(env,H.parent(H.Hash{a,b,c,d,k}),s,x,r),T.Lanes{a,b,c,d,k},xs,lo,text),p) : S.Value}:
  {==}

def guard_opens(+body: G.Expr,+env: G.Env,+s: T.Sponge,+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>) ->
  {G.execute(G.If{ge(G.Length{G.Name{13n}},G.Integer{0n}),body,G.Abort{}},inside_env(env,s,xs,lo,text),S.Exact{}) ==
    S.choose(S.bit(Cmp.is_ge(Z.compare(S.count(xs),0n))),G.execute(body,inside_env(env,s,xs,lo,text),S.Exact{}),S.Fault{}) : S.Value}:
  {==}

# The result of a call, from the result of its body.
def call_gives(+q: Rule,+env: G.Env,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+s: S.Value,+x: S.Value,+r: S.Value,
    +xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>,+body: G.Expr,+p: S.Policy,+out: S.Value,
    code: {body == text_body(q,Q.body1(),V.part(lo,xs,text)) : G.Expr},same: {p == policy(q) : S.Policy},ok: {G.execute(body,inside_env(text_env(env,H.parent(H.Hash{a,b,c,d,k}),s,x,r),T.Lanes{a,b,c,d,k},xs,lo,text),p) == out : S.Value}) ->
  {text_call(q,Q.body1(),env,H.parent(H.Hash{a,b,c,d,k}),s,x,r,V.part(lo,xs,text)) == out : S.Value}:
  %code : {opened_call(_,policy(q),env,H.parent(H.Hash{a,b,c,d,k}),s,x,r,V.part(lo,xs,text)) == out : S.Value}
  %same : {opened_call(body,_,env,H.parent(H.Hash{a,b,c,d,k}),s,x,r,V.part(lo,xs,text)) == out : S.Value}
  %Equal.sym(S.Value,opened_call(body,p,env,H.parent(H.Hash{a,b,c,d,k}),s,x,r,V.part(lo,xs,text)),G.execute(body,inside_env(text_env(env,H.parent(H.Hash{a,b,c,d,k}),s,x,r),T.Lanes{a,b,c,d,k},xs,lo,text),p),call_opens(body,p,env,a,b,c,d,k,s,x,r,xs,lo,text)) :
    {_ == out : S.Value}
  ok

def guarded_run(+env: G.Env,+s: T.Sponge,+xs: List<&2,Nat>,+lo: Nat,+text: List<&2,Nat>,+body: G.Expr,+out: S.Value,
    ok: {G.execute(body,inside_env(env,s,xs,lo,text),S.Exact{}) == out : S.Value}) ->
  {G.execute(G.If{ge(G.Length{G.Name{13n}},G.Integer{0n}),body,G.Abort{}},inside_env(env,s,xs,lo,text),S.Exact{}) ==
    S.choose(S.bit(Cmp.is_ge(Z.compare(S.count(xs),0n))),out,S.Fault{}) : S.Value}:
  +go = G.execute(G.If{ge(G.Length{G.Name{13n}},G.Integer{0n}),body,G.Abort{}},inside_env(env,s,xs,lo,text),S.Exact{})
  %ok : {go == S.choose(S.bit(Cmp.is_ge(Z.compare(S.count(xs),0n))),_,S.Fault{}) : S.Value}
  guard_opens(body,env,s,xs,lo,text)

def text_runs(+text: List<&2,Nat>,+env: G.Env,+q: Rule,+h: H.State,+s: S.Value,+x: S.Value,+r: S.Value,
    +xs: List<&2,Nat>,+lo: Nat,+ok: V.Cut(lo,xs,text)) ->
  {text_call(q,Q.body1(),env,H.parent(h),s,x,r,V.part(lo,xs,text)) == absorbing(q,xs,L.sponge(h)) : S.Value}:
  match q h:
    case Plain{+p} H.Hash{+a,+b,+c,+d,+k}:
      call_gives(Plain{p},env,a,b,c,d,k,s,x,r,xs,lo,text,text_code(Q.body1(),loops(V.part(lo,xs,text))),p,R.whole(1n+S.count(xs),p,xs,T.Lanes{a,b,c,d,k}),{==},{==},
        text_run(text_env(env,H.parent(H.Hash{a,b,c,d,k}),s,x,r),T.Lanes{a,b,c,d,k},xs,lo,text,p,ok))
    case Checked{} H.Hash{+a,+b,+c,+d,+k}:
      +scope = text_env(env,H.parent(H.Hash{a,b,c,d,k}),s,x,r)
      +code = text_code(Q.body1(),loops(V.part(lo,xs,text)))
      +out = R.whole(1n+S.count(xs),S.Exact{},xs,T.Lanes{a,b,c,d,k})
      call_gives(Checked{},env,a,b,c,d,k,s,x,r,xs,lo,text,G.If{ge(G.Length{G.Name{13n}},G.Integer{0n}),code,G.Abort{}},S.Exact{},
        S.choose(S.bit(Cmp.is_ge(Z.compare(S.count(xs),0n))),out,S.Fault{}),{==},{==},
        guarded_run(scope,T.Lanes{a,b,c,d,k},xs,lo,text,code,out,text_run(scope,T.Lanes{a,b,c,d,k},xs,lo,text,S.Exact{},ok)))

def unread(+text: List<&2,Nat>,+env: G.Env,+q: Rule,+h: H.State,+s: S.Value,+x: S.Value,+r: S.Atom) ->
  {text_call(q,Q.body1(),env,H.parent(h),s,x,S.Good{r},S.Fault{}) == S.Fault{} : S.Value}:
  {==}

def source_reads(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+env: G.Env,+q: Rule,+h: H.State,+y: Nat,+z: Nat,+node: S.Value,
    same: {node == S.word(z) : S.Value}) ->
  {source_text(text_body(q,Q.body1(),slice(text,token(tokens,node))),tokens,text,env,policy(q),H.parent(h),S.word(y),S.word(z)) ==
    found(q,tokens,text,h,z) : S.Value}:
  %Equal.sym(S.Value,node,S.word(z),same) :
    {source_text(text_body(q,Q.body1(),slice(text,token(tokens,_))),tokens,text,env,policy(q),H.parent(h),S.word(y),S.word(z)) ==
      found(q,tokens,text,h,z) : S.Value}
  token_read(tokens,text,z,+r => +v => text_call(q,Q.body1(),env,H.parent(h),S.word(y),S.word(z),r,v),q,h,unread(text,env,q,h,S.word(y),S.word(z),S.Row{S.row_at(tokens,z)}),
    +xs => +lo => +ok => text_runs(text,env,q,h,S.word(y),S.word(z),S.Good{S.Row{S.row_at(tokens,z)}},xs,lo,ok))

def inside_node(inside: Bool,+x: Nat,ok: Bounds.Truth(inside)) -> {S.widen32(S.within(inside,S.word(x))) == S.word(L.wide(x)) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}:
      match ok:

def fetch_open(+rows: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat) ->
  {fetched(rows,i,k) == S.widen32(S.within(Nat.is_lt(i,S.rows(rows)),S.word(S.cell(S.row_at(rows,i),k)))) : S.Value}:
  {==}

def entry_is(+nodes: List<&2,List<&2,Nat>>,+i: Nat) -> {fetched(nodes,i,3n) == entry(nodes,i) : S.Value}:
  {==}

def result_open(+q: Rule,+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +h: H.State,+i: Nat) ->
  {outcome(q,tokens,text,h,Z.compare(i,0n),Z.compare(i,S.rows(canon)),Nat.is_lt(i,S.rows(canon)),L.wide(S.cell(S.row_at(canon,i),0n)),
    Nat.is_lt(i,S.rows(nodes)),L.wide(S.cell(S.row_at(nodes,i),3n))) == result(q,nodes,tokens,text,canon,h,i) : S.Value}:
  {==}

def frame_over(+q: Rule,+p: S.Policy,+word: G.Expr,+body: G.Expr,+env: G.Env,
    left: @h:H.State -> @+t:H.Item -> {G.execute(word,G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},env}},p) == S.Good{H.atom(H.absorb(h,t))} : S.Value},
    right: @+u:H.Item -> @h:H.State -> @+t:H.Item -> {G.execute(word,G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},G.Bind{9n,H.value(u),env}}},p) == S.Good{H.atom(H.absorb(h,t))} : S.Value},
    +tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+lo: Cmp,+hi: Cmp,+first: Bool,+w: Nat,+inside: Bool,+x: Nat,
    same: @u:Bounds.Truth(inside) -> {source_text(body,tokens,text,env,p,H.parent(H.absorb(h,H.Cell{L.wide(w)})),S.word(L.wide(w)),S.word(L.wide(x))) ==
      found(q,tokens,text,H.absorb(h,H.Cell{L.wide(w)}),L.wide(x)) : S.Value}) ->
  {frame(p,+v => +s => +x => left_word(word,env,p,v,s,x),+v => +s => +x => right_word(word,env,p,v,s,x),
      +v => +s => +x => source_text(body,tokens,text,env,p,v,s,x),h,lo,hi,S.widen32(S.within(first,S.word(w))),S.widen32(S.within(inside,S.word(x))),S.rows(tokens)) ==
    outcome(q,tokens,text,h,lo,hi,first,L.wide(w),inside,L.wide(x)) : S.Value}:
  framed(q,p,+v => +s => +x => left_word(word,env,p,v,s,x),+v => +s => +x => right_word(word,env,p,v,s,x),
    +v => +s => +x => source_text(body,tokens,text,env,p,v,s,x),
    +v => h => +t => word_entered(h,t,env,p,word,left),
    +v => h => +t => word_entered(h,t,G.Bind{9n,H.value(t),env},p,word,right(t)),
    tokens,text,h,lo,hi,first,w,inside,x,same)

def frame_read(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,+q: Rule) ->
  {frame(policy(q),+v => +s => +x => left_word(Q.body1(),base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),policy(q),v,s,x),+v => +s => +x => right_word(Q.body1(),base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),policy(q),v,s,x),
        +v => +s => +x => source_text(text_body(q,Q.body1(),slice(text,token(tokens,fetched(nodes,i,3n)))),tokens,text,base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),policy(q),v,s,x),H.Hash{a,b,c,d,k},Z.compare(i,0n),Z.compare(i,S.rows(canon)),S.widen32(S.within(Nat.is_lt(i,S.rows(canon)),S.word(S.cell(S.row_at(canon,i),0n)))),S.widen32(S.within(Nat.is_lt(i,S.rows(nodes)),S.word(S.cell(S.row_at(nodes,i),3n)))),S.rows(tokens)) ==
    outcome(q,tokens,text,H.Hash{a,b,c,d,k},Z.compare(i,0n),Z.compare(i,S.rows(canon)),Nat.is_lt(i,S.rows(canon)),L.wide(S.cell(S.row_at(canon,i),0n)),Nat.is_lt(i,S.rows(nodes)),L.wide(S.cell(S.row_at(nodes,i),3n))) : S.Value}:
  frame_over(q,policy(q),Q.body1(),text_body(q,Q.body1(),slice(text,token(tokens,fetched(nodes,i,3n)))),base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),
    h => +t => word_runs(h,t,base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),policy(q)),
    +u => h => +t => word_runs(h,t,G.Bind{9n,H.value(u),base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i)},policy(q)),tokens,text,H.Hash{a,b,c,d,k},
    Z.compare(i,0n),Z.compare(i,S.rows(canon)),Nat.is_lt(i,S.rows(canon)),S.cell(S.row_at(canon,i),0n),Nat.is_lt(i,S.rows(nodes)),S.cell(S.row_at(nodes,i),3n),
    u => source_reads(tokens,text,base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),q,H.absorb(H.Hash{a,b,c,d,k},H.Cell{L.wide(S.cell(S.row_at(canon,i),0n))}),L.wide(S.cell(S.row_at(canon,i),0n)),L.wide(S.cell(S.row_at(nodes,i),3n)),fetched(nodes,i,3n),inside_node(Nat.is_lt(i,S.rows(nodes)),S.cell(S.row_at(nodes,i),3n),u)))

def sourced(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,+q: Rule) ->
  {G.execute(shell(Q.body1(),text_body(q,Q.body1(),slice(text,token(tokens,entry(nodes,i))))),
      base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),i),policy(q)) ==
    result(q,nodes,tokens,text,canon,H.Hash{a,b,c,d,k},i) : S.Value}:
  +p = policy(q)
  +h : H.State = H.Hash{a,b,c,d,k}
  +w = S.cell(S.row_at(canon,i),0n)
  +x = S.cell(S.row_at(nodes,i),3n)
  +env = base_env(nodes,tokens,text,canon,H.parent(h),i)
  +node = fetched(nodes,i,3n)
  +body = text_body(q,Q.body1(),slice(text,token(tokens,node)))
  +out = outcome(q,tokens,text,h,Z.compare(i,0n),Z.compare(i,S.rows(canon)),Nat.is_lt(i,S.rows(canon)),L.wide(w),Nat.is_lt(i,S.rows(nodes)),L.wide(x))
  %entry_is(nodes,i) :
    {G.execute(shell(Q.body1(),text_body(q,Q.body1(),slice(text,token(tokens,_)))),env,p) == result(q,nodes,tokens,text,canon,h,i) : S.Value}
  %result_open(q,nodes,tokens,text,canon,h,i) : {G.execute(shell(Q.body1(),body),env,p) == _ : S.Value}
  %Equal.sym(S.Value,G.execute(shell(Q.body1(),body),env,p),
      frame(p,+v => +s => +x => left_word(Q.body1(),env,p,v,s,x),+v => +s => +x => right_word(Q.body1(),env,p,v,s,x),
        +v => +s => +x => source_text(body,tokens,text,env,p,v,s,x),h,Z.compare(i,0n),Z.compare(i,S.rows(canon)),fetched(canon,i,0n),node,S.rows(tokens)),source_shape(Q.body1(),body,nodes,tokens,text,canon,a,b,c,d,k,i,p)) :
    {_ == out : S.Value}
  %Equal.sym(S.Value,fetched(canon,i,0n),S.widen32(S.within(Nat.is_lt(i,S.rows(canon)),S.word(w))),fetch_open(canon,i,0n)) :
    {frame(p,+v => +s => +x => left_word(Q.body1(),env,p,v,s,x),+v => +s => +x => right_word(Q.body1(),env,p,v,s,x),
        +v => +s => +x => source_text(body,tokens,text,env,p,v,s,x),h,Z.compare(i,0n),Z.compare(i,S.rows(canon)),_,node,S.rows(tokens)) == out : S.Value}
  %Equal.sym(S.Value,node,S.widen32(S.within(Nat.is_lt(i,S.rows(nodes)),S.word(x))),fetch_open(nodes,i,3n)) :
    {frame(p,+v => +s => +x => left_word(Q.body1(),env,p,v,s,x),+v => +s => +x => right_word(Q.body1(),env,p,v,s,x),
        +v => +s => +x => source_text(body,tokens,text,env,p,v,s,x),h,Z.compare(i,0n),Z.compare(i,S.rows(canon)),S.widen32(S.within(Nat.is_lt(i,S.rows(canon)),S.word(w))),_,S.rows(tokens)) == out : S.Value}
  frame_read(nodes,tokens,text,canon,a,b,c,d,k,i,q)

# The loops of the byte hash depend on the environment only through the
# text that slot 13 holds, so they are sized one binding at a time.
def word_loop() -> G.Expr: branch(block_loop(),True{})
def held_at(+env: G.Env,+v: S.Value) -> Data: {G.lookup(env,13n) == v : S.Value}

def tail_plain(+env: G.Env) -> {Size.size(tail_loop(),env) == tail_loop() : G.Expr}: {==}
def word_plain(+env: G.Env) -> {Size.size(word_loop(),env) == word_loop() : G.Expr}: {==}

def few2() -> G.Expr: G.Across{13n,tail_loop()}
def few2_sized(+v: S.Value) -> G.Expr: G.Expanded{G.descend(S.visits(v),0n,tail_loop())}
def few1() -> G.Expr: G.Let{23n,G.Integer{0n},few2()}
def few1_sized(+v: S.Value) -> G.Expr: G.Let{23n,G.Integer{0n},few2_sized(v)}
def few0() -> G.Expr: G.Let{22n,G.Integer{0n},few1()}
def few0_sized(+v: S.Value) -> G.Expr: G.Let{22n,G.Integer{0n},few1_sized(v)}
def few2_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(few2(),env) == few2_sized(v) : G.Expr}:
  Size.across(13n,tail_loop(),env,v,tail_loop(),held,tail_plain(env))
def few1_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(few1(),env) == few1_sized(v) : G.Expr}:
  Size.bound(23n,G.Integer{0n},few2(),env,few2_sized(v),{==},{==},few2_ok(G.extend_scope(23n,G.Integer{0n},env),v,held))
def few0_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(few0(),env) == few0_sized(v) : G.Expr}:
  Size.bound(22n,G.Integer{0n},few1(),env,few1_sized(v),{==},{==},few1_ok(G.extend_scope(22n,G.Integer{0n},env),v,held))
def after5() -> G.Expr: G.If{G.Binary{S.SignedLt{},G.Name{19n},G.Length{G.Name{13n}}},few0(),G.Name{12n}}
def after5_sized(+v: S.Value) -> G.Expr: G.If{G.Binary{S.SignedLt{},G.Name{19n},G.Length{G.Name{13n}}},few0_sized(v),G.Name{12n}}
def after4() -> G.Expr: G.Let{12n,G.Update{12n,4n,G.Name{18n}},after5()}
def after4_sized(+v: S.Value) -> G.Expr: G.Let{12n,G.Update{12n,4n,G.Name{18n}},after5_sized(v)}
def after3() -> G.Expr: G.Let{12n,G.Update{12n,3n,G.Name{17n}},after4()}
def after3_sized(+v: S.Value) -> G.Expr: G.Let{12n,G.Update{12n,3n,G.Name{17n}},after4_sized(v)}
def after2() -> G.Expr: G.Let{12n,G.Update{12n,2n,G.Name{16n}},after3()}
def after2_sized(+v: S.Value) -> G.Expr: G.Let{12n,G.Update{12n,2n,G.Name{16n}},after3_sized(v)}
def after1() -> G.Expr: G.Let{12n,G.Update{12n,1n,G.Name{15n}},after2()}
def after1_sized(+v: S.Value) -> G.Expr: G.Let{12n,G.Update{12n,1n,G.Name{15n}},after2_sized(v)}
def after0() -> G.Expr: G.Let{12n,G.Update{12n,0n,G.Name{14n}},after1()}
def after0_sized(+v: S.Value) -> G.Expr: G.Let{12n,G.Update{12n,0n,G.Name{14n}},after1_sized(v)}
def after5_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(after5(),env) == after5_sized(v) : G.Expr}:
  Size.tested(G.Binary{S.SignedLt{},G.Name{19n},G.Length{G.Name{13n}}},few0(),G.Name{12n},env,few0_sized(v),G.Name{12n},{==},few0_ok(env,v,held),{==})
def after4_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(after4(),env) == after4_sized(v) : G.Expr}:
  Size.bound(12n,G.Update{12n,4n,G.Name{18n}},after5(),env,after5_sized(v),{==},{==},after5_ok(G.extend_scope(12n,G.Update{12n,4n,G.Name{18n}},env),v,held))
def after3_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(after3(),env) == after3_sized(v) : G.Expr}:
  Size.bound(12n,G.Update{12n,3n,G.Name{17n}},after4(),env,after4_sized(v),{==},{==},after4_ok(G.extend_scope(12n,G.Update{12n,3n,G.Name{17n}},env),v,held))
def after2_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(after2(),env) == after2_sized(v) : G.Expr}:
  Size.bound(12n,G.Update{12n,2n,G.Name{16n}},after3(),env,after3_sized(v),{==},{==},after3_ok(G.extend_scope(12n,G.Update{12n,2n,G.Name{16n}},env),v,held))
def after1_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(after1(),env) == after1_sized(v) : G.Expr}:
  Size.bound(12n,G.Update{12n,1n,G.Name{15n}},after2(),env,after2_sized(v),{==},{==},after2_ok(G.extend_scope(12n,G.Update{12n,1n,G.Name{15n}},env),v,held))
def after0_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(after0(),env) == after0_sized(v) : G.Expr}:
  Size.bound(12n,G.Update{12n,0n,G.Name{14n}},after1(),env,after1_sized(v),{==},{==},after1_ok(G.extend_scope(12n,G.Update{12n,0n,G.Name{14n}},env),v,held))

def round() -> G.Expr: G.If{G.Binary{S.SignedLe{},G.Name{19n},G.Name{20n}},word_loop(),after0()}
def round_sized(+v: S.Value) -> G.Expr: G.If{G.Binary{S.SignedLe{},G.Name{19n},G.Name{20n}},word_loop(),after0_sized(v)}
def round_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(round(),env) == round_sized(v) : G.Expr}:
  Size.tested(G.Binary{S.SignedLe{},G.Name{19n},G.Name{20n}},word_loop(),after0(),env,word_loop(),after0_sized(v),{==},word_plain(env),after0_ok(env,v,held))

def start8() -> G.Expr: G.Across{13n,round()}
def start8_sized(+v: S.Value) -> G.Expr: G.Expanded{G.descend(S.visits(v),0n,round_sized(v))}
def start7() -> G.Expr: G.Let{20n,G.Compute{S.Minus{},False{},G.Length{G.Name{13n}},G.Integer{8n}},start8()}
def start7_sized(+v: S.Value) -> G.Expr: G.Let{20n,G.Compute{S.Minus{},False{},G.Length{G.Name{13n}},G.Integer{8n}},start8_sized(v)}
def start6() -> G.Expr: G.Let{19n,G.Integer{0n},start7()}
def start6_sized(+v: S.Value) -> G.Expr: G.Let{19n,G.Integer{0n},start7_sized(v)}
def start5() -> G.Expr: G.Let{18n,G.Member{12n,4n},start6()}
def start5_sized(+v: S.Value) -> G.Expr: G.Let{18n,G.Member{12n,4n},start6_sized(v)}
def start4() -> G.Expr: G.Let{17n,G.Member{12n,3n},start5()}
def start4_sized(+v: S.Value) -> G.Expr: G.Let{17n,G.Member{12n,3n},start5_sized(v)}
def start3() -> G.Expr: G.Let{16n,G.Member{12n,2n},start4()}
def start3_sized(+v: S.Value) -> G.Expr: G.Let{16n,G.Member{12n,2n},start4_sized(v)}
def start2() -> G.Expr: G.Let{15n,G.Member{12n,1n},start3()}
def start2_sized(+v: S.Value) -> G.Expr: G.Let{15n,G.Member{12n,1n},start3_sized(v)}
def start1() -> G.Expr: G.Let{14n,G.Member{12n,0n},start2()}
def start1_sized(+v: S.Value) -> G.Expr: G.Let{14n,G.Member{12n,0n},start2_sized(v)}
def start0() -> G.Expr: G.Let{12n,G.Call{1n,G.Let{3n,G.Name{12n},G.Let{4n,G.Length{G.Name{13n}},Q.body1()}}},start1()}
def start0_sized(+v: S.Value) -> G.Expr: G.Let{12n,G.Call{1n,G.Let{3n,G.Name{12n},G.Let{4n,G.Length{G.Name{13n}},Q.body1()}}},start1_sized(v)}
def start8_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start8(),env) == start8_sized(v) : G.Expr}:
  Size.across(13n,round(),env,v,round_sized(v),held,round_ok(env,v,held))
def start7_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start7(),env) == start7_sized(v) : G.Expr}:
  Size.bound(20n,G.Compute{S.Minus{},False{},G.Length{G.Name{13n}},G.Integer{8n}},start8(),env,start8_sized(v),{==},{==},start8_ok(G.extend_scope(20n,G.Compute{S.Minus{},False{},G.Length{G.Name{13n}},G.Integer{8n}},env),v,held))
def start6_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start6(),env) == start6_sized(v) : G.Expr}:
  Size.bound(19n,G.Integer{0n},start7(),env,start7_sized(v),{==},{==},start7_ok(G.extend_scope(19n,G.Integer{0n},env),v,held))
def start5_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start5(),env) == start5_sized(v) : G.Expr}:
  Size.bound(18n,G.Member{12n,4n},start6(),env,start6_sized(v),{==},{==},start6_ok(G.extend_scope(18n,G.Member{12n,4n},env),v,held))
def start4_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start4(),env) == start4_sized(v) : G.Expr}:
  Size.bound(17n,G.Member{12n,3n},start5(),env,start5_sized(v),{==},{==},start5_ok(G.extend_scope(17n,G.Member{12n,3n},env),v,held))
def start3_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start3(),env) == start3_sized(v) : G.Expr}:
  Size.bound(16n,G.Member{12n,2n},start4(),env,start4_sized(v),{==},{==},start4_ok(G.extend_scope(16n,G.Member{12n,2n},env),v,held))
def start2_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start2(),env) == start2_sized(v) : G.Expr}:
  Size.bound(15n,G.Member{12n,1n},start3(),env,start3_sized(v),{==},{==},start3_ok(G.extend_scope(15n,G.Member{12n,1n},env),v,held))
def start1_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start1(),env) == start1_sized(v) : G.Expr}:
  Size.bound(14n,G.Member{12n,0n},start2(),env,start2_sized(v),{==},{==},start2_ok(G.extend_scope(14n,G.Member{12n,0n},env),v,held))
def start0_ok(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(start0(),env) == start0_sized(v) : G.Expr}:
  Size.bound(12n,G.Call{1n,G.Let{3n,G.Name{12n},G.Let{4n,G.Length{G.Name{13n}},Q.body1()}}},start1(),env,start1_sized(v),{==},{==},start1_ok(G.extend_scope(12n,G.Call{1n,G.Let{3n,G.Name{12n},G.Let{4n,G.Length{G.Name{13n}},Q.body1()}}},env),v,held))

def captured() -> {G.Block{start0()} == Q.body4() : G.Expr}: {==}
def captured_round() -> {round() == block_loop() : G.Expr}: {==}

def loops_are(+v: S.Value) -> {loops(v) == G.descend(S.visits(v),0n,round_sized(v)) : G.Expr}:
  %round_ok(G.Bind{13n,v,G.EmptyEnv{}},v,{==}) : {loops(v) == G.descend(S.visits(v),0n,_) : G.Expr}
  %Equal.sym(G.Expr,round(),block_loop(),captured_round()) : {loops(v) == G.descend(S.visits(v),0n,Size.size(_,G.Bind{13n,v,G.EmptyEnv{}})) : G.Expr}
  {==}

def text_sized(+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(Q.body4(),env) == text_code(Q.body1(),loops(v)) : G.Expr}:
  %Equal.sym(G.Expr,loops(v),G.descend(S.visits(v),0n,round_sized(v)),loops_are(v)) : {Size.size(Q.body4(),env) == text_code(Q.body1(),_) : G.Expr}
  %captured() : {Size.size(_,env) == text_code(Q.body1(),G.descend(S.visits(v),0n,round_sized(v))) : G.Expr}
  Size.blocked(start0(),env,start0_sized(v),start0_ok(env,v,held))

# The callee as captured, and with its own condition in front.
def called(q: Rule) -> G.Expr:
  match q:
    case Plain{p}: Q.body4()
    case Checked{}: G.If{ge(G.Length{G.Name{13n}},G.Integer{0n}),Q.body4(),G.Abort{}}

def called_loops(q: Rule) -> {G.needs_expansion(called(q),False{}) == True{} : Bool}:
  match q:
    case Plain{p}: {==}
    case Checked{}: {==}

def called_sized(q: Rule,+env: G.Env,+v: S.Value,+held: held_at(env,v)) -> {Size.size(called(q),env) == text_body(q,Q.body1(),v) : G.Expr}:
  match q:
    case Plain{p}: text_sized(env,v,held)
    case Checked{}:
      Size.tested(ge(G.Length{G.Name{13n}},G.Integer{0n}),Q.body4(),G.Abort{},env,text_code(Q.body1(),loops(v)),G.Abort{},
        {==},text_sized(env,v,held),{==})

# The rest of the caller, around any callee. Every scope is written out,
# so that the kernel compares terms without opening them.
def part_value(+env: G.Env) -> S.Value: G.sizing(G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))

def also(+x: Bool,ok: {x == True{} : Bool}) -> {Bool.or(x,False{}) == True{} : Bool}:
  %Equal.sym(Bool,x,True{},ok) : {Bool.or(_,False{}) == True{} : Bool}
  {==}

def at_part(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)))))) == G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out} : G.Expr}:
  Size.bound(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body,G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))),out,{==},need,same)

def at_owner(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))) == G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}} : G.Expr}:
  Size.bound(12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)))),G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out},{==},need,at_part(env,body,out,need,same))

def at_update(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))) == G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}} : G.Expr}:
  Size.updated(1n,0n,4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)))),G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}},at_owner(env,body,out,need,same))

def at_token(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)))) == G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}} : G.Expr}:
  Size.bound(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))),G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}},{==},need,at_update(env,body,out,need,same))

def at_range(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)))) == G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}} : G.Expr}:
  Size.tested(G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))),G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n},{==},at_token(env,body,out,need,same),{==})

def at_name(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))) == G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}} : G.Expr}:
  Size.bound(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)),G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}},{==},also(G.needs_expansion(body,False{}),need),at_range(env,body,out,need,same))

def at_sign(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))) == G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n}} : G.Expr}:
  Size.tested(lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n},{==},at_name(env,body,out,need,same),{==})

def at_word(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)) == G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n}}} : G.Expr}:
  Size.bound(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env),G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n}},{==},also(Bool.or(G.needs_expansion(body,False{}),False{}),also(G.needs_expansion(body,False{}),need)),at_sign(env,body,out,need,same))

def at_number(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n}}}},env) == G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n}}}} : G.Expr}:
  Size.bound(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n}}},env,G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n}}},{==},also(Bool.or(G.needs_expansion(body,False{}),False{}),also(G.needs_expansion(body,False{}),need)),at_word(env,body,out,need,same))

def at_field(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) ->
  {Size.size(G.If{G.Binary{S.Or{},lt(G.Name{2n},G.Integer{0n}),ge(G.Name{2n},G.Length{G.Member{0n,15n}})},G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Boundary{True{},0n},Q.body1()}}}},G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n}}}}},env) == G.If{G.Binary{S.Or{},lt(G.Name{2n},G.Integer{0n}),ge(G.Name{2n},G.Length{G.Member{0n,15n}})},G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Boundary{True{},0n},Q.body1()}}}},G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n}}}}} : G.Expr}:
  Size.tested(G.Binary{S.Or{},lt(G.Name{2n},G.Integer{0n}),ge(G.Name{2n},G.Length{G.Member{0n,15n}})},G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Boundary{True{},0n},Q.body1()}}}},G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n}}}},env,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Boundary{True{},0n},Q.body1()}}}},G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n}}}},{==},{==},at_number(env,body,out,need,same))

def around(+env: G.Env,+body: G.Expr,+out: G.Expr,+need: {G.needs_expansion(body,False{}) == True{} : Bool},
    same: {Size.size(body,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env))))))) == out : G.Expr}) -> {Size.size(shell(Q.body1(),body),env) == shell(Q.body1(),out) : G.Expr}:
  Size.blocked(G.If{G.Binary{S.Or{},lt(G.Name{2n},G.Integer{0n}),ge(G.Name{2n},G.Length{G.Member{0n,15n}})},G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Boundary{True{},0n},Q.body1()}}}},G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},body}}}}},G.Name{1n}}},G.Name{1n}}}}},env,G.If{G.Binary{S.Or{},lt(G.Name{2n},G.Integer{0n}),ge(G.Name{2n},G.Length{G.Member{0n,15n}})},G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Boundary{True{},0n},Q.body1()}}}},G.Let{9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.If{lt(G.Name{9n},G.Integer{0n}),G.Let{10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.If{G.Binary{S.And{},ge(G.Name{10n},G.Integer{0n}),lt(G.Name{10n},G.Length{G.Member{0n,5n}})},G.Let{11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.Update{1n,0n,G.Call{4n,G.Let{12n,G.Member{1n,0n},G.Let{13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},out}}}}},G.Name{1n}}},G.Name{1n}}}}},at_field(env,body,out,need,same))

def part_known(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {part_value(Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n)) == slice(text,token(tokens,entry(nodes,S.bits64(n)))) : S.Value}:
  {==}

def ruled(q: Rule) -> {G.needs_expansion(shell(Q.body1(),called(q)),True{}) == True{} : Bool}:
  match q:
    case Plain{p}: {==}
    case Checked{}: {==}

def sized(+q: Rule,+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {shell(Q.body1(),text_body(q,Q.body1(),slice(text,token(tokens,entry(nodes,S.bits64(n)))))) ==
    G.prepare(shell(Q.body1(),called(q)),Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n)) : G.Expr}:
  +env = Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n)
  +tree = shell(Q.body1(),called(q))
  %part_known(nodes,tokens,text,canon,a,b,c,d,k,n) : {shell(Q.body1(),text_body(q,Q.body1(),_)) == G.prepare(tree,env) : G.Expr}
  +out = shell(Q.body1(),text_body(q,Q.body1(),part_value(env)))
  Equal.sym(G.Expr,G.prepare(tree,env),out,Size.prepared(tree,env,out,ruled(q),
    around(env,called(q),text_body(q,Q.body1(),part_value(env)),called_loops(q),called_sized(q,G.extend_scope(13n,G.Slice{G.Member{0n,6n},G.Pair{G.Widen32{G.Member{11n,1n}},G.Widen32{G.Member{11n,2n}}}},G.extend_scope(12n,G.Member{1n,0n},G.extend_scope(11n,G.Index{G.Member{0n,5n},G.Name{10n}},G.extend_scope(10n,G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Name{2n},G.Integer{3n}}}},G.extend_scope(1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},G.Let{4n,G.Name{9n},Q.body1()}}}},G.extend_scope(9n,G.Widen32{G.Column{G.Member{0n,15n},G.Pair{G.Name{2n},G.Integer{0n}}}},env)))))),part_value(env),{==}))))

def plain_tree() -> {shell(Q.body1(),Q.body4()) == Q.tree() : G.Expr}: {==}

def evaluated(+code: G.Expr,+env: G.Env,+p: S.Policy,+ready: G.Expr,+v: S.Value,
    name: {ready == G.prepare(code,env) : G.Expr},ok: {G.execute(ready,env,p) == v : S.Value}) -> {G.eval(code,env,p) == v : S.Value}:
  %name : {G.execute(_,env,p) == v : S.Value}
  ok

def same_inputs(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {base_env(nodes,tokens,text,canon,H.parent(H.Hash{a,b,c,d,k}),S.bits64(n)) == Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n) : G.Env}:
  {==}

# Both forms of the captured source give this result. The code and the
# policy are arguments, so the kernel never evaluates them here.
def read_as(+q: Rule,+code: G.Expr,+p: S.Policy,name: {shell(Q.body1(),called(q)) == code : G.Expr},same: {policy(q) == p : S.Policy},
    +nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {G.eval(code,Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n),p) == result(q,nodes,tokens,text,canon,H.Hash{a,b,c,d,k},S.bits64(n)) : S.Value}:
  +env = Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n)
  +out = result(q,nodes,tokens,text,canon,H.Hash{a,b,c,d,k},S.bits64(n))
  +ready = shell(Q.body1(),text_body(q,Q.body1(),slice(text,token(tokens,entry(nodes,S.bits64(n))))))
  %same : {G.eval(code,env,_) == out : S.Value}
  %name : {G.eval(_,env,policy(q)) == out : S.Value}
  evaluated(shell(Q.body1(),called(q)),env,policy(q),ready,out,sized(q,nodes,tokens,text,canon,a,b,c,d,k,n),
    %same_inputs(nodes,tokens,text,canon,a,b,c,d,k,n) : {G.execute(ready,_,policy(q)) == out : S.Value}
    sourced(nodes,tokens,text,canon,a,b,c,d,k,S.bits64(n),q))

# The source gives the same result under either arithmetic policy.
def tree(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat,+p: S.Policy) ->
  {G.eval(Q.tree(),Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n),p) == result(Plain{p},nodes,tokens,text,canon,H.Hash{a,b,c,d,k},S.bits64(n)) : S.Value}:
  read_as(Plain{p},Q.tree(),p,plain_tree(),{==},nodes,tokens,text,canon,a,b,c,d,k,n)

def model(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {Model.run(nodes,tokens,text,canon,a,b,c,d,k,n) == result(Plain{S.Exact{}},nodes,tokens,text,canon,H.Hash{a,b,c,d,k},S.bits64(n)) : S.Value}:
  modelled(nodes,tokens,text,canon,a,b,c,d,k,S.bits64(n))

def translation(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {Model.run(nodes,tokens,text,canon,a,b,c,d,k,n) == G.eval(Q.tree(),Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n),S.Exact{}) : S.Value}:
  +out = result(Plain{S.Exact{}},nodes,tokens,text,canon,H.Hash{a,b,c,d,k},S.bits64(n))
  +code = G.eval(Q.tree(),Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n),S.Exact{})
  Equal.trans(S.Value,Model.run(nodes,tokens,text,canon,a,b,c,d,k,n),out,code,model(nodes,tokens,text,canon,a,b,c,d,k,n),
    Equal.sym(S.Value,code,out,tree(nodes,tokens,text,canon,a,b,c,d,k,n,S.Exact{})))

# The same source with the callee's condition checked before its call.
def enforced() -> {shell(Q.body1(),called(Checked{})) == Contracts.enforce(Q.tree(),Requires.rules()) : G.Expr}: {==}

def checked_tree(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {G.eval(Contracts.enforce(Q.tree(),Requires.rules()),Q.inputs(nodes,tokens,text,canon,a,b,c,d,k,n),S.Exact{}) ==
    result(Checked{},nodes,tokens,text,canon,H.Hash{a,b,c,d,k},S.bits64(n)) : S.Value}:
  read_as(Checked{},Contracts.enforce(Q.tree(),Requires.rules()),S.Exact{},enforced(),{==},nodes,tokens,text,canon,a,b,c,d,k,n)

# From here on the entry condition holds, so nothing faults.
def Active(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{True{}}}: Unit
    case _: Empty

def active(+v: S.Value,ok: {v == S.bit(True{}) : S.Value}) -> Active(v):
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : Active(_)
  Unit{}

def yes(b: Bool,ok: Bounds.Truth(b)) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      match ok:

def truth(b: Bool,ok: {b == True{} : Bool}) -> Bounds.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : Bounds.Truth(_)
  Unit{}

def rule(strict: Bool) -> Rule:
  match strict:
    case True{}: Checked{}
    case False{}: Plain{S.Exact{}}

def cleared(high: Bool,+n: Nat,ok: Bounds.Truth(Cmp.is_ge(Z.order(high,False{},n,0n)))) -> {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}:
      match ok:

def positive(n: Nat) -> {Cmp.is_ge(Nat.cmp(n,0n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: {==}

def unsigned(+n: Nat,+clear: Law.Clear(63n,n)) -> {Cmp.is_ge(Z.compare(n,0n)) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,n),False{},clear) : {Cmp.is_ge(Z.order(_,False{},n,0n)) == True{} : Bool}
  positive(n)

# The part is no longer than its end, which has no sign bit.
def short(+text: List<&2,Nat>,+r: List<&2,Nat>,+hi: {S.count(L.piece(text,r)) == Nat.sub(K.stop(r),K.start(r)) : Nat},
    lo: Bounds.Truth(Nat.is_le(K.start(r),K.stop(r))),low: Bounds.Truth(Cmp.is_ge(Z.compare(K.stop(r),0n)))) ->
  Law.Clear(63n,S.count(L.piece(text,r))):
  +n = Nat.sub(K.stop(r),K.start(r))
  %Equal.sym(Nat,S.count(L.piece(text,r)),n,hi) : Law.Clear(63n,_)
  Law.part(63n,n,K.start(r),
    %Equal.sym(Nat,Nat.add(n,K.start(r)),Nat.add(K.start(r),n),Bounds.swap(n,K.start(r))) : Law.Clear(63n,_)
    %Equal.sym(Nat,Nat.add(K.start(r),n),K.stop(r),KW.restore(K.start(r),K.stop(r),lo)) : Law.Clear(63n,_)
    cleared(Z.high(63n,K.stop(r)),K.stop(r),low))

def absorbed_bytes(strict: Bool,+xs: List<&2,Nat>,+s: T.Sponge,+clear: Law.Clear(63n,S.count(xs))) ->
  {absorbing(rule(strict),xs,s) == S.Good{T.record(T.bytes(xs,s))} : S.Value}:
  match strict:
    case False{}: Blocks.whole(xs,s,clear,Blocks.space(63n,S.count(xs),clear,{==}))
    case True{}:
      %Equal.sym(Bool,Cmp.is_ge(Z.compare(S.count(xs),0n)),True{},unsigned(S.count(xs),clear)) :
        {S.choose(S.bit(_),R.whole(1n+S.count(xs),S.Exact{},xs,s),S.Fault{}) == S.Good{T.record(T.bytes(xs,s))} : S.Value}
      Blocks.whole(xs,s,clear,Blocks.space(63n,S.count(xs),clear,{==}))

def stored(+s: T.Sponge,h: H.State) -> {H.store(S.Good{T.record(s)},H.parent(h)) == L.owner(s) : S.Value}:
  {==}

def same_owner(h: H.State) -> {H.parent(h) == L.owner(L.sponge(h)) : S.Value}:
  match h:
    case H.Hash{a,b,c,d,k}: {==}

def part_kept(+strict: Bool,+text: List<&2,Nat>,+r: List<&2,Nat>,+h: H.State,+low: {Cmp.is_ge(Z.compare(K.stop(r),0n)) == True{} : Bool},
    +lo: {Nat.is_le(K.start(r),K.stop(r)) == True{} : Bool},+hi: {Nat.is_le(K.stop(r),S.count(text)) == True{} : Bool}) ->
  {read_part(rule(strict),text,r,h) == L.owner(T.bytes(L.piece(text,r),L.sponge(h))) : S.Value}:
  +xs = L.piece(text,r)
  +out = L.owner(T.bytes(xs,L.sponge(h)))
  +size = counted(text,r,truth(Nat.is_le(K.stop(r),S.count(text)),hi),truth(Nat.is_le(K.start(r),K.stop(r)),lo))
  %Equal.sym(Bool,Nat.is_le(K.stop(r),S.count(text)),True{},hi) :
    {S.within(_,S.within(Nat.is_le(K.start(r),K.stop(r)),H.store(absorbing(rule(strict),xs,L.sponge(h)),H.parent(h)))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(K.start(r),K.stop(r)),True{},lo) :
    {S.within(_,H.store(absorbing(rule(strict),xs,L.sponge(h)),H.parent(h))) == out : S.Value}
  %Equal.sym(S.Value,absorbing(rule(strict),xs,L.sponge(h)),S.Good{T.record(T.bytes(xs,L.sponge(h)))},
      absorbed_bytes(strict,xs,L.sponge(h),short(text,r,size,truth(Nat.is_le(K.start(r),K.stop(r)),lo),truth(Cmp.is_ge(Z.compare(K.stop(r),0n)),low)))) :
    {H.store(_,H.parent(h)) == out : S.Value}
  stored(T.bytes(xs,L.sponge(h)),h)

def no(-T: Type,ok: Active(S.bit(False{}))) -> T:
  match ok:

def both(a: Bool,b: S.Value) -> S.Value: S.binary(S.And{},S.Exact{},S.bit(a),b)
def either(a: S.Value,b: S.Value) -> S.Value: S.binary(S.Or{},S.Exact{},a,b)

def all_first(a: Bool,+b: Bool,+c: Bool,ok: {both(a,both(b,S.bit(c))) == S.bit(True{}) : S.Value}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: no({False{} == True{} : Bool},active(both(False{},both(b,S.bit(c))),ok))

def all_second(a: Bool,b: Bool,+c: Bool,ok: {both(a,both(b,S.bit(c))) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match a b:
    case _ True{}: {==}
    case True{} False{}: no({False{} == True{} : Bool},active(both(True{},both(False{},S.bit(c))),ok))
    case False{} False{}: no({False{} == True{} : Bool},active(both(False{},both(False{},S.bit(c))),ok))

def all_third(a: Bool,b: Bool,c: Bool,ok: {both(a,both(b,S.bit(c))) == S.bit(True{}) : S.Value}) -> {c == True{} : Bool}:
  match a b c:
    case _ _ True{}: {==}
    case True{} True{} False{}: no({False{} == True{} : Bool},active(both(True{},both(True{},S.bit(False{}))),ok))
    case True{} False{} False{}: no({False{} == True{} : Bool},active(both(True{},both(False{},S.bit(False{}))),ok))
    case False{} True{} False{}: no({False{} == True{} : Bool},active(both(False{},both(True{},S.bit(False{}))),ok))
    case False{} False{} False{}: no({False{} == True{} : Bool},active(both(False{},both(False{},S.bit(False{}))),ok))

# What the condition says about the bounds of a token that is read.
def bounds(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+z: S.Value) -> S.Value:
  +end = S.widen32(S.apply(~S.column,S.table(tokens),S.apply(~S.pair,z,S.word(2n))))
  +begin = S.widen32(S.apply(~S.column,S.table(tokens),S.apply(~S.pair,z,S.word(1n))))
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},end,S.word(0n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Le{},S.Exact{},begin,end),S.binary(S.Le{},S.Exact{},end,S.word(S.count(text)))))

def row_bounds(+inside: Bool,+text: List<&2,Nat>,+r: List<&2,Nat>) -> S.Value:
  +end = S.widen32(S.within(inside,S.word(S.cell(r,2n))))
  +begin = S.widen32(S.within(inside,S.word(S.cell(r,1n))))
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},end,S.word(0n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Le{},S.Exact{},begin,end),S.binary(S.Le{},S.Exact{},end,S.word(S.count(text)))))

def row_kept(+strict: Bool,inside: Bool,+text: List<&2,Nat>,+r: List<&2,Nat>,+h: H.State,+ok: {row_bounds(inside,text,r) == S.bit(True{}) : S.Value}) ->
  {S.within(inside,read_part(rule(strict),text,r,h)) == L.owner(T.bytes(L.piece(text,r),L.sponge(h))) : S.Value}:
  match inside:
    case True{}:
      +a = Cmp.is_ge(Z.compare(K.stop(r),0n))
      +b = Nat.is_le(K.start(r),K.stop(r))
      +c = Nat.is_le(K.stop(r),S.count(text))
      part_kept(strict,text,r,h,all_first(a,b,c,ok),all_second(a,b,c,ok),all_third(a,b,c,ok))
    case False{}:
      Empty.absurd({S.Fault{} == L.owner(T.bytes(L.piece(text,r),L.sponge(h))) : S.Value},active(S.Fault{},ok))

def token_kept(+strict: Bool,+low: Cmp,+high: Cmp,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+z: Nat,
    ok: {either(outside(low,high),bounds(tokens,text,S.word(z))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(low)),S.bit(Cmp.is_lt(high))),found(rule(strict),tokens,text,h,z),H.parent(h)) ==
    L.owner(Bool.pick(T.Sponge,Bool.or(Cmp.is_lt(low),Cmp.is_ge(high)),L.sponge(h),
      T.bytes(L.piece(text,S.row_at(tokens,z)),L.sponge(h)))) : S.Value}:
  match low high:
    case LT{} _: same_owner(h)
    case EQ{} EQ{}: same_owner(h)
    case EQ{} GT{}: same_owner(h)
    case GT{} EQ{}: same_owner(h)
    case GT{} GT{}: same_owner(h)
    case EQ{} LT{}: row_kept(strict,Nat.is_lt(z,S.rows(tokens)),text,S.row_at(tokens,z),h,ok)
    case GT{} LT{}: row_kept(strict,Nat.is_lt(z,S.rows(tokens)),text,S.row_at(tokens,z),h,ok)

def node_bounds(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+z: S.Value) -> S.Value:
  either(either(S.binary(S.SignedLt{},S.Exact{},z,S.word(0n)),S.binary(S.SignedGe{},S.Exact{},z,S.word(S.rows(tokens)))),bounds(tokens,text,z))

def ord_kept(+strict: Bool,+sign: Cmp,+inside: Bool,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+x: Nat,
    ok: {either(S.bit(Cmp.is_ge(sign)),both(inside,node_bounds(tokens,text,S.widen32(S.within(inside,S.word(x)))))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),S.within(inside,S.choose(present(L.wide(x),S.rows(tokens)),found(rule(strict),tokens,text,h,L.wide(x)),H.parent(h))),H.parent(h)) ==
    L.owner(Bool.pick(T.Sponge,Cmp.is_ge(sign),L.sponge(h),Bool.pick(T.Sponge,K.missing(L.wide(x),S.rows(tokens)),L.sponge(h),
      T.bytes(L.piece(text,S.row_at(tokens,L.wide(x))),L.sponge(h))))) : S.Value}:
  match sign inside:
    case EQ{} _: same_owner(h)
    case GT{} _: same_owner(h)
    case LT{} True{}: token_kept(strict,Z.compare(L.wide(x),0n),Z.compare(L.wide(x),S.rows(tokens)),tokens,text,h,L.wide(x),ok)
    case LT{} False{}: no({S.Fault{} == L.owner(Bool.pick(T.Sponge,K.missing(L.wide(x),S.rows(tokens)),L.sponge(h),
        T.bytes(L.piece(text,S.row_at(tokens,L.wide(x))),L.sponge(h)))) : S.Value},
        active(either(S.bit(Cmp.is_ge(LT{})),both(False{},node_bounds(tokens,text,S.widen32(S.within(False{},S.word(x)))))),ok))

def entry_value(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+lo: Cmp,+hi: Cmp,+first: Bool,+w: Nat,+inside: Bool,+x: Nat) -> S.Value:
  either(outside(lo,hi),either(S.binary(S.SignedGe{},S.Exact{},S.widen32(S.within(first,S.word(w))),S.word(0n)),
    both(inside,node_bounds(tokens,text,S.widen32(S.within(inside,S.word(x)))))))

def present_kept(+strict: Bool,+first: Bool,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+w: Nat,+inside: Bool,+x: Nat,
    ok: {either(S.binary(S.SignedGe{},S.Exact{},S.widen32(S.within(first,S.word(w))),S.word(0n)),
      both(inside,node_bounds(tokens,text,S.widen32(S.within(inside,S.word(x)))))) == S.bit(True{}) : S.Value}) ->
  {S.within(first,looked(found(rule(strict),tokens,text,H.absorb(h,H.Cell{L.wide(w)}),L.wide(x)),S.rows(tokens),H.absorb(h,H.Cell{L.wide(w)}),L.wide(w),inside,L.wide(x))) ==
    L.owner(L.spelled(tokens,text,H.absorb(h,H.Cell{L.wide(w)}),L.wide(w),L.wide(x))) : S.Value}:
  match first:
    case True{}: ord_kept(strict,Z.compare(L.wide(w),0n),inside,tokens,text,H.absorb(h,H.Cell{L.wide(w)}),x,ok)
    case False{}: Empty.absurd({S.Fault{} == L.owner(L.spelled(tokens,text,H.absorb(h,H.Cell{L.wide(w)}),L.wide(w),L.wide(x))) : S.Value},active(S.Fault{},ok))

def entry_kept(+strict: Bool,+lo: Cmp,+hi: Cmp,+first: Bool,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+w: Nat,+inside: Bool,+x: Nat,
    ok: {entry_value(tokens,text,lo,hi,first,w,inside,x) == S.bit(True{}) : S.Value}) ->
  {outcome(rule(strict),tokens,text,h,lo,hi,first,L.wide(w),inside,L.wide(x)) ==
    L.owner(Bool.pick(T.Sponge,Bool.or(Cmp.is_lt(lo),Cmp.is_ge(hi)),L.sponge(H.absorb(h,H.Ones{})),
      L.spelled(tokens,text,H.absorb(h,H.Cell{L.wide(w)}),L.wide(w),L.wide(x)))) : S.Value}:
  match lo hi:
    case LT{} _: same_owner(H.absorb(h,H.Ones{}))
    case EQ{} EQ{}: same_owner(H.absorb(h,H.Ones{}))
    case EQ{} GT{}: same_owner(H.absorb(h,H.Ones{}))
    case GT{} EQ{}: same_owner(H.absorb(h,H.Ones{}))
    case GT{} GT{}: same_owner(H.absorb(h,H.Ones{}))
    case EQ{} LT{}: present_kept(strict,first,tokens,text,h,w,inside,x,ok)
    case GT{} LT{}: present_kept(strict,first,tokens,text,h,w,inside,x,ok)

def entry_shape(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,+h: S.Value,+i: Nat) ->
  {G.eval(Requires.entry(),base_env(nodes,tokens,text,canon,h,i),S.Exact{}) ==
    entry_value(tokens,text,Z.compare(i,0n),Z.compare(i,S.rows(canon)),Nat.is_lt(i,S.rows(canon)),S.cell(S.row_at(canon,i),0n),
      Nat.is_lt(i,S.rows(nodes)),S.cell(S.row_at(nodes,i),3n)) : S.Value}:
  {==}

def kept_result(+strict: Bool,+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,+h: H.State,+i: Nat,+v: S.Value,
    ok: {G.eval(Requires.entry(),base_env(nodes,tokens,text,canon,v,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {result(rule(strict),nodes,tokens,text,canon,h,i) == L.owner(L.hashed(nodes,tokens,text,canon,h,i)) : S.Value}:
  entry_kept(strict,Z.compare(i,0n),Z.compare(i,S.rows(canon)),Nat.is_lt(i,S.rows(canon)),tokens,text,h,S.cell(S.row_at(canon,i),0n),
    Nat.is_lt(i,S.rows(nodes)),S.cell(S.row_at(nodes,i),3n),
    %entry_shape(nodes,tokens,text,canon,v,i) : {_ == S.bit(True{}) : S.Value} ok)

def L.field_ord(nodes,tokens,text,canon,a,b,c,d,count,field,allowed):
  +h : H.State = H.Hash{a,b,c,d,count}
  +i = S.bits64(field)
  Equal.trans(S.Value,Model.run(nodes,tokens,text,canon,a,b,c,d,count,field),result(rule(False{}),nodes,tokens,text,canon,h,i),
    L.owner(L.hashed(nodes,tokens,text,canon,h,i)),model(nodes,tokens,text,canon,a,b,c,d,count,field),
    kept_result(False{},nodes,tokens,text,canon,h,i,H.parent(h),allowed))

def Safety.total(nodes,tokens,text,canon,a,b,c,d,count,field,allowed):
  +s = L.hashed(nodes,tokens,text,canon,H.Hash{a,b,c,d,count},S.bits64(field))
  (S.Field{0n,T.record(s),S.EmptyRecord{}},L.field_ord(nodes,tokens,text,canon,a,b,c,d,count,field,allowed))

def Safety.satisfiable():
  (Nil{},(Nil{},(Nil{},(Nil{},(0n,(0n,(0n,(0n,(0n,(0n,{==}))))))))))

def Safety.calls(nodes,tokens,text,canon,a,b,c,d,count,field,allowed):
  +nodes = nodes
  +tokens = tokens
  +text = text
  +canon = canon
  +a = a
  +b = b
  +c = c
  +d = d
  +count = count
  +field = field
  +allowed = allowed
  +h : H.State = H.Hash{a,b,c,d,count}
  +i = S.bits64(field)
  +out = L.owner(L.hashed(nodes,tokens,text,canon,h,i))
  +kept = G.eval(Contracts.enforce(Q.tree(),Requires.rules()),Q.inputs(nodes,tokens,text,canon,a,b,c,d,count,field),S.Exact{})
  +plain = G.eval(Q.tree(),Q.inputs(nodes,tokens,text,canon,a,b,c,d,count,field),S.Exact{})
  Equal.trans(S.Value,kept,out,plain,
    Equal.trans(S.Value,kept,result(rule(True{}),nodes,tokens,text,canon,h,i),out,checked_tree(nodes,tokens,text,canon,a,b,c,d,count,field),
      kept_result(True{},nodes,tokens,text,canon,h,i,H.parent(h),allowed)),
    Equal.sym(S.Value,plain,out,
      Equal.trans(S.Value,plain,result(rule(False{}),nodes,tokens,text,canon,h,i),out,tree(nodes,tokens,text,canon,a,b,c,d,count,field,S.Exact{}),
        kept_result(False{},nodes,tokens,text,canon,h,i,H.parent(h),allowed))))
