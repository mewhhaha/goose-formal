import Base
import ./Bits.bend as B
import ./ByteCursor.bend as Y
import ./CacheProgram.bend as P
import ./CacheRound.bend as C
import ./CacheSource.bend as A
import ./CacheSteps.bend as U
import ./Capture.bend as Q
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Safety.bend as Safety
import ./SpongeBlocks.bend as K
import ./SpongeLoad.bend as L
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./Wasm.bend as W

# One absorbed word. The record keeps its fields in declaration order.
def same(l: C.Lanes, +k: Nat, +v: Nat) -> {T.record(T.absorbed(l,k,v)) == C.finish(l,k,v) : S.Atom}:
  match l:
    case C.Four{a,b,c,d}: {==}

def fed(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat) ->
  {T.record(T.feed(T.Lanes{a,b,c,d,k},v)) == C.absorb(a,b,c,d,k,v) : S.Atom}:
  same(C.round(a,b,c,B.exclusive(64n,d,v)),k,v)

def model_word(+s: T.Sponge, +v: Nat) ->
  {Model.fn419964(S.Good{T.record(s)},S.word(v)) == S.Good{T.record(T.feed(s,v))} : S.Value}:
  match s:
    case T.Lanes{a,b,c,d,k}:
      %Equal.sym(S.Atom,T.record(T.feed(T.Lanes{a,b,c,d,k},v)),C.absorb(a,b,c,d,k,v),fed(a,b,c,d,k,v)) :
        {Model.fn419964(S.Good{T.record(T.Lanes{a,b,c,d,k})},S.word(v)) == S.Good{_} : S.Value}
      U.word(a,b,c,d,k,v)

# The same call in the captured source, in any environment.
def suffix() -> G.Expr:
  P.after(5n,P.body(Q.body2()))

def begun(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: S.Atom, +env: G.Env, +p: S.Policy, +rest: G.Expr) ->
  {G.execute(P.before(5n,P.body(Q.body2()),rest),G.Bind{5n,A.state(a,b,c,d,e),env},p) ==
   G.execute(rest,P.middle(5n,a,b,c,d,e,G.Bind{5n,A.state(a,b,c,d,e),env}),p) : S.Value}:
  {==}

def ended(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: S.Atom, env: G.Env, p: S.Policy) ->
  {G.execute(suffix(),P.middle(5n,a,b,c,d,e,env),p) == S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  {==}

def rounded(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: S.Atom, +env: G.Env, +p: S.Policy) ->
  {G.execute(Q.body2(),G.Bind{5n,A.state(a,b,c,d,e),env},p) == S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  +input : G.Env = G.Bind{5n,A.state(a,b,c,d,e),env}
  +split = P.before(5n,P.body(Q.body2()),suffix())
  +out : S.Value = S.Good{C.state(C.round(a,b,c,d),e)}
  P.executed(Q.body2(),input,p,split,out,{==},
    Equal.trans(S.Value,G.execute(split,input,p),G.execute(suffix(),P.middle(5n,a,b,c,d,e,input),p),out,
      begun(a,b,c,d,e,env,p,suffix()),ended(a,b,c,d,e,input,p)))

def scope(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat, env: G.Env) -> G.Env:
  G.Bind{2n,A.state(a,b,c,B.exclusive(64n,d,v),U.words(k)),G.Bind{4n,S.word(v),
    G.Bind{3n,S.word(v),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}}}}

def concluded(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat, +env: G.Env, +p: S.Policy, +code: G.Expr,
  ok: {G.execute(code,G.Bind{5n,A.state(a,b,c,B.exclusive(64n,d,v),U.words(k)),scope(a,b,c,d,k,v,env)},p) ==
    S.Good{C.state(C.round(a,b,c,B.exclusive(64n,d,v)),U.words(k))} : S.Value}) ->
  {G.execute(P.word(2n,3n,4n,5n,2n,code),G.Bind{3n,S.word(v),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}},p) ==
    S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  +z = B.exclusive(64n,d,v)
  U.post(G.execute(code,G.Bind{5n,A.state(a,b,c,z,U.words(k)),scope(a,b,c,d,k,v,env)},p),a,b,c,z,k,v,p,ok)

def hashed(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(P.word(2n,3n,4n,5n,2n,Q.body2()),G.Bind{3n,S.word(v),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}},p) ==
    S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  concluded(a,b,c,d,k,v,env,p,Q.body2(),rounded(a,b,c,B.exclusive(64n,d,v),U.words(k),scope(a,b,c,d,k,v,env),p))

def named() -> {P.word(2n,3n,4n,5n,2n,Q.body2()) == Q.body1() : G.Expr}:
  {==}

# Keep the code open, or the second checker runs it at every step.
def restated(+code: G.Expr, +target: G.Expr, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat, +env: G.Env, +p: S.Policy,
             +name: {code == target : G.Expr},
             +ok: {G.execute(code,G.Bind{3n,S.word(v),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}},p) == S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}) ->
  {G.execute(target,G.Bind{3n,S.word(v),G.Bind{2n,S.Good{T.record(T.Lanes{a,b,c,d,k})},env}},p) ==
    S.Good{T.record(T.feed(T.Lanes{a,b,c,d,k},v))} : S.Value}:
  +input : G.Env = G.Bind{3n,S.word(v),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}}
  %Equal.sym(S.Atom,T.record(T.feed(T.Lanes{a,b,c,d,k},v)),C.absorb(a,b,c,d,k,v),fed(a,b,c,d,k,v)) :
    {G.execute(target,input,p) == S.Good{_} : S.Value}
  %name : {G.execute(_,input,p) == S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}
  ok

def source_word(+s: T.Sponge, +v: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(Q.body1(),G.Bind{3n,S.word(v),G.Bind{2n,S.Good{T.record(s)},env}},p) ==
    S.Good{T.record(T.feed(s,v))} : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      restated(P.word(2n,3n,4n,5n,2n,Q.body2()),Q.body1(),a,b,c,d,k,v,env,p,named(),hashed(a,b,c,d,k,v,env,p))

# One trip of each loop in the model, with its load as a separate value.
def model_tail(+n: Nat, +s: T.Sponge, +xs: List<&2,Nat>, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +k: S.Value,
               +limit: S.Value, +at: S.Value, +word: S.Value, +shift: S.Value, +x: S.Value) -> S.Value:
  +p : S.Policy = S.Exact{}
  S.bind(L.fold(p,word,x,S.apply(~S.narrow,S.word(6n),shift)),+word =>
    S.bind(S.binary(S.WrapAdd{64n},p,shift,S.word(8n)),+shift =>
    S.bind(at,+at => Model.loop420270(n,S.Good{T.record(s)},S.view(xs),a,b,c,d,k,at,limit,word,shift))))

def tail_step(+n: Nat, +s: T.Sponge, +xs: List<&2,Nat>, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +k: S.Value,
              +limit: S.Value, +at: Nat, +word: Nat, +shift: Nat, +held: Bool, +x: Nat, +ok: Bool) ->
  {model_tail(n,s,xs,a,b,c,d,k,limit,S.checked(ok,at),S.word(word),S.word(shift),L.byte(held,x)) ==
    S.choose(S.bit(held),S.choose(S.bit(ok),Model.loop420270(n,S.Good{T.record(s)},S.view(xs),a,b,c,d,k,S.word(at),limit,
      S.word(R.place(B.low(6n,shift),word,x)),S.word(S.sum(64n,shift,8n))),S.Fault{}),S.Fault{}) : S.Value}:
  match held ok:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def modeled(+n: Nat, +s: T.Sponge, +xs: List<&2,Nat>, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +k: S.Value,
            +limit: S.Value, +at: Nat, +word: Nat, +shift: Nat) ->
  {Model.loop420270(n,S.Good{T.record(s)},S.view(xs),a,b,c,d,k,S.word(at),limit,S.word(word),S.word(shift)) ==
    R.tail(n,S.Exact{},xs,s,at,word,shift) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +i:
      +more = Cmp.is_lt(Z.compare(at,S.count(xs)))
      +go = Model.loop420270(1n+i,S.Good{T.record(s)},S.view(xs),a,b,c,d,k,S.word(at),limit,S.word(word),S.word(shift))
      +held = R.held(xs,at)
      +ok = S.safe(S.Plus{},63n,at,1n)
      +next = S.sum(64n,at,1n)
      %modeled(i,s,xs,a,b,c,d,k,limit,next,R.place(B.low(6n,shift),word,W.byte(xs,at)),S.sum(64n,shift,8n)) :
        {go == S.choose(S.bit(more),S.choose(S.bit(held),S.choose(S.bit(ok),_,S.Fault{}),S.Fault{}),S.Good{T.record(T.feed(s,word))}) : S.Value}
      %tail_step(i,s,xs,a,b,c,d,k,limit,next,word,shift,held,W.byte(xs,at),ok) :
        {go == S.choose(S.bit(more),_,S.Good{T.record(T.feed(s,word))}) : S.Value}
      %L.checked(xs,at) :
        {go == S.choose(S.bit(more),model_tail(i,s,xs,a,b,c,d,k,limit,S.checked(ok,next),S.word(word),S.word(shift),_),
          S.Good{T.record(T.feed(s,word))}) : S.Value}
      %model_word(s,word) :
        {go == S.choose(S.bit(more),model_tail(i,s,xs,a,b,c,d,k,limit,S.checked(ok,next),S.word(word),S.word(shift),Y.loaded(xs,at)),_) : S.Value}
      {==}

# One trip of the block loop, after its load.
def model_stage3(go: Bool, +n: Nat, +v0: S.Value, +v1: S.Value, +v8: S.Value,
    +v12: S.Value, +v16: S.Value, +v17: S.Value, +v18: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      +p : S.Policy = S.Exact{}
      S.bind(S.binary(S.BitXor{64n},p,Model.fn419860(v12,S.word(17n)),v18),+v19 =>
      S.bind(Model.fn419860(v18,S.word(32n)),+v20 =>
      S.bind(S.binary(S.BitXor{64n},p,v16,v9),+v21 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v6,S.word(1n)),+v22 =>
      S.bind(at,+v23 =>
        Model.loop420210(n,v0,v1,v21,v19,v20,v17,v22,v23,v8))))))

def model_stage2(go: Bool, +gate: Bool, +n: Nat, +v0: S.Value, +v1: S.Value, +v8: S.Value,
    +v13: S.Value, +v14: S.Value, +v15: S.Value, +v12: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      +p : S.Policy = S.Exact{}
      S.bind(S.binary(S.WrapAdd{64n},p,v13,v15),+v16 =>
      S.bind(S.binary(S.BitXor{64n},p,Model.fn419860(v15,S.word(21n)),v16),+v17 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v14,v12),+v18 =>
        model_stage3(gate,n,v0,v1,v8,v12,v16,v17,v18,v6,at,v9))))

def model_stage1(go: Bool, +gate: Bool, +n: Nat, +v0: S.Value, +v1: S.Value, +v8: S.Value,
    +v10: S.Value, +v11: S.Value, +v12: S.Value, +v4: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      +p : S.Policy = S.Exact{}
      S.bind(Model.fn419860(v11,S.word(32n)),+v13 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v4,v10),+v14 =>
      S.bind(S.binary(S.BitXor{64n},p,Model.fn419860(v10,S.word(16n)),v14),+v15 =>
        model_stage2(gate,gate,n,v0,v1,v8,v13,v14,v15,v12,v6,at,v9))))

def model_stage0(go: Bool, +gate: Bool, +n: Nat, +v0: S.Value, +v1: S.Value, +v8: S.Value,
    +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      +p : S.Policy = S.Exact{}
      S.bind(S.binary(S.BitXor{64n},p,v5,v9),+v10 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v2,v3),+v11 =>
      S.bind(S.binary(S.BitXor{64n},p,Model.fn419860(v3,S.word(13n)),v11),+v12 =>
        model_stage1(gate,gate,n,v0,v1,v8,v10,v11,v12,v4,v6,at,v9))))

def model_block(+n: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value,
                +v8: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  model_stage0(True{},True{},n,v0,v1,v8,v2,v3,v4,v5,v6,at,v9)

def looped(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, s: T.Sponge, +limit: Nat, +at: Nat) -> S.Value:
  match s:
    case T.Lanes{a,b,c,d,k}:
      Model.loop420210(n,S.Good{T.record(r)},S.view(xs),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(at),S.word(limit))

def model_step3(+n: Nat, +v0: S.Value, +v1: S.Value, +v8: S.Value,
    +v12: Nat, +v16: Nat, +v17: Nat, +v18: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {model_stage3(True{},n,v0,v1,v8,S.word(v12),S.word(v16),S.word(v17),S.word(v18),S.word(v6),S.word(at),S.word(v9)) == Model.loop420210(n,v0,v1,S.word(B.exclusive(64n,v16,v9)),S.word(B.exclusive(64n,C.rotate(v12,17n,47n),v18)),S.word(C.rotate(v18,32n,32n)),S.word(v17),S.word(S.sum(64n,v6,1n)),S.word(at),v8) : S.Value}:
  {==}

def model_step2(+gate: Bool, +n: Nat, +v0: S.Value, +v1: S.Value, +v8: S.Value,
    +v13: Nat, +v14: Nat, +v15: Nat, +v12: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {model_stage2(True{},gate,n,v0,v1,v8,S.word(v13),S.word(v14),S.word(v15),S.word(v12),S.word(v6),S.word(at),S.word(v9)) == model_stage3(gate,n,v0,v1,v8,S.word(v12),S.word(S.sum(64n,v13,v15)),S.word(B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15))),S.word(S.sum(64n,v14,v12)),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def model_step1(+gate: Bool, +n: Nat, +v0: S.Value, +v1: S.Value, +v8: S.Value,
    +v10: Nat, +v11: Nat, +v12: Nat, +v4: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {model_stage1(True{},gate,n,v0,v1,v8,S.word(v10),S.word(v11),S.word(v12),S.word(v4),S.word(v6),S.word(at),S.word(v9)) == model_stage2(gate,gate,n,v0,v1,v8,S.word(C.rotate(v11,32n,32n)),S.word(S.sum(64n,v4,v10)),S.word(B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,v4,v10))),S.word(v12),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def model_step0(+gate: Bool, +n: Nat, +v0: S.Value, +v1: S.Value, +v8: S.Value,
    +v2: Nat, +v3: Nat, +v4: Nat, +v5: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {model_stage0(True{},gate,n,v0,v1,v8,S.word(v2),S.word(v3),S.word(v4),S.word(v5),S.word(v6),S.word(at),S.word(v9)) == model_stage1(gate,gate,n,v0,v1,v8,S.word(B.exclusive(64n,v5,v9)),S.word(S.sum(64n,v2,v3)),S.word(B.exclusive(64n,C.rotate(v3,13n,51n),S.sum(64n,v2,v3))),S.word(v4),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def lanes(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat) -> T.Sponge:
  +v10 = B.exclusive(64n,d,v)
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
  +v21 = B.exclusive(64n,v16,v)
  +v22 = S.sum(64n,k,1n)
  T.Lanes{v21,v19,v20,v17,v22}

def fed_lanes(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +v: Nat) -> {T.feed(T.Lanes{a,b,c,d,k},v) == lanes(a,b,c,d,k,v) : T.Sponge}:
  {==}

def mixed(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +limit: Nat, +at: Nat, +v: Nat) ->
  {model_block(n,S.Good{T.record(r)},S.view(xs),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(limit),S.word(at),S.word(v)) ==
    looped(n,r,xs,T.feed(T.Lanes{a,b,c,d,k},v),limit,at) : S.Value}:
  +v10 = B.exclusive(64n,d,v)
  +v11 = S.sum(64n,a,b)
  +v12 = B.exclusive(64n,C.rotate(b,13n,51n),v11)
  +v13 = C.rotate(v11,32n,32n)
  +v14 = S.sum(64n,c,v10)
  +v15 = B.exclusive(64n,C.rotate(v10,16n,48n),v14)
  +v16 = S.sum(64n,v13,v15)
  +v17 = B.exclusive(64n,C.rotate(v15,21n,43n),v16)
  +v18 = S.sum(64n,v14,v12)
  +v0 : S.Value = S.Good{T.record(r)}
  +v1 = S.view(xs)
  +v8 = S.word(limit)
  +go = model_block(n,v0,v1,S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),v8,S.word(at),S.word(v))
  %Equal.sym(T.Sponge,T.feed(T.Lanes{a,b,c,d,k},v),lanes(a,b,c,d,k,v),fed_lanes(a,b,c,d,k,v)) :
    {go == looped(n,r,xs,_,limit,at) : S.Value}
  %model_step3(n,v0,v1,v8,v12,v16,v17,v18,k,at,v) : {go == _ : S.Value}
  %model_step2(True{},n,v0,v1,v8,v13,v14,v15,v12,k,at,v) : {go == _ : S.Value}
  %model_step1(True{},n,v0,v1,v8,v10,v11,v12,c,k,at,v) : {go == _ : S.Value}
  model_step0(True{},n,v0,v1,v8,a,b,c,d,k,at,v)

def values(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, s: T.Sponge, +limit: Nat, +at: S.Value, +v: S.Value) -> S.Value:
  match s:
    case T.Lanes{a,b,c,d,k}:
      model_block(n,S.Good{T.record(r)},S.view(xs),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(limit),at,v)

def moved(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +s: T.Sponge, +limit: Nat, +at: Nat, +ok: Bool, +v: Nat) ->
  {values(n,r,xs,s,limit,S.checked(ok,at),S.word(v)) ==
    S.choose(S.bit(ok),looped(n,r,xs,T.feed(s,v),limit,at),S.Fault{}) : S.Value}:
  match s ok:
    case T.Lanes{+a,+b,+c,+d,+k} False{}: {==}
    case T.Lanes{+a,+b,+c,+d,+k} True{}: mixed(n,r,xs,a,b,c,d,k,limit,at,v)

def missing(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +s: T.Sponge, +limit: Nat, +at: S.Value,
            +i: Bool, +j: Bool, +k: Bool, +l: Bool, +m: Bool, +o: Bool, +q: Bool, +t: Bool, +v: Nat) ->
  {S.seq(L.nested(i,j,k,l,m,o,q,t,S.word(v)),values(n,r,xs,s,limit,at,L.nested(i,j,k,l,m,o,q,t,S.word(v)))) ==
    L.nested(i,j,k,l,m,o,q,t,values(n,r,xs,s,limit,at,S.word(v))) : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+e}:
      match i j k l m o q t:
        case False{} _ _ _ _ _ _ _: {==}
        case True{} False{} _ _ _ _ _ _: {==}
        case True{} True{} False{} _ _ _ _ _: {==}
        case True{} True{} True{} False{} _ _ _ _: {==}
        case True{} True{} True{} True{} False{} _ _ _: {==}
        case True{} True{} True{} True{} True{} False{} _ _: {==}
        case True{} True{} True{} True{} True{} True{} False{} _: {==}
        case True{} True{} True{} True{} True{} True{} True{} False{}: {==}
        case True{} True{} True{} True{} True{} True{} True{} True{}: {==}

# The locals are stored in the record before the rest is absorbed.
def stored(+r: T.Sponge, +s: T.Sponge, +xs: List<&2,Nat>, +limit: Nat, +at: Nat) -> S.Value:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.count(xs)))),
        Model.loop420270(1n+S.count(xs),S.Good{T.record(s)},S.view(xs),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),
          S.word(at),S.word(limit),S.word(0n),S.word(0n)),S.Good{T.record(s)})

def rest(+r: T.Sponge, +s: T.Sponge, +xs: List<&2,Nat>, +limit: Nat, +at: Nat) ->
  {stored(r,s,xs,limit,at) == R.finish(1n+S.count(xs),S.Exact{},xs,s,at) : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      +full : T.Sponge = T.Lanes{a,b,c,d,k}
      %modeled(1n+S.count(xs),full,xs,S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(limit),at,0n,0n) :
        {stored(r,full,xs,limit,at) == S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.count(xs)))),_,S.Good{T.record(full)}) : S.Value}
      {==}

def turned(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +s: T.Sponge, +limit: Nat, +at: Nat) ->
  {looped(1n+n,r,xs,s,limit,at) == S.choose(S.bit(Cmp.is_le(Z.compare(at,limit))),
    S.seq(L.block(S.Exact{},S.view(xs),S.word(at)),values(n,r,xs,s,limit,
      S.checked(S.safe(S.Plus{},63n,at,8n),S.sum(64n,at,8n)),L.block(S.Exact{},S.view(xs),S.word(at)))),
    stored(r,s,xs,limit,at)) : S.Value}:
  match r s:
    case T.Lanes{+a,+b,+c,+d,+k} T.Lanes{+e,+f,+g,+h,+l}: {==}

def modeled_blocks(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +s: T.Sponge, +limit: Nat, +at: Nat) ->
  {looped(n,r,xs,s,limit,at) == R.blocks(n,1n+S.count(xs),S.Exact{},xs,limit,s,at) : S.Value}:
  match n s:
    case 0n T.Lanes{a,b,c,d,k}: {==}
    case 1n+ +i +s:
      +go = looped(1n+i,r,xs,s,limit,at)
      +more = Cmp.is_le(Z.compare(at,limit))
      +ok = S.safe(S.Plus{},63n,at,8n)
      +next = S.sum(64n,at,8n)
      +v = R.block(xs,at)
      +end = R.finish(1n+S.count(xs),S.Exact{},xs,s,at)
      +step = S.checked(ok,next)
      %modeled_blocks(i,r,xs,T.feed(s,v),limit,next) :
        {go == S.choose(S.bit(more),R.every(xs,at,S.choose(S.bit(ok),_,S.Fault{})),end) : S.Value}
      %moved(i,r,xs,s,limit,next,ok,v) : {go == S.choose(S.bit(more),R.every(xs,at,_),end) : S.Value}
      %missing(i,r,xs,s,limit,step,R.held(xs,at),R.held(xs,Nat.add(at,1n)),R.held(xs,Nat.add(at,2n)),R.held(xs,Nat.add(at,3n)),
          R.held(xs,Nat.add(at,4n)),R.held(xs,Nat.add(at,5n)),R.held(xs,Nat.add(at,6n)),R.held(xs,Nat.add(at,7n)),v) :
        {go == S.choose(S.bit(more),_,end) : S.Value}
      %L.gathered(S.Exact{},xs,at) :
        {go == S.choose(S.bit(more),S.seq(_,values(i,r,xs,s,limit,step,_)),end) : S.Value}
      %rest(r,s,xs,limit,at) :
        {go == S.choose(S.bit(more),S.seq(L.block(S.Exact{},S.view(xs),S.word(at)),
          values(i,r,xs,s,limit,step,L.block(S.Exact{},S.view(xs),S.word(at)))),_) : S.Value}
      turned(i,r,xs,s,limit,at)

def opened(+n: Nat, +s: T.Sponge, +xs: List<&2,Nat>, +limit: S.Value) -> S.Value:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      S.bind(limit,+limit => Model.loop420210(n,S.Good{T.record(s)},S.view(xs),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(0n),limit))

def entered(+s: T.Sponge, +xs: List<&2,Nat>, +ok: Bool, +limit: Nat) ->
  {opened(1n+S.count(xs),s,xs,S.checked(ok,limit)) ==
    S.choose(S.bit(ok),R.blocks(1n+S.count(xs),1n+S.count(xs),S.Exact{},xs,limit,s,0n),S.Fault{}) : S.Value}:
  match s ok:
    case T.Lanes{+a,+b,+c,+d,+k} False{}: {==}
    case T.Lanes{+a,+b,+c,+d,+k} True{}:
      +full : T.Sponge = T.Lanes{a,b,c,d,k}
      modeled_blocks(1n+S.count(xs),full,xs,full,limit,0n)

def called(+s: T.Sponge, +xs: List<&2,Nat>, x: S.Value) -> S.Value:
  S.chain(x,+v0 => S.bind(S.member(v0,0n),+v2 => S.bind(S.member(v0,1n),+v3 => S.bind(S.member(v0,2n),+v4 =>
    S.bind(S.member(v0,3n),+v5 => S.bind(S.member(v0,4n),+v6 => S.bind(S.word(0n),+v7 =>
    S.bind(S.calculate(S.Minus{},False{},S.Exact{},S.word(S.count(xs)),S.word(8n)),+v8 =>
      Model.loop420210(1n+S.count(xs),v0,S.view(xs),v2,v3,v4,v5,v6,v7,v8)))))))))

def unpacked(+s: T.Sponge, +xs: List<&2,Nat>) ->
  {called(s,xs,S.Good{T.record(s)}) ==
    opened(1n+S.count(xs),s,xs,S.checked(S.safe(S.Minus{},63n,S.count(xs),8n),S.difference(64n,S.count(xs),8n))) : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

def model(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>) ->
  {Model.run(a,b,c,d,k,xs) == R.whole(1n+S.count(xs),S.Exact{},xs,T.Lanes{a,b,c,d,k}) : S.Value}:
  +s : T.Sponge = T.Lanes{a,b,c,d,k}
  +n = S.count(xs)
  +t = T.feed(s,n)
  +go = Model.run(a,b,c,d,k,xs)
  %entered(t,xs,S.safe(S.Minus{},63n,n,8n),S.difference(64n,n,8n)) : {go == _ : S.Value}
  %unpacked(t,xs) : {go == _ : S.Value}
  %model_word(s,n) : {go == called(t,xs,_) : S.Value}
  {==}

# The captured loops, taken from the actual source tree.
def branch(e: G.Expr, yes: Bool) -> G.Expr:
  match e yes:
    case G.If{c,x,y} True{}: x
    case G.If{c,x,y} False{}: y
    case G.Across{k,x} _: x
    case _ _: G.Abort{}

def block_loop() -> G.Expr: branch(P.after(8n,P.body(Q.tree())),True{})
def tail_loop() -> G.Expr: branch(P.after(2n,branch(P.after(5n,branch(block_loop(),False{})),True{})),True{})

def settled(ok: Bool, +y: Nat) -> {S.checked(ok,y) == S.choose(S.bit(ok),S.word(y),S.Fault{}) : S.Value}:
  match ok:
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
  G.Bind{13n,at,G.Bind{17n,shift,G.Bind{16n,word,env}}}

# One trip of the tail loop. The next trip and the last call stay open.
def tail_code(+more: G.Expr, +last: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{},G.Name{13n},G.Length{G.Name{1n}}},
    G.Let{16n,G.Binary{S.BitOr{64n},G.Name{16n},G.Binary{S.ShiftLeft{64n},G.WidenUnsigned{8n,64n,G.Index{G.Name{1n},G.Name{13n}}},
        G.Narrow{6n,G.Name{17n}}}},
      G.Let{17n,G.Binary{S.WrapAdd{64n},G.Name{17n},G.Integer{8n}},
        G.Let{13n,G.Compute{S.Plus{},False{},G.Name{13n},G.Integer{1n}},more}}},
    G.Call{1n,G.Let{2n,G.Name{0n},G.Let{3n,G.Reinterpret{64n,G.Name{16n}},last}}}}}

def tail_named(+i: Nat) ->
  {tail_code(G.descend(i,0n,tail_loop()),Q.body1()) == G.descend(1n+i,0n,tail_loop()) : G.Expr}:
  {==}

def tail_next(+more: G.Expr, +env: G.Env, +p: S.Policy, +word: S.Value, +shift: S.Value, +x: S.Value, +at: S.Value) -> S.Value:
  S.bind(L.fold(p,word,x,S.apply(~S.narrow,S.word(6n),shift)),+word =>
    S.bind(S.binary(S.WrapAdd{64n},p,shift,S.word(8n)),+shift =>
    S.bind(at,+at => G.execute(more,tail_env(env,at,word,shift),p))))

def tail_open(+more: G.Expr, +last: G.Expr, +env: G.Env, +p: S.Policy, +record: S.Value, +xs: S.Value, +at: S.Value,
              +word: S.Value, +shift: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},p,at,S.length(xs)),
    tail_next(more,env,p,word,shift,L.load(xs,at),S.calculate(S.Plus{},False{},p,at,S.word(1n))),
    S.seq(record,S.seq(word,G.execute(last,G.Bind{3n,word,G.Bind{2n,record,env}},p))))

def tail_shape(+more: G.Expr, +last: G.Expr, +env: G.Env, +p: S.Policy) ->
  {G.execute(tail_code(more,last),env,p) ==
    tail_open(more,last,env,p,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,13n),G.lookup(env,16n),G.lookup(env,17n)) : S.Value}:
  {==}

def tail_more(+i: Nat, +env: G.Env, +p: S.Policy, +word: S.Value, +shift: S.Value, +x: S.Value, +at: S.Value) -> S.Value:
  tail_next(G.descend(i,0n,tail_loop()),env,p,word,shift,x,at)

def tail_form(+i: Nat, +env: G.Env, +p: S.Policy, +record: S.Value, +xs: S.Value, +at: S.Value, +word: S.Value, +shift: S.Value) -> S.Value:
  tail_open(G.descend(i,0n,tail_loop()),Q.body1(),env,p,record,xs,at,word,shift)

def tail_raw(+i: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(G.descend(1n+i,0n,tail_loop()),env,p) ==
    tail_form(i,env,p,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,13n),G.lookup(env,16n),G.lookup(env,17n)) : S.Value}:
  %tail_named(i) :
    {G.execute(_,env,p) ==
      tail_form(i,env,p,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,13n),G.lookup(env,16n),G.lookup(env,17n)) : S.Value}
  tail_shape(G.descend(i,0n,tail_loop()),Q.body1(),env,p)

def rotated(+p: S.Policy, +x: S.Value, +n: S.Value) -> S.Value:
  S.seq(x,S.seq(n,S.binary(S.BitOr{64n},p,S.binary(S.ShiftLeft{64n},p,x,S.apply(~S.narrow,S.word(6n),n)),
    S.apply(~S.shr,x,S.apply(~S.narrow,S.word(6n),S.binary(S.WrapSub{64n},p,S.word(64n),n))))))

def expanded(+xs: List<&2,Nat>) -> G.Expr:
  G.expand(block_loop(),Q.inputs(0n,0n,0n,0n,0n,xs))

def again(+i: Nat, +xs: List<&2,Nat>) -> G.Expr:
  G.plug(P.after(1n,branch(expanded(xs),True{})),0n,G.descend(i,0n,expanded(xs)))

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
        G.execute(more,G.Bind{13n,v23,G.Bind{12n,v22,G.Bind{8n,v21,G.Bind{10n,v20,G.Bind{9n,v19,env}}}}},p))))))

def block_stage2(go: Bool, +gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v13: S.Value, +v14: S.Value, +v15: S.Value, +v12: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      S.bind(S.binary(S.WrapAdd{64n},p,v13,v15),+v16 =>
      S.bind(S.binary(S.BitXor{64n},p,rotated(p,v15,S.word(21n)),v16),+v17 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v14,v12),+v18 =>
        block_stage3(gate,more,G.Bind{10n,v18,G.Bind{11n,v17,G.Bind{8n,v16,env}}},p,v12,v16,v17,v18,v6,at,v9))))

def block_stage1(go: Bool, +gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v10: S.Value, +v11: S.Value, +v12: S.Value, +v4: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      S.chain(rotated(p,v11,S.word(32n)),+v13 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v4,v10),+v14 =>
      S.bind(S.binary(S.BitXor{64n},p,rotated(p,v10,S.word(16n)),v14),+v15 =>
        block_stage2(gate,gate,more,G.Bind{11n,v15,G.Bind{10n,v14,G.Bind{8n,v13,env}}},p,v13,v14,v15,v12,v6,at,v9))))

def block_stage0(go: Bool, +gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  match go:
    case False{}: S.Fault{}
    case True{}:
      S.bind(S.binary(S.BitXor{64n},p,v5,v9),+v10 =>
      S.bind(S.binary(S.WrapAdd{64n},p,v2,v3),+v11 =>
      S.bind(S.binary(S.BitXor{64n},p,rotated(p,v3,S.word(13n)),v11),+v12 =>
        block_stage1(gate,gate,more,G.Bind{9n,v12,G.Bind{8n,v11,G.Bind{11n,v10,env}}},p,v10,v11,v12,v4,v6,at,v9))))

def block_more(+i: Nat, +xs: List<&2,Nat>, +env: G.Env, +p: S.Policy, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value,
               +v6: S.Value, +at: S.Value, +v9: S.Value) -> S.Value:
  block_stage0(True{},True{},G.descend(i,0n,expanded(xs)),G.Bind{15n,v9,env},p,v2,v3,v4,v5,v6,at,v9)

def block_raw(+i: Nat, +xs: List<&2,Nat>, +env: G.Env, +p: S.Policy, +v: Nat) ->
  {G.execute(again(i,xs),G.Bind{15n,S.word(v),env},p) == block_more(i,xs,env,p,G.lookup(env,8n),G.lookup(env,9n),
    G.lookup(env,10n),G.lookup(env,11n),G.lookup(env,12n),S.calculate(S.Plus{},False{},p,G.lookup(env,13n),S.word(8n)),S.word(v)) : S.Value}:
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
  G.Bind{13n,S.word(v23),G.Bind{12n,S.word(v22),G.Bind{8n,S.word(v21),G.Bind{10n,S.word(v20),G.Bind{9n,S.word(v19),G.Bind{10n,S.word(v18),G.Bind{11n,S.word(v17),G.Bind{8n,S.word(v16),G.Bind{11n,S.word(v15),G.Bind{10n,S.word(v14),G.Bind{8n,S.word(v13),G.Bind{9n,S.word(v12),G.Bind{8n,S.word(v11),G.Bind{11n,S.word(v10),G.Bind{15n,S.word(v9),env}}}}}}}}}}}}}}}

def block_step3(+more: G.Expr, +env: G.Env, +p: S.Policy,
    +v12: Nat, +v16: Nat, +v17: Nat, +v18: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {block_stage3(True{},more,env,p,S.word(v12),S.word(v16),S.word(v17),S.word(v18),S.word(v6),S.word(at),S.word(v9)) == G.execute(more,G.Bind{13n,S.word(at),G.Bind{12n,S.word(S.sum(64n,v6,1n)),G.Bind{8n,S.word(B.exclusive(64n,v16,v9)),G.Bind{10n,S.word(C.rotate(v18,32n,32n)),G.Bind{9n,S.word(B.exclusive(64n,C.rotate(v12,17n,47n),v18)),env}}}}},p) : S.Value}:
  {==}

def block_step2(+gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v13: Nat, +v14: Nat, +v15: Nat, +v12: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {block_stage2(True{},gate,more,env,p,S.word(v13),S.word(v14),S.word(v15),S.word(v12),S.word(v6),S.word(at),S.word(v9)) == block_stage3(gate,more,G.Bind{10n,S.word(S.sum(64n,v14,v12)),G.Bind{11n,S.word(B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15))),G.Bind{8n,S.word(S.sum(64n,v13,v15)),env}}},p,S.word(v12),S.word(S.sum(64n,v13,v15)),S.word(B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15))),S.word(S.sum(64n,v14,v12)),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def block_step1(+gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v10: Nat, +v11: Nat, +v12: Nat, +v4: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {block_stage1(True{},gate,more,env,p,S.word(v10),S.word(v11),S.word(v12),S.word(v4),S.word(v6),S.word(at),S.word(v9)) == block_stage2(gate,gate,more,G.Bind{11n,S.word(B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,v4,v10))),G.Bind{10n,S.word(S.sum(64n,v4,v10)),G.Bind{8n,S.word(C.rotate(v11,32n,32n)),env}}},p,S.word(C.rotate(v11,32n,32n)),S.word(S.sum(64n,v4,v10)),S.word(B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,v4,v10))),S.word(v12),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def block_step0(+gate: Bool, +more: G.Expr, +env: G.Env, +p: S.Policy,
    +v2: Nat, +v3: Nat, +v4: Nat, +v5: Nat, +v6: Nat, +at: Nat, +v9: Nat) ->
  {block_stage0(True{},gate,more,env,p,S.word(v2),S.word(v3),S.word(v4),S.word(v5),S.word(v6),S.word(at),S.word(v9)) == block_stage1(gate,gate,more,G.Bind{9n,S.word(B.exclusive(64n,C.rotate(v3,13n,51n),S.sum(64n,v2,v3))),G.Bind{8n,S.word(S.sum(64n,v2,v3)),G.Bind{11n,S.word(B.exclusive(64n,v5,v9)),env}}},p,S.word(B.exclusive(64n,v5,v9)),S.word(S.sum(64n,v2,v3)),S.word(B.exclusive(64n,C.rotate(v3,13n,51n),S.sum(64n,v2,v3))),S.word(v4),S.word(v6),S.word(at),S.word(v9)) : S.Value}:
  {==}

def block_values(+i: Nat, +xs: List<&2,Nat>, +env: G.Env, +p: S.Policy, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +at: Nat, +v: Nat) ->
  {block_more(i,xs,env,p,S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(at),S.word(v)) ==
    G.execute(G.descend(i,0n,expanded(xs)),block_env(env,a,b,c,d,k,at,v),p) : S.Value}:
  +v10 = B.exclusive(64n,d,v)
  +v11 = S.sum(64n,a,b)
  +v12 = B.exclusive(64n,C.rotate(b,13n,51n),v11)
  +v13 = C.rotate(v11,32n,32n)
  +v14 = S.sum(64n,c,v10)
  +v15 = B.exclusive(64n,C.rotate(v10,16n,48n),v14)
  +v16 = S.sum(64n,v13,v15)
  +v17 = B.exclusive(64n,C.rotate(v15,21n,43n),v16)
  +v18 = S.sum(64n,v14,v12)
  +more = G.descend(i,0n,expanded(xs))
  +go = block_more(i,xs,env,p,S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(at),S.word(v))
  +e1 : G.Env = G.Bind{9n,S.word(v12),G.Bind{8n,S.word(v11),G.Bind{11n,S.word(v10),G.Bind{15n,S.word(v),env}}}}
  +e2 : G.Env = G.Bind{11n,S.word(v15),G.Bind{10n,S.word(v14),G.Bind{8n,S.word(v13),e1}}}
  +e3 : G.Env = G.Bind{10n,S.word(v18),G.Bind{11n,S.word(v17),G.Bind{8n,S.word(v16),e2}}}
  %block_step3(more,e3,p,v12,v16,v17,v18,k,at,v) : {go == _ : S.Value}
  %block_step2(True{},more,e2,p,v13,v14,v15,v12,k,at,v) : {go == _ : S.Value}
  %block_step1(True{},more,e1,p,v10,v11,v12,c,k,at,v) : {go == _ : S.Value}
  block_step0(True{},more,G.Bind{15n,S.word(v),env},p,a,b,c,d,k,at,v)

def known(+env: G.Env) -> List<&2,S.Value>:
  [G.lookup(env,8n),G.lookup(env,9n),G.lookup(env,10n),G.lookup(env,11n),G.lookup(env,12n)]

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

def Outer(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +limit: Nat) -> Data:
  {[G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,14n)] == [S.Good{T.record(r)},S.view(xs),S.word(limit)] : List<&2,S.Value>}

def kept(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +limit: Nat, +s: T.Sponge, +at: Nat, +v: Nat, e: Outer(env,r,xs,limit)) ->
  Outer(next(env,s,at,v),r,xs,limit):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: e

def reached(+env: G.Env, +s: T.Sponge, +at: Nat, +v: Nat) -> At(next(env,s,at,v),13n,S.word(at)):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

# The tail loop reads its cursor, word and shift from the last bindings.
def tail_values(+i: Nat, +env: G.Env, +p: S.Policy, +word: Nat, +shift: Nat, +held: Bool, +x: Nat, +ok: Bool, +at: Nat) ->
  {tail_more(i,env,p,S.word(word),S.word(shift),L.byte(held,x),S.choose(S.bit(ok),S.word(at),S.Fault{})) ==
    S.choose(S.bit(held),S.choose(S.bit(ok),G.execute(G.descend(i,0n,tail_loop()),
      tail_env(env,S.word(at),S.word(R.place(B.low(6n,shift),word,x)),S.word(S.sum(64n,shift,8n))),p),S.Fault{}),S.Fault{}) : S.Value}:
  match held ok:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def tail_walk(+n: Nat, +env: G.Env, +p: S.Policy, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +word: Nat, +shift: Nat,
              +e0: At(env,0n,S.Good{T.record(s)}), +e1: At(env,1n,S.view(xs)), +e13: At(env,13n,S.word(at)),
              +e16: At(env,16n,S.word(word)), +e17: At(env,17n,S.word(shift))) ->
  {G.execute(G.descend(n,0n,tail_loop()),env,p) == R.tail(n,p,xs,s,at,word,shift) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +i:
      +go = G.execute(G.descend(1n+i,0n,tail_loop()),env,p)
      +more = Cmp.is_lt(Z.compare(at,S.count(xs)))
      +held = R.held(xs,at)
      +ok = R.fits(p,at,1n)
      +to = S.sum(64n,at,1n)
      +x = W.byte(xs,at)
      +w2 = R.place(B.low(6n,shift),word,x)
      +s2 = S.sum(64n,shift,8n)
      +end : S.Value = S.Good{T.record(T.feed(s,word))}
      +record : S.Value = S.Good{T.record(s)}
      %tail_walk(i,tail_env(env,S.word(to),S.word(w2),S.word(s2)),p,xs,s,to,w2,s2,e0,e1,{==},{==},{==}) :
        {go == S.choose(S.bit(more),S.choose(S.bit(held),S.choose(S.bit(ok),_,S.Fault{}),S.Fault{}),end) : S.Value}
      %tail_values(i,env,p,word,shift,held,x,ok,to) : {go == S.choose(S.bit(more),_,end) : S.Value}
      %step_one(p,at) : {go == S.choose(S.bit(more),tail_more(i,env,p,S.word(word),S.word(shift),L.byte(held,x),_),end) : S.Value}
      +moved = S.calculate(S.Plus{},False{},p,S.word(at),S.word(1n))
      %L.checked(xs,at) : {go == S.choose(S.bit(more),tail_more(i,env,p,S.word(word),S.word(shift),_,moved),end) : S.Value}
      %source_word(s,word,env,p) :
        {go == S.choose(S.bit(more),tail_more(i,env,p,S.word(word),S.word(shift),Y.loaded(xs,at),moved),_) : S.Value}
      %e0 : {go == tail_form(i,env,p,_,S.view(xs),S.word(at),S.word(word),S.word(shift)) : S.Value}
      %e1 : {go == tail_form(i,env,p,G.lookup(env,0n),_,S.word(at),S.word(word),S.word(shift)) : S.Value}
      %e13 : {go == tail_form(i,env,p,G.lookup(env,0n),G.lookup(env,1n),_,S.word(word),S.word(shift)) : S.Value}
      %e16 : {go == tail_form(i,env,p,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,13n),_,S.word(shift)) : S.Value}
      %e17 : {go == tail_form(i,env,p,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,13n),G.lookup(env,16n),_) : S.Value}
      tail_raw(i,env,p)

# The statements after the block loop. Each store of a field is one step,
# with the statements that follow it left open.
def store_form(+i: Nat, +rest: G.Expr, +env: G.Env, +p: S.Policy, +v: S.Value, +record: S.Value) -> S.Value:
  +next = S.update(v,record,i)
  S.seq(next,G.execute(rest,G.Bind{0n,next,env},p))

def store_raw(+i: Nat, +j: Nat, +rest: G.Expr, +env: G.Env, +p: S.Policy) ->
  {G.execute(G.Let{0n,G.Update{0n,i,G.Name{j}},rest},env,p) == store_form(i,rest,env,p,G.lookup(env,j),G.lookup(env,0n)) : S.Value}:
  {==}

def store(+i: Nat, +j: Nat, +rest: G.Expr, +env: G.Env, +p: S.Policy, +r: S.Atom, +q: S.Atom, +x: Nat,
          +e0: At(env,0n,S.Good{r}), +ej: At(env,j,S.word(x)), +set: {S.update(S.word(x),S.Good{r},i) == S.Good{q} : S.Value}) ->
  {G.execute(G.Let{0n,G.Update{0n,i,G.Name{j}},rest},env,p) == G.execute(rest,G.Bind{0n,S.Good{q},env},p) : S.Value}:
  +go = G.execute(G.Let{0n,G.Update{0n,i,G.Name{j}},rest},env,p)
  %set : {go == S.seq(_,G.execute(rest,G.Bind{0n,_,env},p)) : S.Value}
  %e0 : {go == store_form(i,rest,env,p,S.word(x),_) : S.Value}
  %ej : {go == store_form(i,rest,env,p,_,G.lookup(env,0n)) : S.Value}
  store_raw(i,j,rest,env,p)

def stores(+rest: G.Expr) -> G.Expr:
  G.Let{0n,G.Update{0n,0n,G.Name{8n}},G.Let{0n,G.Update{0n,1n,G.Name{9n}},G.Let{0n,G.Update{0n,2n,G.Name{10n}},
    G.Let{0n,G.Update{0n,3n,G.Name{11n}},G.Let{0n,G.Update{0n,4n,G.Name{12n}},rest}}}}}

def partial(+loop: G.Expr) -> G.Expr:
  G.If{G.Binary{S.SignedLt{},G.Name{13n},G.Length{G.Name{1n}}},
    G.Let{16n,G.Integer{0n},G.Let{17n,G.Integer{0n},loop}},G.Name{0n}}

def rest_code(+xs: List<&2,Nat>) -> {branch(expanded(xs),False{}) == stores(partial(G.Expanded{G.descend(1n+S.count(xs),0n,tail_loop())})) : G.Expr}:
  {==}

def rest_env(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +f: Nat, +g: Nat, +h: Nat, +i: Nat, +j: Nat, env: G.Env) -> G.Env:
  G.Bind{0n,S.Good{T.record(T.Lanes{a,b,c,d,k})},G.Bind{0n,S.Good{T.record(T.Lanes{a,b,c,d,j})},
    G.Bind{0n,S.Good{T.record(T.Lanes{a,b,c,i,j})},G.Bind{0n,S.Good{T.record(T.Lanes{a,b,h,i,j})},
      G.Bind{0n,S.Good{T.record(T.Lanes{a,g,h,i,j})},env}}}}}

def stored_all(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +f: Nat, +g: Nat, +h: Nat, +i: Nat, +j: Nat, +rest: G.Expr, +env: G.Env, +p: S.Policy,
               +e0: At(env,0n,S.Good{T.record(T.Lanes{f,g,h,i,j})}), +ea: At(env,8n,S.word(a)), +eb: At(env,9n,S.word(b)),
               +ec: At(env,10n,S.word(c)), +ed: At(env,11n,S.word(d)), +ek: At(env,12n,S.word(k))) ->
  {G.execute(stores(rest),env,p) == G.execute(rest,rest_env(a,b,c,d,k,f,g,h,i,j,env),p) : S.Value}:
  +go = G.execute(stores(rest),env,p)
  +r0 = T.record(T.Lanes{f,g,h,i,j})
  +r1 = T.record(T.Lanes{a,g,h,i,j})
  +r2 = T.record(T.Lanes{a,b,h,i,j})
  +r3 = T.record(T.Lanes{a,b,c,i,j})
  +r4 = T.record(T.Lanes{a,b,c,d,j})
  +r5 = T.record(T.Lanes{a,b,c,d,k})
  +n1 : G.Env = G.Bind{0n,S.Good{r1},env}
  +n2 : G.Env = G.Bind{0n,S.Good{r2},n1}
  +n3 : G.Env = G.Bind{0n,S.Good{r3},n2}
  +n4 : G.Env = G.Bind{0n,S.Good{r4},n3}
  +c4 : G.Expr = G.Let{0n,G.Update{0n,4n,G.Name{12n}},rest}
  +c3 : G.Expr = G.Let{0n,G.Update{0n,3n,G.Name{11n}},c4}
  +c2 : G.Expr = G.Let{0n,G.Update{0n,2n,G.Name{10n}},c3}
  +c1 : G.Expr = G.Let{0n,G.Update{0n,1n,G.Name{9n}},c2}
  %store(4n,12n,rest,n4,p,r4,r5,k,{==},ek,{==}) : {go == _ : S.Value}
  %store(3n,11n,c4,n3,p,r3,r4,d,{==},ed,{==}) : {go == _ : S.Value}
  %store(2n,10n,c3,n2,p,r2,r3,c,{==},ec,{==}) : {go == _ : S.Value}
  %store(1n,9n,c2,n1,p,r1,r2,b,{==},eb,{==}) : {go == _ : S.Value}
  store(0n,8n,c1,env,p,r0,r1,a,e0,ea,{==})

def partial_form(+loop: G.Expr, +env: G.Env, +p: S.Policy, +data: S.Value, +at: S.Value, +record: S.Value) -> S.Value:
  +z = S.word(0n)
  S.choose(S.binary(S.SignedLt{},p,at,S.length(data)),G.execute(loop,G.Bind{17n,z,G.Bind{16n,z,env}},p),record)

def partial_raw(+loop: G.Expr, +env: G.Env, +p: S.Policy) ->
  {G.execute(partial(loop),env,p) == partial_form(loop,env,p,G.lookup(env,1n),G.lookup(env,13n),G.lookup(env,0n)) : S.Value}:
  {==}

def block_form(+i: Nat, +xs: List<&2,Nat>, +env: G.Env, +p: S.Policy, +data: S.Value, +at: S.Value, +limit: S.Value, +end: S.Value) -> S.Value:
  +v = L.block(p,data,at)
  S.choose(S.binary(S.SignedLe{},p,at,limit),S.seq(v,G.execute(again(i,xs),G.Bind{15n,v,env},p)),end)

# One trip of the block loop. The word, the rest of the trip and the
# statements after the loop stay open.
def block_code(+word: G.Expr, +trip: G.Expr, +last: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLe{},G.Name{13n},G.Name{14n}},G.Let{15n,word,trip},last}}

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

def block_named(+i: Nat, +xs: List<&2,Nat>) ->
  {block_code(block_word(),again(i,xs),branch(expanded(xs),False{})) == G.descend(1n+i,0n,expanded(xs)) : G.Expr}:
  {==}

def block_open(+trip: G.Expr, +env: G.Env, +p: S.Policy, +at: S.Value, +limit: S.Value, +v: S.Value, +end: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLe{},p,at,limit),S.seq(v,G.execute(trip,G.Bind{15n,v,env},p)),end)

def block_shape(+x: G.Expr, +y: G.Expr, +trip: G.Expr, +last: G.Expr, +env: G.Env, +p: S.Policy) ->
  {G.execute(block_code(G.Binary{S.BitOr{64n},x,y},trip,last),env,p) ==
    block_open(trip,env,p,G.lookup(env,13n),G.lookup(env,14n),G.execute(G.Binary{S.BitOr{64n},x,y},env,p),G.execute(last,env,p)) : S.Value}:
  {==}

def block_loaded(+env: G.Env, +p: S.Policy) ->
  {G.execute(block_word(),env,p) == L.block(p,G.lookup(env,1n),G.lookup(env,13n)) : S.Value}:
  {==}

def block_split(+i: Nat, +xs: List<&2,Nat>, +env: G.Env, +p: S.Policy) ->
  {G.execute(G.descend(1n+i,0n,expanded(xs)),env,p) ==
    block_form(i,xs,env,p,G.lookup(env,1n),G.lookup(env,13n),G.lookup(env,14n),G.execute(branch(expanded(xs),False{}),env,p)) : S.Value}:
  +trip = again(i,xs)
  +last = branch(expanded(xs),False{})
  +end = G.execute(last,env,p)
  +out = block_form(i,xs,env,p,G.lookup(env,1n),G.lookup(env,13n),G.lookup(env,14n),end)
  %block_named(i,xs) : {G.execute(_,env,p) == out : S.Value}
  +go = G.execute(block_code(block_word(),trip,last),env,p)
  %block_loaded(env,p) : {go == block_open(trip,env,p,G.lookup(env,13n),G.lookup(env,14n),_,end) : S.Value}
  block_shape(joined(block_word(),True{}),joined(block_word(),False{}),trip,last,env,p)

def item(xs: List<&2,S.Value>, n: Nat) -> S.Value:
  match xs n:
    case Nil{} _: S.Fault{}
    case x <> rest 0n: x
    case x <> rest 1n+i: item(rest,i)



def owner(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +limit: Nat, e: Outer(env,r,xs,limit)) -> At(env,0n,S.Good{T.record(r)}):
  %e : {G.lookup(env,0n) == item(_,0n) : S.Value}
  {==}

def source(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +limit: Nat, e: Outer(env,r,xs,limit)) -> At(env,1n,S.view(xs)):
  %e : {G.lookup(env,1n) == item(_,1n) : S.Value}
  {==}

def bound(+env: G.Env, +r: T.Sponge, +xs: List<&2,Nat>, +limit: Nat, e: Outer(env,r,xs,limit)) -> At(env,14n,S.word(limit)):
  %e : {G.lookup(env,14n) == item(_,2n) : S.Value}
  {==}

def lane(+env: G.Env, +s: T.Sponge, +held: Holds(env,s), +n: Nat) -> {item(known(env),n) == item(words(s),n) : S.Value}:
  %held : {item(known(env),n) == item(_,n) : S.Value}
  {==}

def finished(+env: G.Env, +p: S.Policy, +xs: List<&2,Nat>, +s: T.Sponge, +r: T.Sponge, +at: Nat,
             +e0: At(env,0n,S.Good{T.record(r)}), +e1: At(env,1n,S.view(xs)), +e13: At(env,13n,S.word(at)), +held: Holds(env,s)) ->
  {G.execute(branch(expanded(xs),False{}),env,p) == R.finish(1n+S.count(xs),p,xs,s,at) : S.Value}:
  match s r:
    case T.Lanes{+a,+b,+c,+d,+k} T.Lanes{+f,+g,+h,+i,+j}:
      +full : T.Sponge = T.Lanes{a,b,c,d,k}
      +z = S.word(0n)
      +loop : G.Expr = G.Expanded{G.descend(1n+S.count(xs),0n,tail_loop())}
      +rest = partial(loop)
      +go = G.execute(stores(rest),env,p)
      +last = rest_env(a,b,c,d,k,f,g,h,i,j,env)
      +record : S.Value = S.Good{T.record(full)}
      %Equal.sym(G.Expr,branch(expanded(xs),False{}),stores(rest),rest_code(xs)) : {G.execute(_,env,p) == R.finish(1n+S.count(xs),p,xs,full,at) : S.Value}
      %tail_walk(1n+S.count(xs),G.Bind{17n,z,G.Bind{16n,z,last}},p,xs,full,at,0n,0n,{==},e1,e13,{==},{==}) :
        {go == S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.count(xs)))),_,record) : S.Value}
      %e13 : {go == partial_form(loop,last,p,S.view(xs),_,record) : S.Value}
      %e1 : {go == partial_form(loop,last,p,_,G.lookup(env,13n),record) : S.Value}
      %partial_raw(loop,last,p) : {go == _ : S.Value}
      stored_all(a,b,c,d,k,f,g,h,i,j,rest,env,p,e0,lane(env,full,held,0n),lane(env,full,held,1n),lane(env,full,held,2n),
        lane(env,full,held,3n),lane(env,full,held,4n))

# A block trip on the values that its bindings hold.
def block_on(+i: Nat, +xs: List<&2,Nat>, +env: G.Env, +p: S.Policy, +vs: List<&2,S.Value>, +at: S.Value, +v: Nat) -> S.Value:
  match vs:
    case a <> b <> c <> d <> k <> Nil{}: block_more(i,xs,env,p,a,b,c,d,k,at,S.word(v))
    case _: S.Fault{}

def block_next(+i: Nat, +xs: List<&2,Nat>, +env: G.Env, +p: S.Policy, +s: T.Sponge, +ok: Bool, +to: Nat, +v: Nat) ->
  {block_on(i,xs,env,p,words(s),S.choose(S.bit(ok),S.word(to),S.Fault{}),v) ==
    S.choose(S.bit(ok),G.execute(G.descend(i,0n,expanded(xs)),next(env,s,to,v),p),S.Fault{}) : S.Value}:
  match s ok:
    case T.Lanes{+a,+b,+c,+d,+k} True{}: block_values(i,xs,env,p,a,b,c,d,k,to,v)
    case T.Lanes{+a,+b,+c,+d,+k} False{}: {==}

def block_trip(+i: Nat, +xs: List<&2,Nat>, +env: G.Env, +p: S.Policy, +s: T.Sponge, +at: Nat, +v: Nat,
               +e13: At(env,13n,S.word(at)), +h: Holds(env,s)) ->
  {G.execute(again(i,xs),G.Bind{15n,S.word(v),env},p) ==
    S.choose(S.bit(R.fits(p,at,8n)),G.execute(G.descend(i,0n,expanded(xs)),next(env,s,S.sum(64n,at,8n),v),p),S.Fault{}) : S.Value}:
  +go = G.execute(again(i,xs),G.Bind{15n,S.word(v),env},p)
  %block_next(i,xs,env,p,s,R.fits(p,at,8n),S.sum(64n,at,8n),v) : {go == _ : S.Value}
  %step_eight(p,at) : {go == block_on(i,xs,env,p,words(s),_,v) : S.Value}
  %e13 : {go == block_on(i,xs,env,p,words(s),S.calculate(S.Plus{},False{},p,_,S.word(8n)),v) : S.Value}
  %h : {go == block_on(i,xs,env,p,_,S.calculate(S.Plus{},False{},p,G.lookup(env,13n),S.word(8n)),v) : S.Value}
  block_raw(i,xs,env,p,v)

def absent(+t: G.Expr, +env: G.Env, +p: S.Policy, +i: Bool, +j: Bool, +k: Bool, +l: Bool, +m: Bool, +o: Bool, +q: Bool, +u: Bool, +v: Nat) ->
  {S.seq(L.nested(i,j,k,l,m,o,q,u,S.word(v)),G.execute(t,G.Bind{15n,L.nested(i,j,k,l,m,o,q,u,S.word(v)),env},p)) ==
    L.nested(i,j,k,l,m,o,q,u,G.execute(t,G.Bind{15n,S.word(v),env},p)) : S.Value}:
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

def walk(+n: Nat, +env: G.Env, +p: S.Policy, +xs: List<&2,Nat>, +r: T.Sponge, +s: T.Sponge, +limit: Nat, +at: Nat,
         +outer: Outer(env,r,xs,limit), +h: Holds(env,s), +e13: At(env,13n,S.word(at))) ->
  {G.execute(G.descend(n,0n,expanded(xs)),env,p) == R.blocks(n,1n+S.count(xs),p,xs,limit,s,at) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +i:
      +go = G.execute(G.descend(1n+i,0n,expanded(xs)),env,p)
      +more = Cmp.is_le(Z.compare(at,limit))
      +v = R.block(xs,at)
      +to = S.sum(64n,at,8n)
      +end = R.finish(1n+S.count(xs),p,xs,s,at)
      +stop = G.execute(branch(expanded(xs),False{}),env,p)
      +data = S.view(xs)
      +e0 = owner(env,r,xs,limit,outer)
      +e1 = source(env,r,xs,limit,outer)
      %walk(i,next(env,s,to,v),p,xs,r,T.feed(s,v),limit,to,kept(env,r,xs,limit,s,to,v,outer),holds(env,s,to,v),reached(env,s,to,v)) :
        {go == S.choose(S.bit(more),R.every(xs,at,S.choose(S.bit(R.fits(p,at,8n)),_,S.Fault{})),end) : S.Value}
      %block_trip(i,xs,env,p,s,at,v,e13,h) : {go == S.choose(S.bit(more),R.every(xs,at,_),end) : S.Value}
      %absent(again(i,xs),env,p,R.held(xs,at),R.held(xs,Nat.add(at,1n)),R.held(xs,Nat.add(at,2n)),R.held(xs,Nat.add(at,3n)),
          R.held(xs,Nat.add(at,4n)),R.held(xs,Nat.add(at,5n)),R.held(xs,Nat.add(at,6n)),R.held(xs,Nat.add(at,7n)),v) :
        {go == S.choose(S.bit(more),_,end) : S.Value}
      %L.gathered(p,xs,at) :
        {go == S.choose(S.bit(more),S.seq(_,G.execute(again(i,xs),G.Bind{15n,_,env},p)),end) : S.Value}
      %finished(env,p,xs,s,r,at,e0,e1,e13,h) : {go == block_form(i,xs,env,p,data,S.word(at),S.word(limit),_) : S.Value}
      %e1 : {go == block_form(i,xs,env,p,_,S.word(at),S.word(limit),stop) : S.Value}
      %e13 : {go == block_form(i,xs,env,p,G.lookup(env,1n),_,S.word(limit),stop) : S.Value}
      %bound(env,r,xs,limit,outer) : {go == block_form(i,xs,env,p,G.lookup(env,1n),G.lookup(env,13n),_,stop) : S.Value}
      block_split(i,xs,env,p)

# The whole function, from the record that already holds the length.
def begin(+code: G.Expr, +p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, x: S.Value) -> S.Value:
  S.chain(x,+v => S.bind(S.member(v,0n),+a => S.bind(S.member(v,1n),+b => S.bind(S.member(v,2n),+c =>
    S.bind(S.member(v,3n),+d => S.bind(S.member(v,4n),+k => S.bind(S.word(0n),+at =>
    S.bind(S.calculate(S.Minus{},False{},p,S.word(S.count(xs)),S.word(8n)),+limit =>
      G.execute(code,
        G.Bind{14n,limit,G.Bind{13n,at,G.Bind{12n,k,G.Bind{11n,d,G.Bind{10n,c,G.Bind{9n,b,G.Bind{8n,a,G.Bind{0n,v,env}}}}}}}},p)))))))))

def ready(+env: G.Env, s: T.Sponge, +limit: S.Value) -> G.Env:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      G.Bind{14n,limit,G.Bind{13n,S.word(0n),G.Bind{12n,S.word(k),G.Bind{11n,S.word(d),G.Bind{10n,S.word(c),
        G.Bind{9n,S.word(b),G.Bind{8n,S.word(a),G.Bind{0n,S.Good{T.record(T.Lanes{a,b,c,d,k})},env}}}}}}}}

def opened_code(+code: G.Expr, +p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, +s: T.Sponge, +limit: S.Value) -> S.Value:
  S.seq(limit,G.execute(code,ready(env,s,limit),p))

def started(+p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, +s: T.Sponge, +limit: S.Value) -> S.Value:
  opened_code(G.descend(1n+S.count(xs),0n,expanded(xs)),p,xs,env,s,limit)

def begin_words(+code: G.Expr, +p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, +s: T.Sponge) ->
  {begin(code,p,xs,env,S.Good{T.record(s)}) == opened_code(code,p,xs,env,s,S.calculate(S.Minus{},False{},p,S.word(S.count(xs)),S.word(8n))) : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

def ready_outer(+env: G.Env, +s: T.Sponge, +xs: List<&2,Nat>, +limit: Nat, +e1: At(env,1n,S.view(xs))) ->
  Outer(ready(env,s,S.word(limit)),s,xs,limit):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      +record : S.Value = S.Good{T.record(T.Lanes{a,b,c,d,k})}
      %Equal.sym(S.Value,G.lookup(env,1n),S.view(xs),e1) :
        {[record,_,S.word(limit)] == [record,S.view(xs),S.word(limit)] : List<&2,S.Value>}
      {==}

def ready_holds(+env: G.Env, +s: T.Sponge, +limit: Nat) -> Holds(ready(env,s,S.word(limit)),s):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

def ready_at(+env: G.Env, +s: T.Sponge, +limit: Nat) -> At(ready(env,s,S.word(limit)),13n,S.word(0n)):
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}

def limited(+code: G.Expr, +p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, +s: T.Sponge, +limit: Nat, +ok: Bool) ->
  {opened_code(code,p,xs,env,s,S.choose(S.bit(ok),S.word(limit),S.Fault{})) ==
    S.choose(S.bit(ok),G.execute(code,ready(env,s,S.word(limit)),p),S.Fault{}) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def run_words(+p: S.Policy, +xs: List<&2,Nat>, +env: G.Env, +s: T.Sponge, +limit: Nat, +ok: Bool, +e1: At(env,1n,S.view(xs))) ->
  {started(p,xs,env,s,S.choose(S.bit(ok),S.word(limit),S.Fault{})) ==
    S.choose(S.bit(ok),R.blocks(1n+S.count(xs),1n+S.count(xs),p,xs,limit,s,0n),S.Fault{}) : S.Value}:
  +loop = G.descend(1n+S.count(xs),0n,expanded(xs))
  %walk(1n+S.count(xs),ready(env,s,S.word(limit)),p,xs,s,s,limit,0n,ready_outer(env,s,xs,limit,e1),ready_holds(env,s,limit),ready_at(env,s,limit)) :
    {started(p,xs,env,s,S.choose(S.bit(ok),S.word(limit),S.Fault{})) == S.choose(S.bit(ok),_,S.Fault{}) : S.Value}
  limited(loop,p,xs,env,s,limit,ok)

# The whole body. The absorbed word and the expanded loops stay open.
def whole_code(+word: G.Expr, +loop: G.Expr) -> G.Expr:
  G.Block{G.Let{0n,G.Call{1n,G.Let{2n,G.Name{0n},G.Let{3n,G.Length{G.Name{1n}},word}}},
    G.Let{8n,G.Member{0n,0n},G.Let{9n,G.Member{0n,1n},G.Let{10n,G.Member{0n,2n},G.Let{11n,G.Member{0n,3n},G.Let{12n,G.Member{0n,4n},
    G.Let{13n,G.Integer{0n},G.Let{14n,G.Compute{S.Minus{},False{},G.Length{G.Name{1n}},G.Integer{8n}},G.Expanded{loop}}}}}}}}}}

def whole_named(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>) ->
  {whole_code(Q.body1(),G.descend(1n+S.count(xs),0n,expanded(xs))) == G.prepare(Q.tree(),Q.inputs(a,b,c,d,k,xs)) : G.Expr}:
  {==}

def whole_shape(+word: G.Expr, +loop: G.Expr, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>, +p: S.Policy) ->
  {G.execute(whole_code(word,loop),Q.inputs(a,b,c,d,k,xs),p) ==
    begin(loop,p,xs,Q.inputs(a,b,c,d,k,xs),G.execute(word,G.Bind{3n,S.word(S.count(xs)),
      G.Bind{2n,S.Good{T.record(T.Lanes{a,b,c,d,k})},Q.inputs(a,b,c,d,k,xs)}},p)) : S.Value}:
  {==}

def evaluated(+code: G.Expr, +env: G.Env, +p: S.Policy, +ready: G.Expr, +v: S.Value,
              name: {ready == G.prepare(code,env) : G.Expr}, ok: {G.execute(ready,env,p) == v : S.Value}) ->
  {G.eval(code,env,p) == v : S.Value}:
  %name : {G.execute(_,env,p) == v : S.Value}
  ok

def hashed_tree(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>, +p: S.Policy, +loop: G.Expr) ->
  {G.execute(whole_code(Q.body1(),loop),Q.inputs(a,b,c,d,k,xs),p) ==
    begin(loop,p,xs,Q.inputs(a,b,c,d,k,xs),S.Good{T.record(T.feed(T.Lanes{a,b,c,d,k},S.count(xs)))}) : S.Value}:
  +env = Q.inputs(a,b,c,d,k,xs)
  %source_word(T.Lanes{a,b,c,d,k},S.count(xs),env,p) :
    {G.execute(whole_code(Q.body1(),loop),env,p) == begin(loop,p,xs,env,_) : S.Value}
  whole_shape(Q.body1(),loop,a,b,c,d,k,xs,p)

def text_input(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>) -> At(Q.inputs(a,b,c,d,k,xs),1n,S.view(xs)):
  {==}

def tree(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>, +p: S.Policy) ->
  {G.eval(Q.tree(),Q.inputs(a,b,c,d,k,xs),p) == R.whole(1n+S.count(xs),p,xs,T.Lanes{a,b,c,d,k}) : S.Value}:
  +s : T.Sponge = T.Lanes{a,b,c,d,k}
  +n = S.count(xs)
  +t = T.feed(s,n)
  +env = Q.inputs(a,b,c,d,k,xs)
  +loop = G.descend(1n+S.count(xs),0n,expanded(xs))
  +code = whole_code(Q.body1(),loop)
  +go = G.execute(code,env,p)
  evaluated(Q.tree(),env,p,code,R.whole(1n+S.count(xs),p,xs,s),whole_named(a,b,c,d,k,xs),
    %run_words(p,xs,env,t,S.difference(64n,n,8n),R.room(p,n),text_input(a,b,c,d,k,xs)) : {go == _ : S.Value}
    %last_block(p,n) : {go == started(p,xs,env,t,_) : S.Value}
    %begin_words(loop,p,xs,env,t) : {go == _ : S.Value}
    hashed_tree(a,b,c,d,k,xs,p,loop))

def translation(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>) ->
  {Model.run(a,b,c,d,k,xs) == G.eval(Q.tree(),Q.inputs(a,b,c,d,k,xs),S.Exact{}) : S.Value}:
  +out = R.whole(1n+S.count(xs),S.Exact{},xs,T.Lanes{a,b,c,d,k})
  +code = G.eval(Q.tree(),Q.inputs(a,b,c,d,k,xs),S.Exact{})
  Equal.trans(S.Value,Model.run(a,b,c,d,k,xs),out,code,model(a,b,c,d,k,xs),Equal.sym(S.Value,code,out,tree(a,b,c,d,k,xs,S.Exact{})))

def Laws.absorb_bytes(a,b,c,d,words,xs,allowed):
  +s : T.Sponge = T.Lanes{a,b,c,d,words}
  +clear = Y.sign(Z.high(63n,S.count(xs)),S.count(xs),allowed)
  %Equal.sym(S.Value,Model.run(a,b,c,d,words,xs),R.whole(1n+S.count(xs),S.Exact{},xs,s),model(a,b,c,d,words,xs)) :
    {_ == S.Good{T.record(T.bytes(xs,s))} : S.Value}
  K.whole(xs,s,clear,K.space(63n,S.count(xs),clear,{==}))

def Safety.total(a,b,c,d,words,xs,allowed):
  (T.record(T.bytes(xs,T.Lanes{a,b,c,d,words})),Laws.absorb_bytes(a,b,c,d,words,xs,allowed))

def Safety.satisfiable():
  (0n,0n,0n,0n,0n,Nil{},{==})
