import Base
import ./Bits.bend as B
import ./CacheRound.bend as C
import ./CacheSteps.bend as U
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeLoad.bend as L
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./SpongeWindow.bend as V
import ./Wasm.bend as W

# The model of cache_sp_bytes follows the loops in SpongeRun. The same
# generated names occur in every function that calls it.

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

# One trip of each loop in the model, with its load as a separate value.
def model_tail(+n: Nat, +s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +k: S.Value,
               +limit: S.Value, +at: S.Value, +word: S.Value, +shift: S.Value, +x: S.Value) -> S.Value:
  +p : S.Policy = S.Exact{}
  S.bind(L.fold(p,word,x,S.apply(~S.narrow,S.word(6n),shift)),+word =>
    S.bind(S.binary(S.WrapAdd{64n},p,shift,S.word(8n)),+shift =>
    S.bind(at,+at => Model.loop420270(n,S.Good{T.record(s)},V.part(lo,xs,text),a,b,c,d,k,at,limit,word,shift))))

def tail_step(+n: Nat, +s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +k: S.Value,
              +limit: S.Value, +at: Nat, +word: Nat, +shift: Nat, +held: Bool, +x: Nat, +fits: Bool) ->
  {model_tail(n,s,xs,lo,text,a,b,c,d,k,limit,S.checked(fits,at),S.word(word),S.word(shift),L.byte(held,x)) ==
    S.choose(S.bit(held),S.choose(S.bit(fits),Model.loop420270(n,S.Good{T.record(s)},V.part(lo,xs,text),a,b,c,d,k,S.word(at),limit,
      S.word(R.place(B.low(6n,shift),word,x)),S.word(S.sum(64n,shift,8n))),S.Fault{}),S.Fault{}) : S.Value}:
  match held fits:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def modeled(+n: Nat, +s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +ok: V.Cut(lo,xs,text), +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +k: S.Value,
            +limit: S.Value, +at: Nat, +word: Nat, +shift: Nat) ->
  {Model.loop420270(n,S.Good{T.record(s)},V.part(lo,xs,text),a,b,c,d,k,S.word(at),limit,S.word(word),S.word(shift)) ==
    R.tail(n,S.Exact{},xs,s,at,word,shift) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +i:
      +more = Cmp.is_lt(Z.compare(at,S.count(xs)))
      +go = Model.loop420270(1n+i,S.Good{T.record(s)},V.part(lo,xs,text),a,b,c,d,k,S.word(at),limit,S.word(word),S.word(shift))
      +held = R.held(xs,at)
      +fits = S.safe(S.Plus{},63n,at,1n)
      +next = S.sum(64n,at,1n)
      %modeled(i,s,xs,lo,text,ok,a,b,c,d,k,limit,next,R.place(B.low(6n,shift),word,W.byte(xs,at)),S.sum(64n,shift,8n)) :
        {go == S.choose(S.bit(more),S.choose(S.bit(held),S.choose(S.bit(fits),_,S.Fault{}),S.Fault{}),S.Good{T.record(T.feed(s,word))}) : S.Value}
      %tail_step(i,s,xs,lo,text,a,b,c,d,k,limit,next,word,shift,held,W.byte(xs,at),fits) :
        {go == S.choose(S.bit(more),_,S.Good{T.record(T.feed(s,word))}) : S.Value}
      %V.checked(lo,xs,text,ok,at) :
        {go == S.choose(S.bit(more),model_tail(i,s,xs,lo,text,a,b,c,d,k,limit,S.checked(fits,next),S.word(word),S.word(shift),_),
          S.Good{T.record(T.feed(s,word))}) : S.Value}
      %model_word(s,word) :
        {go == S.choose(S.bit(more),model_tail(i,s,xs,lo,text,a,b,c,d,k,limit,S.checked(fits,next),S.word(word),S.word(shift),L.load(V.part(lo,xs,text),S.word(at))),_) : S.Value}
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

def looped(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, s: T.Sponge, +limit: Nat, +at: Nat) -> S.Value:
  match s:
    case T.Lanes{a,b,c,d,k}:
      Model.loop420210(n,S.Good{T.record(r)},V.part(lo,xs,text),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(at),S.word(limit))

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

def mixed(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +limit: Nat, +at: Nat, +v: Nat) ->
  {model_block(n,S.Good{T.record(r)},V.part(lo,xs,text),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(limit),S.word(at),S.word(v)) ==
    looped(n,r,xs,lo,text,T.feed(T.Lanes{a,b,c,d,k},v),limit,at) : S.Value}:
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
  +v1 = V.part(lo,xs,text)
  +v8 = S.word(limit)
  +go = model_block(n,v0,v1,S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),v8,S.word(at),S.word(v))
  %Equal.sym(T.Sponge,T.feed(T.Lanes{a,b,c,d,k},v),lanes(a,b,c,d,k,v),fed_lanes(a,b,c,d,k,v)) :
    {go == looped(n,r,xs,lo,text,_,limit,at) : S.Value}
  %model_step3(n,v0,v1,v8,v12,v16,v17,v18,k,at,v) : {go == _ : S.Value}
  %model_step2(True{},n,v0,v1,v8,v13,v14,v15,v12,k,at,v) : {go == _ : S.Value}
  %model_step1(True{},n,v0,v1,v8,v10,v11,v12,c,k,at,v) : {go == _ : S.Value}
  model_step0(True{},n,v0,v1,v8,a,b,c,d,k,at,v)

def values(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, s: T.Sponge, +limit: Nat, +at: S.Value, +v: S.Value) -> S.Value:
  match s:
    case T.Lanes{a,b,c,d,k}:
      model_block(n,S.Good{T.record(r)},V.part(lo,xs,text),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(limit),at,v)

def moved(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +s: T.Sponge, +limit: Nat, +at: Nat, +fits: Bool, +v: Nat) ->
  {values(n,r,xs,lo,text,s,limit,S.checked(fits,at),S.word(v)) ==
    S.choose(S.bit(fits),looped(n,r,xs,lo,text,T.feed(s,v),limit,at),S.Fault{}) : S.Value}:
  match s fits:
    case T.Lanes{+a,+b,+c,+d,+k} False{}: {==}
    case T.Lanes{+a,+b,+c,+d,+k} True{}: mixed(n,r,xs,lo,text,a,b,c,d,k,limit,at,v)

def missing(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +s: T.Sponge, +limit: Nat, +at: S.Value,
            +i: Bool, +j: Bool, +k: Bool, +l: Bool, +m: Bool, +o: Bool, +q: Bool, +t: Bool, +v: Nat) ->
  {S.seq(L.nested(i,j,k,l,m,o,q,t,S.word(v)),values(n,r,xs,lo,text,s,limit,at,L.nested(i,j,k,l,m,o,q,t,S.word(v)))) ==
    L.nested(i,j,k,l,m,o,q,t,values(n,r,xs,lo,text,s,limit,at,S.word(v))) : S.Value}:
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
def stored(+r: T.Sponge, +s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +limit: Nat, +at: Nat) -> S.Value:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.count(xs)))),
        Model.loop420270(1n+S.count(xs),S.Good{T.record(s)},V.part(lo,xs,text),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),
          S.word(at),S.word(limit),S.word(0n),S.word(0n)),S.Good{T.record(s)})

def rest(+r: T.Sponge, +s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +ok: V.Cut(lo,xs,text), +limit: Nat, +at: Nat) ->
  {stored(r,s,xs,lo,text,limit,at) == R.finish(1n+S.count(xs),S.Exact{},xs,s,at) : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      +full : T.Sponge = T.Lanes{a,b,c,d,k}
      %modeled(1n+S.count(xs),full,xs,lo,text,ok,S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(limit),at,0n,0n) :
        {stored(r,full,xs,lo,text,limit,at) == S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.count(xs)))),_,S.Good{T.record(full)}) : S.Value}
      {==}

def turned(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +s: T.Sponge, +limit: Nat, +at: Nat) ->
  {looped(1n+n,r,xs,lo,text,s,limit,at) == S.choose(S.bit(Cmp.is_le(Z.compare(at,limit))),
    S.seq(L.block(S.Exact{},V.part(lo,xs,text),S.word(at)),values(n,r,xs,lo,text,s,limit,
      S.checked(S.safe(S.Plus{},63n,at,8n),S.sum(64n,at,8n)),L.block(S.Exact{},V.part(lo,xs,text),S.word(at)))),
    stored(r,s,xs,lo,text,limit,at)) : S.Value}:
  match r s:
    case T.Lanes{+a,+b,+c,+d,+k} T.Lanes{+e,+f,+g,+h,+l}: {==}

def modeled_blocks(+n: Nat, +r: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +ok: V.Cut(lo,xs,text), +s: T.Sponge, +limit: Nat, +at: Nat) ->
  {looped(n,r,xs,lo,text,s,limit,at) == R.blocks(n,1n+S.count(xs),S.Exact{},xs,limit,s,at) : S.Value}:
  match n s:
    case 0n T.Lanes{a,b,c,d,k}: {==}
    case 1n+ +i +s:
      +go = looped(1n+i,r,xs,lo,text,s,limit,at)
      +more = Cmp.is_le(Z.compare(at,limit))
      +fits = S.safe(S.Plus{},63n,at,8n)
      +next = S.sum(64n,at,8n)
      +v = R.block(xs,at)
      +end = R.finish(1n+S.count(xs),S.Exact{},xs,s,at)
      +step = S.checked(fits,next)
      %modeled_blocks(i,r,xs,lo,text,ok,T.feed(s,v),limit,next) :
        {go == S.choose(S.bit(more),R.every(xs,at,S.choose(S.bit(fits),_,S.Fault{})),end) : S.Value}
      %moved(i,r,xs,lo,text,s,limit,next,fits,v) : {go == S.choose(S.bit(more),R.every(xs,at,_),end) : S.Value}
      %missing(i,r,xs,lo,text,s,limit,step,R.held(xs,at),R.held(xs,Nat.add(at,1n)),R.held(xs,Nat.add(at,2n)),R.held(xs,Nat.add(at,3n)),
          R.held(xs,Nat.add(at,4n)),R.held(xs,Nat.add(at,5n)),R.held(xs,Nat.add(at,6n)),R.held(xs,Nat.add(at,7n)),v) :
        {go == S.choose(S.bit(more),_,end) : S.Value}
      %V.gathered(S.Exact{},lo,xs,text,ok,at) :
        {go == S.choose(S.bit(more),S.seq(_,values(i,r,xs,lo,text,s,limit,step,_)),end) : S.Value}
      %rest(r,s,xs,lo,text,ok,limit,at) :
        {go == S.choose(S.bit(more),S.seq(L.block(S.Exact{},V.part(lo,xs,text),S.word(at)),
          values(i,r,xs,lo,text,s,limit,step,L.block(S.Exact{},V.part(lo,xs,text),S.word(at)))),_) : S.Value}
      turned(i,r,xs,lo,text,s,limit,at)

def opened(+n: Nat, +s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +limit: S.Value) -> S.Value:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}:
      S.bind(limit,+limit => Model.loop420210(n,S.Good{T.record(s)},V.part(lo,xs,text),S.word(a),S.word(b),S.word(c),S.word(d),S.word(k),S.word(0n),limit))

def entered(+s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, +ok: V.Cut(lo,xs,text), +fits: Bool, +limit: Nat) ->
  {opened(1n+S.count(xs),s,xs,lo,text,S.checked(fits,limit)) ==
    S.choose(S.bit(fits),R.blocks(1n+S.count(xs),1n+S.count(xs),S.Exact{},xs,limit,s,0n),S.Fault{}) : S.Value}:
  match s fits:
    case T.Lanes{+a,+b,+c,+d,+k} False{}: {==}
    case T.Lanes{+a,+b,+c,+d,+k} True{}:
      +full : T.Sponge = T.Lanes{a,b,c,d,k}
      modeled_blocks(1n+S.count(xs),full,xs,lo,text,ok,full,limit,0n)

def called(+s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>, x: S.Value) -> S.Value:
  S.chain(x,+v0 => S.bind(S.member(v0,0n),+v2 => S.bind(S.member(v0,1n),+v3 => S.bind(S.member(v0,2n),+v4 =>
    S.bind(S.member(v0,3n),+v5 => S.bind(S.member(v0,4n),+v6 => S.bind(S.word(0n),+v7 =>
    S.bind(S.calculate(S.Minus{},False{},S.Exact{},S.word(S.count(xs)),S.word(8n)),+v8 =>
      Model.loop420210(1n+S.count(xs),v0,V.part(lo,xs,text),v2,v3,v4,v5,v6,v7,v8)))))))))

def unpacked(+s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +text: List<&2,Nat>) ->
  {called(s,xs,lo,text,S.Good{T.record(s)}) ==
    opened(1n+S.count(xs),s,xs,lo,text,S.checked(S.safe(S.Minus{},63n,S.count(xs),8n),S.difference(64n,S.count(xs),8n))) : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: {==}
# The whole callee, on any part of a text.
def absorbs(+s: T.Sponge, +xs: List<&2,Nat>, +lo: Nat, +data: List<&2,Nat>, +ok: V.Cut(lo,xs,data)) ->
  {Model.fn420009(S.Good{T.record(s)},V.part(lo,xs,data)) == R.whole(1n+S.count(xs),S.Exact{},xs,s) : S.Value}:
  +n = S.count(xs)
  +t = T.feed(s,n)
  +go = Model.fn420009(S.Good{T.record(s)},V.part(lo,xs,data))
  %entered(t,xs,lo,data,ok,S.safe(S.Minus{},63n,n,8n),S.difference(64n,n,8n)) : {go == _ : S.Value}
  %unpacked(t,xs,lo,data) : {go == _ : S.Value}
  %model_word(s,n) : {go == called(t,xs,lo,data,_) : S.Value}
  {==}
