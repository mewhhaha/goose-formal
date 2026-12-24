import Base
import ./Bits.bend as B
import ./Bounds.bend as Bounds
import ./Capture.bend as C
import ./Goose.bend as G
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./FieldReads.bend as N
import ./FieldBytes.bend as Y
import ./FieldTree.bend as V
import ./FieldCode.bend as X
import ./FieldWords.bend as M
import ./PROOF.bend as Proof
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./Target.bend as Target
import ./Token.bend as K
import ./Wasm.bend as W

def none(n: Nat) -> {G.larger(n,0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

# The loops walk the text that the token spans.
def part(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+i: Nat) -> S.Value:
  Proof.slice(text,Proof.token(tokens,Proof.entry(nodes,i)))

def met(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {G.trips(C.tree(),C.inputs(nodes,tokens,text,canon,a,b,c,d,k,n)) ==
   G.larger(G.larger(S.visits(part(nodes,tokens,text,S.bits64(n))),0n),0n) : Nat}:
  {==}

def trips(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat) ->
  {G.trips(C.tree(),C.inputs(nodes,tokens,text,canon,a,b,c,d,k,n)) == S.visits(part(nodes,tokens,text,S.bits64(n))) : Nat}:
  +v = S.visits(part(nodes,tokens,text,S.bits64(n)))
  +t = G.trips(C.tree(),C.inputs(nodes,tokens,text,canon,a,b,c,d,k,n))
  Equal.trans(Nat,t,G.larger(G.larger(v,0n),0n),v,met(nodes,tokens,text,canon,a,b,c,d,k,n),
    Equal.trans(Nat,G.larger(G.larger(v,0n),0n),G.larger(v,0n),v,none(G.larger(v,0n)),none(v)))

# With every bound met, that is one more than the bytes of the token.
def entry(b: Bool,+x: Nat,ok: Bounds.Truth(b)) -> {S.widen32(S.within(b,S.word(x))) == S.word(L.wide(x)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def row(b: Bool,+r: List<&2,Nat>,ok: Bounds.Truth(b)) -> {S.within(b,S.Good{S.Row{r}}) == S.Good{S.Row{r}} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def spans(hi: Bool,lo: Bool,+n: Nat,+at: Nat,+text: List<&2,Nat>,yes: Bounds.Truth(hi),also: Bounds.Truth(lo)) ->
  {S.visits(S.within(hi,S.within(lo,S.Good{S.View{at,n,text}}))) == 1n+n : Nat}:
  match hi lo:
    case True{} True{}: {==}
    case True{} False{}: match also:
    case False{} True{}: match yes:
    case False{} False{}: match yes:

def limited(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+i: Nat,
    inside: Bounds.Truth(Nat.is_lt(i,S.rows(nodes))),
    known: Bounds.Truth(Nat.is_lt(L.wide(S.cell(S.row_at(nodes,i),3n)),S.rows(tokens))),
    +hi: {Nat.is_le(K.stop(S.row_at(tokens,L.wide(S.cell(S.row_at(nodes,i),3n)))),S.count(text)) == True{} : Bool},
    +lo: {Nat.is_le(K.start(S.row_at(tokens,L.wide(S.cell(S.row_at(nodes,i),3n)))),K.stop(S.row_at(tokens,L.wide(S.cell(S.row_at(nodes,i),3n))))) == True{} : Bool}) ->
  {S.visits(part(nodes,tokens,text,i)) == 1n+S.count(L.piece(text,S.row_at(tokens,L.wide(S.cell(S.row_at(nodes,i),3n))))) : Nat}:
  +x = S.cell(S.row_at(nodes,i),3n)
  +y = L.wide(x)
  +r = S.row_at(tokens,y)
  +size = S.count(L.piece(text,r))
  +le = Nat.is_le(K.stop(r),S.count(text))
  +go = Nat.is_le(K.start(r),K.stop(r))
  %Equal.sym(S.Value,S.widen32(S.within(Nat.is_lt(i,S.rows(nodes)),S.word(x))),S.word(y),entry(Nat.is_lt(i,S.rows(nodes)),x,inside)) :
    {S.visits(Proof.slice(text,Proof.token(tokens,_))) == 1n+size : Nat}
  %Equal.sym(S.Value,S.within(Nat.is_lt(y,S.rows(tokens)),S.Good{S.Row{r}}),S.Good{S.Row{r}},row(Nat.is_lt(y,S.rows(tokens)),r,known)) :
    {S.visits(Proof.slice(text,_)) == 1n+size : Nat}
  %Equal.sym(Nat,size,Nat.sub(K.stop(r),K.start(r)),Y.counted(text,r,Y.truth(le,hi),Y.truth(go,lo))) :
    {S.visits(Proof.slice(text,S.Good{S.Row{r}})) == 1n+_ : Nat}
  spans(le,go,Nat.sub(K.stop(r),K.start(r)),K.start(r),text,Y.truth(le,hi),Y.truth(go,lo))

# The machine's answer is the hash; the source puts it in the caller's record.
def put(v: S.Value) -> S.Value: S.put(0n,v,S.blank())

def stored(v: S.Value,h: H.State) -> {put(v) == H.store(v,H.parent(h)) : S.Value}:
  match v h:
    case S.Good{x} H.Hash{a,b,c,d,k}: {==}
    case S.Fault{} H.Hash{a,b,c,d,k}: {==}

def checked(b: Bool,+v: S.Value,+w: S.Value,same: {b == True{} : Bool} -> {put(v) == w : S.Value}) ->
  {put(S.within(b,v)) == S.within(b,w) : S.Value}:
  match b:
    case True{}: same({==})
    case False{}: {==}

def branched(c: Bool,+h: H.State,+v: S.Value,+w: S.Value,same: {put(v) == w : S.Value}) ->
  {put(Bool.pick(S.Value,c,S.Good{H.atom(h)},v)) == Bool.pick(S.Value,c,H.parent(h),w) : S.Value}:
  match c:
    case True{}: {==}
    case False{}: same

def sided(lo: Cmp,hi: Cmp,+a: S.Value,+b: S.Value) ->
  {Bool.pick(S.Value,Bool.or(Cmp.is_lt(lo),Cmp.is_ge(hi)),a,b) == S.choose(Proof.outside(lo,hi),a,b) : S.Value}:
  match lo hi:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def turned(c: Cmp,+a: S.Value,+b: S.Value) ->
  {Bool.pick(S.Value,Cmp.is_ge(c),a,b) == S.choose(S.bit(Cmp.is_lt(c)),b,a) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def ranged(low: Cmp,high: Cmp,+a: S.Value,+b: S.Value) ->
  {Bool.pick(S.Value,Cmp.is_lt(low),a,Bool.pick(S.Value,Cmp.is_ge(high),a,b)) ==
   S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(low)),S.bit(Cmp.is_lt(high))),b,a) : S.Value}:
  match low high:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def rule(+m: Nat) -> Proof.Rule: Proof.Plain{S.Modulo{m}}

def Enough(-inside: Bool,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+z: Nat,+l: Nat) -> Type:
  {inside == True{} : Bool} -> {Nat.is_lt(z,S.rows(tokens)) == True{} : Bool} ->
    @+hi:{Nat.is_le(K.stop(S.row_at(tokens,z)),S.count(text)) == True{} : Bool} ->
    @+lo:{Nat.is_le(K.start(S.row_at(tokens,z)),K.stop(S.row_at(tokens,z))) == True{} : Bool} ->
      {l == 1n+S.count(L.piece(text,S.row_at(tokens,z))) : Nat}

def absorbed(+text: List<&2,Nat>,+r: List<&2,Nat>,+h: H.State,+m: Nat,+l: Nat,size: {l == 1n+S.count(L.piece(text,r)) : Nat}) ->
  {put(R.whole(l,S.Modulo{m},L.piece(text,r),L.sponge(h))) == H.store(Proof.absorbing(rule(m),L.piece(text,r),L.sponge(h)),H.parent(h)) : S.Value}:
  %Equal.sym(Nat,l,1n+S.count(L.piece(text,r)),size) :
    {put(R.whole(_,S.Modulo{m},L.piece(text,r),L.sponge(h))) == H.store(Proof.absorbing(rule(m),L.piece(text,r),L.sponge(h)),H.parent(h)) : S.Value}
  stored(R.whole(1n+S.count(L.piece(text,r)),S.Modulo{m},L.piece(text,r),L.sponge(h)),h)

def bytes(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+z: Nat,+m: Nat,+l: Nat,
    enough: Enough(True{},tokens,text,z,l)) ->
  {put(S.within(Nat.is_lt(z,S.rows(tokens)),S.within(Nat.is_le(K.stop(S.row_at(tokens,z)),S.count(text)),
      S.within(Nat.is_le(K.start(S.row_at(tokens,z)),K.stop(S.row_at(tokens,z))),R.whole(l,S.Modulo{m},L.piece(text,S.row_at(tokens,z)),L.sponge(h)))))) ==
   Proof.found(rule(m),tokens,text,h,z) : S.Value}:
  +r = S.row_at(tokens,z)
  +le = Nat.is_le(K.stop(r),S.count(text))
  +go = Nat.is_le(K.start(r),K.stop(r))
  +v = R.whole(l,S.Modulo{m},L.piece(text,r),L.sponge(h))
  +w = H.store(Proof.absorbing(rule(m),L.piece(text,r),L.sponge(h)),H.parent(h))
  checked(Nat.is_lt(z,S.rows(tokens)),S.within(le,S.within(go,v)),S.within(le,S.within(go,w)),
    known => checked(le,S.within(go,v),S.within(go,w),
      hi => checked(go,v,w,lo => absorbed(text,r,h,m,l,enough({==},known,hi,lo)))))

# The three branches of the source around the bytes.
def looked(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+x: Nat,inside: Bool,+z: Nat,+m: Nat,+v: S.Value,
    same: {inside == True{} : Bool} -> {put(v) == Proof.found(rule(m),tokens,text,h,z) : S.Value}) ->
  {put(Bool.pick(S.Value,Cmp.is_ge(Z.compare(x,0n)),S.Good{H.atom(h)},S.within(inside,
      Bool.pick(S.Value,Cmp.is_lt(Z.compare(z,0n)),S.Good{H.atom(h)},Bool.pick(S.Value,Cmp.is_ge(Z.compare(z,S.rows(tokens))),S.Good{H.atom(h)},v))))) ==
   Proof.looked(Proof.found(rule(m),tokens,text,h,z),S.rows(tokens),h,x,inside,z) : S.Value}:
  +inside = inside
  +low = Z.compare(z,0n)
  +high = Z.compare(z,S.rows(tokens))
  +sign = Z.compare(x,0n)
  +w = Proof.found(rule(m),tokens,text,h,z)
  +p = H.parent(h)
  +past : S.Value = Bool.pick(S.Value,Cmp.is_ge(high),S.Good{H.atom(h)},v)
  +read : S.Value = Bool.pick(S.Value,Cmp.is_lt(low),S.Good{H.atom(h)},past)
  +known : S.Value = S.choose(Proof.present(z,S.rows(tokens)),w,p)
  Equal.trans(S.Value,put(Bool.pick(S.Value,Cmp.is_ge(sign),S.Good{H.atom(h)},S.within(inside,read))),
    Bool.pick(S.Value,Cmp.is_ge(sign),p,S.within(inside,known)),S.choose(S.bit(Cmp.is_lt(sign)),S.within(inside,known),p),
    branched(Cmp.is_ge(sign),h,S.within(inside,read),S.within(inside,known),
      checked(inside,read,known,ok => Equal.trans(S.Value,put(read),Bool.pick(S.Value,Cmp.is_lt(low),p,Bool.pick(S.Value,Cmp.is_ge(high),p,w)),known,
        branched(Cmp.is_lt(low),h,past,Bool.pick(S.Value,Cmp.is_ge(high),p,w),branched(Cmp.is_ge(high),h,v,w,same(ok))),
        ranged(low,high,p,w)))),
    turned(sign,p,S.within(inside,known)))

def entered(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +h: H.State,+i: Nat,+r: Nat,+p: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat) -> M.Entry:
  M.Inputs{M.Tables{nodes,tokens,text,canon},h,i,r,p,d0,d1,d2,d3}

def answer(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +h: H.State,+i: Nat,+m: Nat,+l: Nat) -> S.Value:
  +x = L.wide(S.cell(S.row_at(canon,i),0n))
  +z = L.wide(S.cell(S.row_at(nodes,i),3n))
  +g = H.absorb(h,H.Cell{x})
  +r = S.row_at(tokens,z)
  Bool.pick(S.Value,Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(canon)))),S.Good{H.atom(H.absorb(h,H.Ones{}))},
    S.within(Nat.is_lt(i,S.rows(canon)),Bool.pick(S.Value,Cmp.is_ge(Z.compare(x,0n)),S.Good{H.atom(g)},S.within(Nat.is_lt(i,S.rows(nodes)),
      Bool.pick(S.Value,Cmp.is_lt(Z.compare(z,0n)),S.Good{H.atom(g)},Bool.pick(S.Value,Cmp.is_ge(Z.compare(z,S.rows(tokens))),S.Good{H.atom(g)},
        S.within(Nat.is_lt(z,S.rows(tokens)),S.within(Nat.is_le(K.stop(r),S.count(text)),
          S.within(Nat.is_le(K.start(r),K.stop(r)),R.whole(l,S.Modulo{m},L.piece(text,r),L.sponge(g)))))))))))

def agrees(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +h: H.State,+i: Nat,+m: Nat) ->
  {put(answer(nodes,tokens,text,canon,h,i,m,S.visits(part(nodes,tokens,text,i)))) == Proof.result(rule(m),nodes,tokens,text,canon,h,i) : S.Value}:
  +l = S.visits(part(nodes,tokens,text,i))
  +x = L.wide(S.cell(S.row_at(canon,i),0n))
  +z = L.wide(S.cell(S.row_at(nodes,i),3n))
  +g = H.absorb(h,H.Cell{x})
  +o = H.absorb(h,H.Ones{})
  +r = S.row_at(tokens,z)
  +lo = Z.compare(i,0n)
  +hi = Z.compare(i,S.rows(canon))
  +first = Nat.is_lt(i,S.rows(canon))
  +inside = Nat.is_lt(i,S.rows(nodes))
  +v : S.Value = S.within(Nat.is_lt(z,S.rows(tokens)),S.within(Nat.is_le(K.stop(r),S.count(text)),
    S.within(Nat.is_le(K.start(r),K.stop(r)),R.whole(l,S.Modulo{m},L.piece(text,r),L.sponge(g)))))
  +wide : S.Value = Bool.pick(S.Value,Cmp.is_ge(Z.compare(x,0n)),S.Good{H.atom(g)},S.within(inside,
    Bool.pick(S.Value,Cmp.is_lt(Z.compare(z,0n)),S.Good{H.atom(g)},Bool.pick(S.Value,Cmp.is_ge(Z.compare(z,S.rows(tokens))),S.Good{H.atom(g)},v))))
  +out = Proof.looked(Proof.found(rule(m),tokens,text,g,z),S.rows(tokens),g,x,inside,z)
  +gone = Bool.or(Cmp.is_lt(lo),Cmp.is_ge(hi))
  Equal.trans(S.Value,put(Bool.pick(S.Value,gone,S.Good{H.atom(o)},S.within(first,wide))),
    Bool.pick(S.Value,gone,H.parent(o),S.within(first,out)),Proof.result(rule(m),nodes,tokens,text,canon,h,i),
    branched(gone,o,S.within(first,wide),S.within(first,out),
      checked(first,wide,out,ok => looked(tokens,text,g,x,inside,z,m,v,
        near => bytes(tokens,text,g,z,m,l,same => known => above => below =>
          limited(nodes,tokens,text,i,Y.truth(inside,near),Y.truth(Nat.is_lt(z,S.rows(tokens)),known),above,below))))),
    sided(lo,hi,H.parent(o),S.within(first,out)))

# Enter with opaque instructions, so the body does not run here.
def launched(+code: W.Code,+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat,+r: Nat,+p: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+m: Nat,+l: Nat) ->
  {W.run_with(code,Target.inputs(nodes,tokens,text,canon,a,b,c,d,k,n,r,p,d0,d1,d2,d3),m,l) ==
   W.observe(W.limited_in(code,X.start(entered(nodes,tokens,text,canon,H.Hash{a,b,c,d,k},S.bits64(n),r,p,d0,d1,d2,d3)),m,l,W.allowance(code))) : S.Value}:
  {==}

def ran(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +h: H.State,+i: Nat,+r: Nat,+p: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {W.observe(W.limited_in(Target.code(),X.start(entered(nodes,tokens,text,canon,h,i,r,p,d0,d1,d2,d3)),m,l,u)) ==
   answer(nodes,tokens,text,canon,h,i,m,l) : S.Value}:
  +e = entered(nodes,tokens,text,canon,h,i,r,p,d0,d1,d2,d3)
  %X.same_code() : {W.observe(W.limited_in(_,X.start(e),m,l,u)) == answer(nodes,tokens,text,canon,h,i,m,l) : S.Value}
  X.machine(e,m,l,u)

def executed(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+n: Nat,+r: Nat,+p: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+m: Nat,+code: W.Code,
    same: {Target.code() == code : W.Code}) ->
  {put(W.run_with(code,Target.inputs(nodes,tokens,text,canon,a,b,c,d,k,n,r,p,d0,d1,d2,d3),m,
     G.trips(C.tree(),C.inputs(nodes,tokens,text,canon,a,b,c,d,k,n)))) ==
   G.eval(C.tree(),C.inputs(nodes,tokens,text,canon,a,b,c,d,k,n),S.Modulo{m}) : S.Value}:
  +h : H.State = H.Hash{a,b,c,d,k}
  +i = S.bits64(n)
  +l = S.visits(part(nodes,tokens,text,i))
  +u = W.allowance(code)
  +given = Target.inputs(nodes,tokens,text,canon,a,b,c,d,k,n,r,p,d0,d1,d2,d3)
  +from = X.start(entered(nodes,tokens,text,canon,h,i,r,p,d0,d1,d2,d3))
  +source = G.eval(C.tree(),C.inputs(nodes,tokens,text,canon,a,b,c,d,k,n),S.Modulo{m})
  +meant = Proof.result(rule(m),nodes,tokens,text,canon,h,i)
  %Equal.sym(Nat,G.trips(C.tree(),C.inputs(nodes,tokens,text,canon,a,b,c,d,k,n)),l,trips(nodes,tokens,text,canon,a,b,c,d,k,n)) :
    {put(W.run_with(code,given,m,_)) == source : S.Value}
  %Equal.sym(S.Value,W.run_with(code,given,m,l),W.observe(W.limited_in(code,from,m,l,u)),
      launched(code,nodes,tokens,text,canon,a,b,c,d,k,n,r,p,d0,d1,d2,d3,m,l)) : {put(_) == source : S.Value}
  Equal.trans(S.Value,put(W.observe(W.limited_in(code,from,m,l,u))),put(answer(nodes,tokens,text,canon,h,i,m,l)),source,
    %same : {put(W.observe(W.limited_in(_,from,m,l,u))) == put(answer(nodes,tokens,text,canon,h,i,m,l)) : S.Value}
    %ran(nodes,tokens,text,canon,h,i,r,p,d0,d1,d2,d3,m,l,u) :
      {put(W.observe(W.limited_in(Target.code(),from,m,l,u))) == put(_) : S.Value}
    {==},
    Equal.trans(S.Value,put(answer(nodes,tokens,text,canon,h,i,m,l)),meant,source,agrees(nodes,tokens,text,canon,h,i,m),
      Equal.sym(S.Value,source,meant,Proof.tree(nodes,tokens,text,canon,a,b,c,d,k,n,S.Modulo{m}))))
