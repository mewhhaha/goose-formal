import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./NodeWrites.bend as N
import ./NodeLinks.bend as A
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety

# Both operation_ident and its inner new_node check the forwarded token.
def ident(+p: S.Value, token: S.Value, +ok: S.Value) -> S.Value:
  S.seq(p,S.choose(ok,A.create(p,17n,token,ok),S.Fault{}))

def right(mode: S.Policy, +i: S.Value, +p: S.Value, token: S.Value, ok: S.Value) -> S.Value:
  S.bind(ident(p,token,ok),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      N.edits([N.Write{8n,S.cast32(mode,S.first(out))}],i,q)))

def left(+mode: S.Policy, +i: S.Value, +p: S.Value, base: S.Value, key: S.Value,
         g: S.Value, h: S.Value) -> S.Value:
  S.bind(ident(p,base,g),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.chain(A.write(q,i,7n,S.cast32(mode,S.first(out))),+r => right(mode,i,r,key,h))))

def run(bits: Nat, xs: List<&2,List<&2,Nat>>, +base: S.Value, key: S.Value, mode: S.Policy,
        +g: S.Value, h: S.Value) -> S.Value:
  +p = A.owner(xs)
  S.bind(A.create(p,22n,base,g),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.bind(S.first(out),+i =>
        S.chain(A.write(q,i,1n,S.power(bits)),+r => left(mode,i,r,base,key,g,h)))))

def last_index(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>, +mode: S.Policy,
               ok: A.cast(mode,2n+S.rows(xs))) ->
  {S.cast32(mode,S.word(S.rows(A.both(xs,a,b)))) == S.word(B.low(32n,2n+S.rows(xs))) : S.Value}:
  %Equal.sym(Nat,S.rows(A.both(xs,a,b)),1n+S.rows(S.extend_cells(xs,a)),A.length(S.extend_cells(xs,a),b)) :
    {S.cast32(mode,S.word(_)) == S.word(B.low(32n,2n+S.rows(xs))) : S.Value}
  %Equal.sym(Nat,S.rows(S.extend_cells(xs,a)),1n+S.rows(xs),A.length(xs,a)) :
    {S.cast32(mode,S.word(1n+_)) == S.word(B.low(32n,2n+S.rows(xs))) : S.Value}
  ok

def finish(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>,
           +key: Nat, +mode: S.Policy, ok: A.cast(mode,2n+S.rows(xs))) ->
  {right(mode,S.word(S.rows(xs)),A.owner(A.both(xs,a,b)),S.word(B.low(32n,key)),S.bit(True{})) ==
   S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(A.both(xs,N.put(a,8n,B.low(32n,2n+S.rows(xs))),b),N.empty(17n,key))}}} : S.Value}:
  +d = N.empty(17n,key)
  +i = S.word(S.rows(xs))
  +v = B.low(32n,2n+S.rows(xs))
  +ys = S.extend_cells(A.both(xs,N.put(a,8n,v),b),d)
  A.follow(S.extend_cells(A.both(xs,a,b),d),ys,S.rows(xs),8n,S.cast32(mode,S.word(S.rows(A.both(xs,a,b)))),v,
    +p => S.apply(~S.pair,i,S.member(p,4n)),S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{ys}}},
    last_index(xs,a,b,mode,ok),A.three(xs,a,b,d,8n,v),{==})

def links(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +base: Nat, +key: Nat, +mode: S.Policy,
          iv: A.cast(mode,1n+S.rows(xs)), jv: A.cast(mode,2n+S.rows(xs))) ->
  {left(mode,S.word(S.rows(xs)),N.owner(xs,a),S.word(B.low(32n,base)),S.word(B.low(32n,key)),S.bit(True{}),S.bit(True{})) ==
   S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(A.both(xs,N.put(N.put(a,7n,B.low(32n,1n+S.rows(xs))),8n,B.low(32n,2n+S.rows(xs))),N.empty(17n,base)),N.empty(17n,key))}}} : S.Value}:
  +b = N.empty(17n,base)
  +i = S.word(S.rows(xs))
  +v = B.low(32n,1n+S.rows(xs))
  +r = N.put(a,7n,v)
  head = N.put(r,8n,B.low(32n,2n+S.rows(xs)))
  ys = S.extend_cells(A.both(xs,head,b),N.empty(17n,key))
  A.follow(A.both(xs,a,b),A.both(xs,r,b),S.rows(xs),7n,S.cast32(mode,S.word(S.rows(S.extend_cells(xs,a)))),v,
    +p => right(mode,i,p,S.word(B.low(32n,key)),S.bit(True{})),S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{ys}}},
    A.index(xs,a,mode,iv),A.two(xs,a,b,7n,v,r,N.stored(a,7n,v)),finish(xs,r,b,key,mode,jv))

# A symbolic exponent avoids expanding the synthetic flag into a unary Nat.
def mark(+xs: List<&2,List<&2,Nat>>, +tail: List<&2,S.Cell>, +bits: Nat, rest: @+p:S.Value -> S.Value,
         +goal: S.Value, next: {rest(N.owner(xs,S.Scalar{0n} <> S.PowerCell{bits} <> tail)) == goal : S.Value}) ->
  {S.chain(A.write(N.owner(xs,S.Scalar{0n} <> S.Scalar{0n} <> tail),S.word(S.rows(xs)),1n,S.power(bits)),rest) ==
   goal : S.Value}:
  +a : List<&2,S.Cell> = S.Scalar{0n} <> S.Scalar{0n} <> tail
  +b : List<&2,S.Cell> = S.Scalar{0n} <> S.PowerCell{bits} <> tail
  A.follow(S.extend_cells(xs,a),S.extend_cells(xs,b),S.rows(xs),1n,S.word(Z.weight(bits)),Z.weight(bits),
    rest,goal,{==},N.revised(xs,a,b,1n,Z.weight(bits),{==}),next)

def compute(+bits: Nat, +xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat, +mode: S.Policy,
            bv: A.cast(mode,base), kv: A.cast(mode,key),
            iv: A.cast(mode,1n+S.rows(xs)), jv: A.cast(mode,2n+S.rows(xs))) ->
  {run(bits,xs,S.cast32(mode,S.word(base)),S.cast32(mode,S.word(key)),mode,S.bit(True{}),S.bit(True{})) ==
   S.Good{L.marked(bits,xs,base,key)} : S.Value}:
  +yes = S.bit(True{})
  +goal : S.Value = S.Good{L.marked(bits,xs,base,key)}
  +x = S.word(B.low(32n,base))
  +y = S.word(B.low(32n,key))
  +n : S.Cell = S.Ones{32n}
  +tail : List<&2,S.Cell> = [S.Scalar{22n},N.low(base),n,n,n,n,n,n,n,n,n,n]
  %Equal.sym(S.Value,S.cast32(mode,S.word(base)),x,bv) :
    {run(bits,xs,_,S.cast32(mode,S.word(key)),mode,yes,yes) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(mode,S.word(key)),y,kv) :
    {run(bits,xs,x,_,mode,yes,yes) == goal : S.Value}
  mark(xs,tail,bits,+p => left(mode,S.word(S.rows(xs)),p,x,y,yes,yes),goal,
    links(xs,S.Scalar{0n} <> S.PowerCell{bits} <> tail,base,key,mode,iv,jv))

def checked(+xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat,
            bounds: N.fits(base) & N.fits(key) & N.fits(1n+S.rows(xs)) & N.fits(2n+S.rows(xs))) ->
  {M.run(xs,base,key) == S.Good{L.answer(xs,base,key)} : S.Value}:
  (bv,rest) = bounds
  (kv,last) = rest
  (iv,jv) = last
  compute(34n,xs,base,key,S.Exact{},N.cast(base,bv),N.cast(key,kv),N.cast(1n+S.rows(xs),iv),N.cast(2n+S.rows(xs),jv))

def L.index(xs,base,key,ok):
  +xs = xs
  +base = base
  +key = key
  checked(xs,base,key,A.bounds(base,key,1n+S.rows(xs),2n+S.rows(xs),ok))

def Safety.total(xs,base,key,ok):
  +xs = xs
  +base = base
  +key = key
  (L.answer(xs,base,key),L.index(xs,base,key,ok))

def Safety.satisfiable():
  (Nil{},(3n,(5n,{==})))

def calls(+xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat,
          bounds: N.fits(base) & N.fits(key) & N.fits(1n+S.rows(xs)) & N.fits(2n+S.rows(xs))) ->
  {run(34n,xs,N.narrow(base),N.narrow(key),S.Exact{},S.bit(N.valid(base)),S.bit(N.valid(key))) == M.run(xs,base,key) : S.Value}:
  (bv,rest) = bounds
  (kv,last) = rest
  +yes = S.bit(True{})
  %Equal.sym(S.Value,S.bit(N.valid(base)),yes,bv) :
    {run(34n,xs,N.narrow(base),N.narrow(key),S.Exact{},_,S.bit(N.valid(key))) == M.run(xs,base,key) : S.Value}
  %Equal.sym(S.Value,S.bit(N.valid(key)),yes,kv) :
    {run(34n,xs,N.narrow(base),N.narrow(key),S.Exact{},yes,_) == M.run(xs,base,key) : S.Value}
  {==}

def Safety.calls(xs,base,key,ok):
  +xs = xs
  +base = base
  +key = key
  calls(xs,base,key,A.bounds(base,key,1n+S.rows(xs),2n+S.rows(xs),ok))
