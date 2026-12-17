import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./NodeWrites.bend as N
import ./NodeLinks.bend as A

# The two links refer to distinct identifiers in append order.
def head(bits: Nat, base: Nat, left: Nat, right: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  [S.Scalar{0n},S.PowerCell{bits},S.Scalar{22n},N.low(base),n,n,n,N.low(left),N.low(right),n,n,n,n,n]

def marked(bits: Nat, +xs: List<&2,List<&2,Nat>>, +base: Nat, key: Nat) -> S.Atom:
  node = head(bits,base,1n+S.rows(xs),2n+S.rows(xs))
  ids = S.extend_cells(S.extend_cells(xs,node),N.empty(17n,base))
  S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(ids,N.empty(17n,key))}}

# The member precedes the identifier. Its left link names the identifier.
def member(+xs: List<&2,List<&2,Nat>>, base: Nat, field: Nat) -> S.Atom:
  +none : S.Cell = S.Ones{32n}
  member = N.fields(21n,field,0n,N.low(1n+S.rows(xs)),none,none,none,none)
  S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(S.extend_cells(xs,member),N.empty(17n,base))}}

def identifier(+xs: List<&2,List<&2,Nat>>,base: Nat) -> S.Atom:
  S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(xs,N.empty(17n,base))}}

def appended(extra: S.Atom,xs: List<&2,List<&2,Nat>>,row: List<&2,S.Cell>) -> S.Value:
  A.frame(extra,S.extend_cells(xs,row))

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

def run(+extra: S.Atom, bits: Nat, xs: List<&2,List<&2,Nat>>, +base: S.Value, key: S.Value, mode: S.Policy,
        +g: S.Value, h: S.Value) -> S.Value:
  +p = A.frame(extra,xs)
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

def finish(+extra: S.Atom, +xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>,
           +key: Nat, +mode: S.Policy, ok: A.cast(mode,2n+S.rows(xs))) ->
  {right(mode,S.word(S.rows(xs)),A.frame(extra,A.both(xs,a,b)),S.word(B.low(32n,key)),S.bit(True{})) ==
   S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(A.both(xs,N.put(a,8n,B.low(32n,2n+S.rows(xs))),b),N.empty(17n,key))}}} : S.Value}:
  +d = N.empty(17n,key)
  +i = S.word(S.rows(xs))
  +v = B.low(32n,2n+S.rows(xs))
  +ys = S.extend_cells(A.both(xs,N.put(a,8n,v),b),d)
  A.framed(extra,S.extend_cells(A.both(xs,a,b),d),ys,S.rows(xs),8n,S.cast32(mode,S.word(S.rows(A.both(xs,a,b)))),v,
    +p => S.apply(~S.pair,i,S.member(p,4n)),S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{ys}}},
    last_index(xs,a,b,mode,ok),A.three(xs,a,b,d,8n,v),{==})

def links(+extra: S.Atom, +xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +base: Nat, +key: Nat, +mode: S.Policy,
          iv: A.cast(mode,1n+S.rows(xs)), jv: A.cast(mode,2n+S.rows(xs))) ->
  {left(mode,S.word(S.rows(xs)),appended(extra,xs,a),S.word(B.low(32n,base)),S.word(B.low(32n,key)),S.bit(True{}),S.bit(True{})) ==
   S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(A.both(xs,N.put(N.put(a,7n,B.low(32n,1n+S.rows(xs))),8n,B.low(32n,2n+S.rows(xs))),N.empty(17n,base)),N.empty(17n,key))}}} : S.Value}:
  +b = N.empty(17n,base)
  +i = S.word(S.rows(xs))
  +v = B.low(32n,1n+S.rows(xs))
  +r = N.put(a,7n,v)
  head = N.put(r,8n,B.low(32n,2n+S.rows(xs)))
  ys = S.extend_cells(A.both(xs,head,b),N.empty(17n,key))
  A.framed(extra,A.both(xs,a,b),A.both(xs,r,b),S.rows(xs),7n,S.cast32(mode,S.word(S.rows(S.extend_cells(xs,a)))),v,
    +p => right(mode,i,p,S.word(B.low(32n,key)),S.bit(True{})),S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{ys}}},
    A.index(xs,a,mode,iv),A.two(xs,a,b,7n,v,r,N.stored(a,7n,v)),finish(extra,xs,r,b,key,mode,jv))

# A symbolic exponent avoids expanding the synthetic flag into a unary Nat.
def mark(+extra: S.Atom, +xs: List<&2,List<&2,Nat>>, +tail: List<&2,S.Cell>, +bits: Nat, rest: @+p:S.Value -> S.Value,
         +goal: S.Value, next: {rest(appended(extra,xs,S.Scalar{0n} <> S.PowerCell{bits} <> tail)) == goal : S.Value}) ->
  {S.chain(A.write(appended(extra,xs,S.Scalar{0n} <> S.Scalar{0n} <> tail),S.word(S.rows(xs)),1n,S.power(bits)),rest) ==
   goal : S.Value}:
  +a : List<&2,S.Cell> = S.Scalar{0n} <> S.Scalar{0n} <> tail
  +b : List<&2,S.Cell> = S.Scalar{0n} <> S.PowerCell{bits} <> tail
  A.framed(extra,S.extend_cells(xs,a),S.extend_cells(xs,b),S.rows(xs),1n,S.word(Z.weight(bits)),Z.weight(bits),
    rest,goal,{==},N.revised(xs,a,b,1n,Z.weight(bits),{==}),next)

def compute(+extra: S.Atom, +bits: Nat, +xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat, +mode: S.Policy,
            bv: A.cast(mode,base), kv: A.cast(mode,key),
            iv: A.cast(mode,1n+S.rows(xs)), jv: A.cast(mode,2n+S.rows(xs))) ->
  {run(extra,bits,xs,S.cast32(mode,S.word(base)),S.cast32(mode,S.word(key)),mode,S.bit(True{}),S.bit(True{})) ==
   S.Good{marked(bits,xs,base,key)} : S.Value}:
  +yes = S.bit(True{})
  +goal : S.Value = S.Good{marked(bits,xs,base,key)}
  +x = S.word(B.low(32n,base))
  +y = S.word(B.low(32n,key))
  +n : S.Cell = S.Ones{32n}
  +tail : List<&2,S.Cell> = [S.Scalar{22n},N.low(base),n,n,n,n,n,n,n,n,n,n]
  %Equal.sym(S.Value,S.cast32(mode,S.word(base)),x,bv) :
    {run(extra,bits,xs,_,S.cast32(mode,S.word(key)),mode,yes,yes) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(mode,S.word(key)),y,kv) :
    {run(extra,bits,xs,x,_,mode,yes,yes) == goal : S.Value}
  mark(extra,xs,tail,bits,+p => left(mode,S.word(S.rows(xs)),p,x,y,yes,yes),goal,
    links(extra,xs,S.Scalar{0n} <> S.PowerCell{bits} <> tail,base,key,mode,iv,jv))

# Only the member and the base identifier are appended on this path.
# Read the field token from the old nodes before making either append.
def attach(mode: S.Policy,+i: S.Value,+p: S.Value,token: S.Value,ok: S.Value) -> S.Value:
  S.bind(ident(p,token,ok),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      N.edits([N.Write{7n,S.cast32(mode,S.first(out))}],i,q)))

def build(extra: S.Atom,xs: List<&2,List<&2,Nat>>,base: S.Value,field: S.Value,mode: S.Policy,
          g: S.Value,h: S.Value) -> S.Value:
  +p = A.frame(extra,xs)
  S.bind(A.create(p,21n,field,h),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.bind(S.first(out),+i => attach(mode,i,q,base,g))))

def pair(+extra: S.Atom,+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +base: Nat,+mode: S.Policy,
         iv: A.cast(mode,1n+S.rows(xs))) ->
  {attach(mode,S.word(S.rows(xs)),appended(extra,xs,a),S.word(B.low(32n,base)),S.bit(True{})) ==
   S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{A.both(xs,N.put(a,7n,B.low(32n,1n+S.rows(xs))),N.empty(17n,base))}}} : S.Value}:
  +b = N.empty(17n,base)
  +i = S.word(S.rows(xs))
  +v = B.low(32n,1n+S.rows(xs))
  +r = N.put(a,7n,v)
  +ys = A.both(xs,r,b)
  A.framed(extra,A.both(xs,a,b),ys,S.rows(xs),7n,S.cast32(mode,S.word(S.rows(S.extend_cells(xs,a)))),v,
    +p => S.apply(~S.pair,i,S.member(p,4n)),S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{ys}}},
    A.index(xs,a,mode,iv),A.two(xs,a,b,7n,v,r,N.stored(a,7n,v)),{==})

def install(+extra: S.Atom,+xs: List<&2,List<&2,Nat>>, +base: Nat,+field: Nat,+mode: S.Policy,
            bv: A.cast(mode,base),fv: A.cast(mode,field),iv: A.cast(mode,1n+S.rows(xs))) ->
  {build(extra,xs,S.cast32(mode,S.word(base)),S.cast32(mode,S.word(field)),mode,S.bit(True{}),S.bit(True{})) ==
   S.Good{member(xs,base,field)} : S.Value}:
  +yes = S.bit(True{})
  +goal : S.Value = S.Good{member(xs,base,field)}
  +x = S.word(B.low(32n,base))
  +y = S.word(B.low(32n,field))
  %Equal.sym(S.Value,S.cast32(mode,S.word(base)),x,bv) :
    {build(extra,xs,_,S.cast32(mode,S.word(field)),mode,yes,yes) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(mode,S.word(field)),y,fv) :
    {build(extra,xs,x,_,mode,yes,yes) == goal : S.Value}
  pair(extra,xs,N.empty(21n,field),base,mode,iv)
