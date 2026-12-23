import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAccess.bend as A

# Each multiplier is the low 64 bits of a sequence of seven-bit
# digits, least significant first. Numeric materialization can wait
# until the argument is known.
def golden() -> List<&2,Nat>: [21n,120n,41n,122n,23n,55n,94n,27n,30n,1n]
def left_kind() -> List<&2,Nat>: [49n,115n,93n,113n,9n]
def left_decl() -> List<&2,Nat>: [79n,86n,83n,62n,82n,71n,43n,89n,66n,1n]
def prime() -> List<&2,Nat>: [51n,3n,0n,0n,0n,32n]
def right_kind() -> List<&2,Nat>: [119n,20n,47n,47n,8n]
def right_decl() -> List<&2,Nat>: [61n,92n,74n,21n,12n]

def times(x: Nat, k: List<&2,Nat>) -> Nat:
  S.by_literal(64n,x,B.expand(k,64n))

def wrapping(+n: Nat, +x: Nat, +bits: List<&2,Bool>) ->
  {S.by_literal(n,x,bits) == Nat.mod(Nat.mul(x,B.value(bits)),Z.weight(n)) : Nat}:
  match x:
    case 0n: {==}
    case 1n++i: H.product(n,1n+i,B.value(bits))

def mix(a: Nat, b: Nat, c: Nat) -> Nat:
  B.exclusive(64n,B.exclusive(64n,a,b),c)

def first(op: Nat, kind: Nat, decl: Nat) -> Nat:
  times(mix(times(op,golden()),times(kind,left_kind()),times(decl,left_decl())),prime())

def second(kind: Nat, decl: Nat, key: Nat) -> Nat:
  times(mix(times(kind,right_kind()),times(decl,right_decl()),B.high(29n,key)),golden())

def keys(op: Nat, lk: Nat, ld: Nat, rk: Nat, rd: Nat) -> S.Atom:
  +k = first(op,lk,ld)
  S.Pair{S.Word{k},S.Word{second(rk,rd,k)}}

def bits(t: Nat, hit: Bool, x: Nat) -> Nat:
  Bool.pick(Nat,hit,x,B.boundary(True{},t))

def field(shift: Nat, +xs: List<&2,List<&2,Nat>>, +id: Nat, offset: Nat) -> Nat:
  bits(shift,A.inside(id,S.rows(xs)),S.cell(S.row_at(xs,id),offset))

def result(+shift: Nat, +xs: List<&2,List<&2,Nat>>, op: Nat, +left: Nat, +right: Nat) -> S.Atom:
  keys(op,field(shift,xs,left,0n),field(shift,xs,left,3n),field(shift,xs,right,0n),field(shift,xs,right,3n))

def coded(t: Nat, hit: Bool, x: Nat) -> S.Value:
  S.choose(S.bit(hit),S.word(x),S.boundary(True{},t))

def mul(x: S.Value, groups: List<&2,Nat>) -> S.Value:
  S.binary(S.Multiply{64n},S.Exact{},x,S.magnitude(groups))

def xor(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.BitXor{64n},S.Exact{},x,y)

def pair(+x: S.Value, +y: S.Value) -> S.Value:
  S.seq(x,S.seq(y,S.apply(~S.pair,x,y)))

def hash(op: Nat, a: S.Value, b: S.Value, c: S.Value, d: S.Value) -> S.Value:
  +k = mul(xor(xor(mul(S.word(op),golden()),a),b),prime())
  pair(k,mul(xor(xor(c,d),S.apply(~S.shr,k,S.word(29n))),golden()))

def compute(op: Nat, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value) -> S.Value:
  S.seq(a,S.seq(b,S.seq(c,S.seq(d,hash(op,mul(a,left_kind()),mul(b,left_decl()),
    mul(c,right_kind()),mul(d,right_decl()))))))

def active(+shift: Nat, +hit: Bool, +x: Nat, +v: S.Value) ->
  {S.seq(coded(shift,hit,x),v) == v : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def scaled(+t: Nat, +hit: Bool, +x: Nat, +k: List<&2,Nat>) ->
  {mul(coded(t,hit,x),k) == S.word(times(bits(t,hit,x),k)) : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def arithmetic(+op: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {hash(op,S.word(times(a,left_kind())),S.word(times(b,left_decl())),
    S.word(times(c,right_kind())),S.word(times(d,right_decl()))) == S.Good{keys(op,a,b,c,d)} : S.Value}:
  {==}

def checked(+op: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat,
            +v: S.Value, +w: S.Value, +x: S.Value, +y: S.Value,
            p: {v == S.word(times(a,left_kind())) : S.Value},
            q: {w == S.word(times(b,left_decl())) : S.Value},
            r: {x == S.word(times(c,right_kind())) : S.Value},
            s: {y == S.word(times(d,right_decl())) : S.Value}) ->
  {hash(op,v,w,x,y) == S.Good{keys(op,a,b,c,d)} : S.Value}:
  +out : S.Value = S.Good{keys(op,a,b,c,d)}
  +i = S.word(times(a,left_kind()))
  +j = S.word(times(b,left_decl()))
  +k = S.word(times(c,right_kind()))
  +l = S.word(times(d,right_decl()))
  %Equal.sym(S.Value,v,i,p) : {hash(op,_,w,x,y) == out : S.Value}
  %Equal.sym(S.Value,w,j,q) : {hash(op,i,_,x,y) == out : S.Value}
  %Equal.sym(S.Value,x,k,r) : {hash(op,i,j,_,y) == out : S.Value}
  %Equal.sym(S.Value,y,l,s) : {hash(op,i,j,k,_) == out : S.Value}
  arithmetic(op,a,b,c,d)

def complete(+shift: Nat, +op: Nat, +l: Bool, +r: Bool, +a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {compute(op,coded(shift,l,a),coded(shift,l,b),coded(shift,r,c),coded(shift,r,d)) ==
   S.Good{keys(op,bits(shift,l,a),bits(shift,l,b),bits(shift,r,c),bits(shift,r,d))} : S.Value}:
  +v = mul(coded(shift,l,a),left_kind())
  +w = mul(coded(shift,l,b),left_decl())
  +x = mul(coded(shift,r,c),right_kind())
  +y = mul(coded(shift,r,d),right_decl())
  +out : S.Value = S.Good{keys(op,bits(shift,l,a),bits(shift,l,b),bits(shift,r,c),bits(shift,r,d))}
  +t = hash(op,v,w,x,y)
  +s = S.seq(coded(shift,r,d),t)
  +q = S.seq(coded(shift,r,c),s)
  +p = S.seq(coded(shift,l,b),q)
  %Equal.sym(S.Value,S.seq(coded(shift,l,a),p),p,active(shift,l,a,p)) : {_ == out : S.Value}
  %Equal.sym(S.Value,p,q,active(shift,l,b,q)) : {_ == out : S.Value}
  %Equal.sym(S.Value,q,s,active(shift,r,c,s)) : {_ == out : S.Value}
  %Equal.sym(S.Value,s,t,active(shift,r,d,t)) : {_ == out : S.Value}
  checked(op,bits(shift,l,a),bits(shift,l,b),bits(shift,r,c),bits(shift,r,d),v,w,x,y,
    scaled(shift,l,a,left_kind()),scaled(shift,l,b,left_decl()),
    scaled(shift,r,c,right_kind()),scaled(shift,r,d,right_decl()))

def guarded(+shift: Nat, lo: Cmp, hi: Cmp, order: Cmp, x: Nat) -> S.Value:
  S.choose(A.positive(lo,hi),S.within(Cmp.is_lt(order),S.word(x)),S.boundary(True{},shift))

def load(+shift: Nat, +lo: Cmp, +hi: Cmp, +order: Cmp, +x: Nat, ok: A.Covered(A.valid(lo,hi),order)) ->
  {guarded(shift,lo,hi,order,x) == coded(shift,A.valid(lo,hi),x) : S.Value}:
  match lo hi:
    case LT{} _: {==}
    case EQ{} LT{}:
      match order:
        case LT{}: {==}
        case EQ{}: match ok:
        case GT{}: match ok:
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}:
      match order:
        case LT{}: {==}
        case EQ{}: match ok:
        case GT{}: match ok:
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def get(+shift: Nat, +xs: List<&2,List<&2,Nat>>, +id: Nat, k: Nat) -> S.Value:
  +n = S.rows(xs)
  guarded(shift,Z.compare(id,0n),Z.compare(id,n),Nat.cmp(id,n),S.cell(S.row_at(xs,id),k))

def program(+shift: Nat, +xs: List<&2,List<&2,Nat>>, op: Nat, +left: Nat, +right: Nat) -> S.Value:
  compute(op,get(shift,xs,left,0n),get(shift,xs,left,3n),get(shift,xs,right,0n),get(shift,xs,right,3n))

def correct(+shift: Nat, +xs: List<&2,List<&2,Nat>>, +op: Nat, +left: Nat, +right: Nat) ->
  {program(shift,xs,op,left,right) == S.Good{result(shift,xs,op,left,right)} : S.Value}:
  +n = S.rows(xs)
  +l = A.inside(left,n)
  +r = A.inside(right,n)
  +a = S.cell(S.row_at(xs,left),0n)
  +b = S.cell(S.row_at(xs,left),3n)
  +c = S.cell(S.row_at(xs,right),0n)
  +d = S.cell(S.row_at(xs,right),3n)
  +out : S.Value = S.Good{result(shift,xs,op,left,right)}
  %Equal.sym(S.Value,get(shift,xs,left,0n),coded(shift,l,a),load(shift,Z.compare(left,0n),Z.compare(left,n),Nat.cmp(left,n),a,A.covered(left,n))) :
    {compute(op,_,get(shift,xs,left,3n),get(shift,xs,right,0n),get(shift,xs,right,3n)) == out : S.Value}
  %Equal.sym(S.Value,get(shift,xs,left,3n),coded(shift,l,b),load(shift,Z.compare(left,0n),Z.compare(left,n),Nat.cmp(left,n),b,A.covered(left,n))) :
    {compute(op,coded(shift,l,a),_,get(shift,xs,right,0n),get(shift,xs,right,3n)) == out : S.Value}
  %Equal.sym(S.Value,get(shift,xs,right,0n),coded(shift,r,c),load(shift,Z.compare(right,0n),Z.compare(right,n),Nat.cmp(right,n),c,A.covered(right,n))) :
    {compute(op,coded(shift,l,a),coded(shift,l,b),_,get(shift,xs,right,3n)) == out : S.Value}
  %Equal.sym(S.Value,get(shift,xs,right,3n),coded(shift,r,d),load(shift,Z.compare(right,0n),Z.compare(right,n),Nat.cmp(right,n),d,A.covered(right,n))) :
    {compute(op,coded(shift,l,a),coded(shift,l,b),coded(shift,r,c),_) == out : S.Value}
  complete(shift,op,l,r,a,b,c,d)
