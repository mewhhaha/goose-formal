import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z

# The column numbers below are declaration ordinals in Program.types.
def valid(+i: Nat,size: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,size)))

def relative(ok: Bool,kind: Nat,n: Nat) -> Bool:
  Bool.and(ok,Bool.and(Nat.is_eq(kind,7n),Cmp.is_ge(Z.compare(n,0n))))

def generic(i: Nat) -> List<&2,Nat>:
  S.concat([103n,95n,116n],S.signed_digits(i))

def variable() -> List<&2,Nat>:
  [71n,86n,97n,114n,82n,101n,108n,97n,116n,105n,118n,101n]

def integer(n: Nat) -> List<&2,Nat>:
  S.concat(S.concat([117n,105n,110n,116n],S.signed_digits(S.multiply(64n,n,8n))),[95n,116n])

def output(is_rel: Bool,zero: Bool,i: Nat,n: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,is_rel,Bool.pick(List<&2,Nat>,zero,variable(),integer(n)),generic(i))

def suffix(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> List<&2,Nat>:
  +row = S.row_at(xs,i)
  +n = S.cell(row,11n)
  output(relative(valid(i,S.rows(xs)),S.cell(row,0n),n),Nat.is_eq(n,0n),i,n)

def text(xs: List<&2,List<&2,Nat>>,pre: List<&2,Nat>,id: Nat) -> S.Value:
  S.Good{S.Buffer{pre,suffix(xs,S.bits64(id))}}

# The table load uses an unsigned bound. A nonnegative ID below the
# signed size necessarily lies below that same unsigned size.
def bounded(b: Cmp,c: Cmp) -> Type:
  match b:
    case LT{}: {c == LT{} : Cmp}
    case EQ{}: Unit
    case GT{}: Unit

def readable(a: Cmp,b: Cmp,c: Cmp) -> Type:
  match a:
    case LT{}: Unit
    case EQ{}: bounded(b,c)
    case GT{}: bounded(b,c)

def same_bound(+b: Cmp) -> bounded(b,b):
  match b:
    case LT{}: {==}
    case EQ{}: Unit{}
    case GT{}: Unit{}

def equal_order(a: Cmp,+b: Cmp) -> readable(a,b,b):
  match a:
    case LT{}: Unit{}
    case EQ{}: same_bound(b)
    case GT{}: same_bound(b)

def outside(a: Cmp,b: Cmp) -> readable(a,GT{},b):
  match a:
    case LT{}: Unit{}
    case EQ{}: Unit{}
    case GT{}: Unit{}

def signs(+l: Bool,r: Bool,+i: Nat,+len: Nat) ->
  readable(Z.order(l,False{},i,0n),Z.order(l,r,i,len),Nat.cmp(i,len)):
  match l r:
    case True{} _: Unit{}
    case False{} True{}: outside(Nat.cmp(i,0n),Nat.cmp(i,len))
    case False{} False{}: equal_order(Nat.cmp(i,0n),Nat.cmp(i,len))

def allowed(+i: Nat,+len: Nat) ->
  readable(Z.compare(i,0n),Z.compare(i,len),Nat.cmp(i,len)):
  signs(Z.high(63n,i),Z.high(63n,len),i,len)

# Keep the potentially faulting column reads under the original short
# circuits until the two signed comparisons have justified the loads.
def invalid(lo: Cmp,hi: Cmp) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(lo)),S.bit(True{}),S.bit(Cmp.is_ge(hi)))

def test(out: S.Value,k: S.Value,n: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},
    S.binary(S.Eq{},S.Exact{},S.choose(out,S.word(0n),k),S.word(7n)),
    S.binary(S.SignedGe{},S.Exact{},n,S.word(0n)))

def append(pre: List<&2,Nat>,number: S.Value) -> S.Value:
  start : S.Value = S.Good{S.Buffer{pre,[117n,105n,110n,116n]}}
  middle = S.bind(number,+value => S.apply(~S.splice,start,S.signed_text(value)))
  S.bind(S.bind(middle,+out => S.apply(~S.splice,out,S.view([95n,116n]))),+result => result)

def render(+rel: S.Value,+size: S.Value,+pre: List<&2,Nat>,i: Nat,policy: S.Policy) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},rel,S.binary(S.Eq{},S.Exact{},size,S.word(0n))),
    S.Good{S.Buffer{pre,variable()}},
    S.choose(rel,append(pre,S.binary(S.SignedMul{False{}},policy,size,S.word(8n))),
      S.Good{S.Buffer{pre,generic(i)}}))

def raw(+xs: List<&2,List<&2,Nat>>,pre: List<&2,Nat>,+i: Nat,policy: S.Policy) -> S.Value:
  +row = S.row_at(xs,i)
  +in_range = Nat.is_lt(i,S.rows(xs))
  +size = S.within(in_range,S.word(S.cell(row,11n)))
  kind = S.within(in_range,S.word(S.cell(row,0n)))
  out = invalid(Z.compare(i,0n),Z.compare(i,S.rows(xs)))
  render(test(out,kind,size),size,pre,i,policy)

def captured(+xs: List<&2,List<&2,Nat>>,+pre: List<&2,Nat>,+id: Nat,+m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,pre,id),S.Modulo{m}) == raw(xs,pre,S.bits64(id),S.Modulo{m}) : S.Value}:
  {==}

# Multiplication can fault only on the integer-formatting branch.
def fits(policy: S.Policy,n: Nat) -> Bool:
  match policy:
    case S.Exact{}: S.product_fits(n,8n)
    case S.Modulo{m}: True{}

def guard(rel: Bool,zero: Bool,safe: Bool) -> S.Value:
  S.choose(S.bit(rel),S.choose(S.bit(zero),S.bit(True{}),S.bit(safe)),S.bit(True{}))

def outcome(+rel: Bool,+zero: Bool,pre: List<&2,Nat>,i: Nat,+n: Nat,policy: S.Policy) -> S.Value:
  S.choose(guard(rel,zero,fits(policy,n)),S.Good{S.Buffer{pre,output(rel,zero,i,n)}},S.Fault{})

def checked(+safe: Bool,+pre: List<&2,Nat>,+n: Nat) ->
  {append(pre,S.checked(safe,S.multiply(64n,n,8n))) ==
    S.choose(S.bit(safe),S.Good{S.Buffer{pre,integer(n)}},S.Fault{}) : S.Value}:
  match safe:
    case True{}: {==}
    case False{}: {==}

def emit(+rel: Bool,+zero: Bool,+pre: List<&2,Nat>,+i: Nat,+n: Nat,+policy: S.Policy) ->
  {S.choose(S.choose(S.bit(rel),S.bit(zero),S.bit(False{})),S.Good{S.Buffer{pre,variable()}},
    S.choose(S.bit(rel),append(pre,S.binary(S.SignedMul{False{}},policy,S.word(n),S.word(8n))),
      S.Good{S.Buffer{pre,generic(i)}})) == outcome(rel,zero,pre,i,n,policy) : S.Value}:
  match rel zero policy:
    case False{} _ _: {==}
    case True{} True{} _: {==}
    case True{} False{} S.Modulo{m}: {==}
    case True{} False{} S.Exact{}: checked(S.product_fits(n,8n),pre,n)

def both(+a: Bool,+b: Bool) ->
  {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: {==}

def inside(+k: Nat,+pre: List<&2,Nat>,+i: Nat,+n: Nat,+policy: S.Policy) ->
  {render(test(S.bit(False{}),S.word(k),S.word(n)),S.word(n),pre,i,policy) ==
    outcome(relative(True{},k,n),Nat.is_eq(n,0n),pre,i,n,policy) : S.Value}:
  +rel = relative(True{},k,n)
  %Equal.sym(S.Value,test(S.bit(False{}),S.word(k),S.word(n)),S.bit(rel),
    both(Nat.is_eq(k,7n),Cmp.is_ge(Z.compare(n,0n)))) :
    {render(_,S.word(n),pre,i,policy) == outcome(rel,Nat.is_eq(n,0n),pre,i,n,policy) : S.Value}
  emit(rel,Nat.is_eq(n,0n),pre,i,n,policy)

def lookup(a: Cmp,b: Cmp,+c: Cmp,k: Nat,pre: List<&2,Nat>,i: Nat,n: Nat,policy: S.Policy) -> S.Value:
  +size = S.within(Cmp.is_lt(c),S.word(n))
  kind = S.within(Cmp.is_lt(c),S.word(k))
  render(test(invalid(a,b),kind,size),size,pre,i,policy)

def select(a: Cmp,b: Cmp,k: Nat,n: Nat) -> Bool:
  relative(Bool.and(Cmp.is_ge(a),Cmp.is_lt(b)),k,n)

def paths(+a: Cmp,+b: Cmp,+c: Cmp,+k: Nat,+pre: List<&2,Nat>,+i: Nat,+n: Nat,+policy: S.Policy,
          ok: readable(a,b,c)) ->
  {lookup(a,b,c,k,pre,i,n,policy) == outcome(select(a,b,k,n),Nat.is_eq(n,0n),pre,i,n,policy) : S.Value}:
  match a b:
    case LT{} _: {==}
    case EQ{} LT{}:
      %Equal.sym(Cmp,c,LT{},ok) :
        {lookup(EQ{},LT{},_,k,pre,i,n,policy) == outcome(select(EQ{},LT{},k,n),Nat.is_eq(n,0n),pre,i,n,policy) : S.Value}
      inside(k,pre,i,n,policy)
    case GT{} LT{}:
      %Equal.sym(Cmp,c,LT{},ok) :
        {lookup(GT{},LT{},_,k,pre,i,n,policy) == outcome(select(GT{},LT{},k,n),Nat.is_eq(n,0n),pre,i,n,policy) : S.Value}
      inside(k,pre,i,n,policy)
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def wraps(+rel: Bool,+zero: Bool,+pre: List<&2,Nat>,+i: Nat,+n: Nat,+m: Nat) ->
  {outcome(rel,zero,pre,i,n,S.Modulo{m}) == S.Good{S.Buffer{pre,output(rel,zero,i,n)}} : S.Value}:
  match rel zero:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def source(+xs: List<&2,List<&2,Nat>>,+pre: List<&2,Nat>,+id: Nat,+m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,pre,id),S.Modulo{m}) == text(xs,pre,id) : S.Value}:
  +i = S.bits64(id)
  +size = S.rows(xs)
  +row = S.row_at(xs,i)
  +k = S.cell(row,0n)
  +n = S.cell(row,11n)
  +rel = relative(valid(i,size),k,n)
  +zero = Nat.is_eq(n,0n)
  Equal.trans(S.Value,G.eval(C.tree(),C.inputs(xs,pre,id),S.Modulo{m}),raw(xs,pre,i,S.Modulo{m}),
    text(xs,pre,id),captured(xs,pre,id,m),
    Equal.trans(S.Value,raw(xs,pre,i,S.Modulo{m}),outcome(rel,zero,pre,i,n,S.Modulo{m}),text(xs,pre,id),
      paths(Z.compare(i,0n),Z.compare(i,size),Nat.cmp(i,size),k,pre,i,n,S.Modulo{m},allowed(i,size)),
      wraps(rel,zero,pre,i,n,m)))
