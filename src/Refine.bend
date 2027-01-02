import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Goose.bend as G

# The exact evaluator may reject a computation the wrapping evaluator
# defines. Whenever it succeeds, the latter must give the very same value.
def Refines(x: S.Value, y: S.Value) -> Type:
  match x:
    case S.Fault{}:
      Unit
    case v:
      {v == y : S.Value}

def refl(v: S.Value) -> Refines(v, v):
  match v:
    case S.Fault{}:
      Unit{}
    case S.Good{x}:
      {==}

def unary(~op: S.Value -> S.Value, a: S.Value, b: S.Value, p: Refines(a, b),
          strict: {op(S.Fault{}) == S.Fault{} : S.Value}) -> Refines(op(a), op(b)):
  match a:
    case S.Fault{}:
      %Equal.sym(S.Value, op(S.Fault{}), S.Fault{}, strict) : Refines(_, op(b))
      Unit{}
    case S.Good{x}:
      %p : Refines(op(S.Good{x}), op(_))
      refl(op(S.Good{x}))

def linked(a: S.Value, b: S.Value, +table: S.Value, +key: Nat, +narrow: Bool,
           +column: Nat, +small: Bool, +target: S.Value, p: Refines(a,b)) ->
  Refines(S.check_rows(a,table,key,narrow,column,small,target),
          S.check_rows(b,table,key,narrow,column,small,target)):
  match a:
    case S.Fault{}: Unit{}
    case S.Good{x}:
      %p : Refines(S.check_rows(S.Good{x},table,key,narrow,column,small,target),
                   S.check_rows(_,table,key,narrow,column,small,target))
      refl(S.check_rows(S.Good{x},table,key,narrow,column,small,target))

def guarded(a: S.Value, b: S.Value, +table: S.Value, +key: Nat, +narrow: Bool,
           +column: Nat, +small: Bool, +target: S.Value, +test: S.CheckChild, p: Refines(a,b)) ->
  Refines(S.check_guarded(a,table,key,narrow,column,small,target,test),
          S.check_guarded(b,table,key,narrow,column,small,target,test)):
  match a:
    case S.Fault{}: Unit{}
    case S.Good{x}:
      %p : Refines(S.check_guarded(S.Good{x},table,key,narrow,column,small,target,test),
                   S.check_guarded(_,table,key,narrow,column,small,target,test))
      refl(S.check_guarded(S.Good{x},table,key,narrow,column,small,target,test))

def chain(a: S.Value, b: S.Value, +table: S.Value, +key: Nat, +narrow: Bool,
          +gate: S.Gate, p: Refines(a,b)) ->
  Refines(S.check_path(a,table,key,narrow,gate),S.check_path(b,table,key,narrow,gate)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Good{x}:
      %p : Refines(S.check_path(S.Good{x},table,key,narrow,gate),S.check_path(_,table,key,narrow,gate))
      refl(S.check_path(S.Good{x},table,key,narrow,gate))

def below(a: S.Value, b: S.Value, +table: S.Value, +key: Nat, +narrow: Bool, p: Refines(a,b)) ->
  Refines(S.below(a,table,key,narrow),S.below(b,table,key,narrow)):
  match a:
    case S.Fault{}: Unit{}
    case S.Good{x}:
      %p : Refines(S.below(S.Good{x},table,key,narrow),S.below(_,table,key,narrow))
      refl(S.below(S.Good{x},table,key,narrow))

def follow(a: S.Value, b: S.Value, +table: S.Value, +key: Nat, +narrow: Bool,
           +gate: S.Gate, p: Refines(a,b)) ->
  Refines(S.path_end(a,table,key,narrow,gate),S.path_end(b,table,key,narrow,gate)):
  match a:
    case S.Fault{}: Unit{}
    case S.Good{x}:
      %p : Refines(S.path_end(S.Good{x},table,key,narrow,gate),S.path_end(_,table,key,narrow,gate))
      refl(S.path_end(S.Good{x},table,key,narrow,gate))

def search_via(+wanted: S.Value, +a: S.Value, +b: S.Value, +table: S.Value, +key: Nat, +narrow: Bool,
               +target: S.Value, +column: Nat, +small: Bool, p: Refines(a,b)) ->
  Refines(S.search_via(a,wanted,table,key,narrow,target,column,small),
          S.search_via(b,wanted,table,key,narrow,target,column,small)):
  match a:
    case S.Fault{}: Unit{}
    case S.Good{x}:
      %p : Refines(S.search_via(S.Good{x},wanted,table,key,narrow,target,column,small),
                   S.search_via(_,wanted,table,key,narrow,target,column,small))
      refl(S.search_via(S.Good{x},wanted,table,key,narrow,target,column,small))

def search(+wanted: S.Value, +a: S.Value, +b: S.Value, +table: S.Value, +key: Nat, +narrow: Bool,
           +column: Nat, +small: Bool, p: Refines(a,b)) ->
  Refines(S.search(a,wanted,table,key,narrow,column,small),S.search(b,wanted,table,key,narrow,column,small)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Good{x}:
      %p : Refines(S.search(S.Good{x},wanted,table,key,narrow,column,small),
                   S.search(_,wanted,table,key,narrow,column,small))
      refl(S.search(S.Good{x},wanted,table,key,narrow,column,small))

def strict(~op: S.Atom -> S.Atom -> S.Value, a: S.Value, b: S.Value, x: S.Value, y: S.Value,
           p: Refines(a, b), q: Refines(x, y)) ->
  Refines(S.apply(~op, a, x), S.apply(~op, b, y)):
  match a x:
    case S.Fault{} _:
      Unit{}
    case S.Good{u} S.Fault{}:
      Unit{}
    case S.Good{u} S.Good{v}:
      %p : Refines(op(u, v), S.apply(~op, _, y))
      %q : Refines(op(u, v), S.apply(~op, S.Good{u}, _))
      refl(op(u, v))

def put_field(i: Nat, a: S.Value, b: S.Value, x: S.Value, y: S.Value,
              p: Refines(a, b), q: Refines(x, y)) -> Refines(S.put(i, a, x), S.put(i, b, y)):
  match a x:
    case S.Fault{} _:
      Unit{}
    case S.Good{u} S.Fault{}:
      Unit{}
    case S.Good{u} S.Good{v}:
      %p : Refines(S.put(i, S.Good{u}, S.Good{v}), S.put(i, _, y))
      %q : Refines(S.put(i, S.Good{u}, S.Good{v}), S.put(i, S.Good{u}, _))
      refl(S.put(i, S.Good{u}, S.Good{v}))

def filtered(ok: Bool, v: S.Value, target: S.Value, p: Refines(v,target)) ->
  Refines(S.within(ok,v),target):
  match ok:
    case True{}:
      p
    case False{}:
      Unit{}

# Turn the symbolic size check into the bound required by B.recover.
def if_below(x: Nat, k: Nat, +a: S.Value, +b: S.Value,
             prove: Z.Below(x,k) -> Refines(a,b)) ->
  Refines(S.within(Nat.is_lt(x,k),a),b):
  match x k:
    case 0n 0n:
      Unit{}
    case 1n+i 0n:
      Unit{}
    case 0n 1n+j:
      prove(Unit{})
    case 1n+i 1n+j:
      if_below(i,j,a,b,prove)

def recover_word(+w: Nat, +x: Nat, bound: Z.Below(x,Z.weight(w))) ->
  Refines(S.word(x),S.word(B.low(w,x))):
  %Equal.sym(Nat,B.low(w,x),x,B.recover(w,x,bound)) : {S.word(x) == S.word(_) : S.Value}
  {==}

def narrow_word(+w: Nat, a: Maybe<&2,Nat>) ->
  Refines(S.narrowed(False{},S.Word{w},a),S.narrowed(True{},S.Word{w},a)):
  match a:
    case Some{+x}:
      %Equal.sym(Bool,Bool.not(Z.high(w,x)),Nat.is_lt(x,Z.weight(w)),Z.within(w,x)) :
        Refines(S.within(_,S.word(x)),S.word(B.low(w,x)))
      if_below(x,Z.weight(w),S.word(x),S.word(B.low(w,x)),bound => recover_word(w,x,bound))
    case None{}:
      Unit{}

def narrow_value(+w: Nat,+a: Maybe<&2,Nat>,+v: S.Atom) ->
  Refines(S.checked_or(a,S.Word{w},v),S.narrow_or(a,S.Word{w},v)):
  match a:
    case Some{x}: narrow_word(w,Some{x})
    case None{}:
      +low = S.compact_narrow(v,S.Word{w})
      filtered(S.subword_fits(S.Word{w},v),low,low,refl(low))

law wrapping_cast:
  for +wrap: Bool
  for +w: Nat
  for +m: Nat
  for +a: S.Value
  for +b: S.Value
  for p: Refines(a,b)
  Refines(S.convert_unsigned(wrap,S.Exact{},w,a),S.convert_unsigned(wrap,S.Modulo{m},w,b))

def wrapping_cast(wrap,w,m,a,b,p):
  match wrap:
    case False{}:
      strict(~S.checked_narrow,S.word(w),S.word(w),a,b,{==},p)
    case True{}:
      match a:
        case S.Fault{}:
          Unit{}
        case S.Good{+v}:
          %p : Refines(S.checked_narrow(S.Word{w},v),S.apply(~S.narrow,S.word(w),_))
          narrow_value(w,S.scalar(v),v)

def choose(
  a: S.Value, b: S.Value, y: S.Value, z: S.Value, u: S.Value, v: S.Value,
  p: Refines(a, b), t: Refines(y, z), f: Refines(u, v)
) -> Refines(S.choose(a, y, u), S.choose(b, z, v)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Good{S.Bit{True{}}}:
      %p : Refines(y, S.choose(_, z, v))
      t
    case S.Good{S.Bit{False{}}}:
      %p : Refines(u, S.choose(_, z, v))
      f
    case S.Good{S.Word{w}}:
      Unit{}
    case S.Good{S.Int{width, bits}}:
      Unit{}
    case S.Good{S.Float{width, bits}}:
      Unit{}
    case S.Good{S.Limit{sign, bits}}:
      Unit{}
    case S.Good{S.Power{bits}}:
      Unit{}
    case S.Good{S.Flags{xs}}:
      Unit{}
    case S.Good{S.Table{rows}}:
      Unit{}
    case S.Good{S.Row{cells}}:
      Unit{}
    case S.Good{S.PendingRow{cells}}:
      Unit{}
    case S.Good{S.EmptyRecord{}}:
      Unit{}
    case S.Good{S.Field{key, value, rest}}:
      Unit{}
    case S.Good{S.Buffer{start, xs}}:
      Unit{}
    case S.Good{S.View{i, j, d}}:
      Unit{}
    case S.Good{S.Pair{x, y}}:
      Unit{}

def compare_bits(+eq: Bool, +x: Bool, a: S.Value, b: S.Value, p: Refines(a,b)) ->
  Refines(S.compare_bits(eq,x,a),S.compare_bits(eq,x,b)):
  match a:
    case S.Fault{}: Unit{}
    case S.Good{v}:
      %p : Refines(S.compare_bits(eq,x,S.Good{v}),S.compare_bits(eq,x,_))
      refl(S.compare_bits(eq,x,S.Good{v}))

def logic(
  op: S.Op, x: Bool, a: S.Value, b: S.Value, p: Refines(a, b)
) -> Refines(S.logic(op, x, a), S.logic(op, x, b)):
  match op x:
    case S.And{} False{}:
      {==}
    case S.And{} True{}:
      p
    case S.Or{} True{}:
      {==}
    case S.Or{} False{}:
      p
    case S.Eq{} flag:
      compare_bits(True{},flag,a,b,p)
    case S.Ne{} flag:
      compare_bits(False{},flag,a,b,p)
    case S.Lt{} _:
      Unit{}
    case S.Gt{} _:
      Unit{}
    case S.Le{} _:
      Unit{}
    case S.Ge{} _:
      Unit{}
    case S.BitXor{width} _:
      Unit{}
    case S.Multiply{width} _:
      Unit{}
    case S.UnsignedDiv{_} _:
      Unit{}
    case S.SignedRem{} _:
      Unit{}
    case S.SignedDiv{_} _:
      Unit{}
    case S.SignedMul32{} _:
      Unit{}
    case S.SignedMul{check} _:
      Unit{}
    case S.WrapAdd{width} _:
      Unit{}
    case S.WrapSub{width} _:
      Unit{}
    case S.ShiftLeft{width} _:
      Unit{}
    case S.BitOr{width} _:
      Unit{}
    case S.BitAnd{width} _:
      Unit{}
    case S.AndNot64{} _:
      Unit{}
    case S.SignedLt{} _:
      Unit{}
    case S.SignedGt{} _:
      Unit{}
    case S.SignedLe{} _:
      Unit{}
    case S.SignedGe{} _:
      Unit{}
    case S.SignedLt32{} _:
      Unit{}
    case S.SignedGt32{} _:
      Unit{}
    case S.SignedLe32{} _:
      Unit{}
    case S.SignedGe32{} _:
      Unit{}
    case S.Join{n, low} _:
      Unit{}
    case S.SignedSub{} _:
      Unit{}
    case S.Sub{} _:
      Unit{}

def subtract(m: Nat, a: Nat, b: Nat) ->
  Refines(S.subtract(S.Exact{}, a, b), S.subtract(S.Modulo{m}, a, b)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Unit{}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      subtract(m, x, y)

def decide(m: Nat, check: Bool, ok: Bool, v: Nat) ->
  Refines(S.decide(check,S.Exact{},ok,v), S.decide(check,S.Modulo{m},ok,v)):
  match check ok:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      Unit{}

def operands(+k: Nat, +op: S.Math, check: Bool, m: Nat, x: Maybe<&2,S.Operand>, y: Maybe<&2,Nat>) ->
  Refines(S.operands(k,op,check,S.Exact{},x,y), S.operands(k,op,check,S.Modulo{m},x,y)):
  match x y:
    case Some{S.Plain{+a}} Some{+b}:
      decide(m,check,S.safe(op,k,a,b),S.result(op,1n+k,a,b))
    case Some{S.Packed{+bits}} Some{+b}:
      decide(m,check,S.packed_safe(op,k,bits,b),S.packed_result(op,1n+k,bits,b))
    case Some{S.Edge{+s,+i}} Some{+b}:
      decide(m,check,S.bound_safe(op,k,s,i,b),S.bound_result(op,1n+k,s,i,b))
    case Some{S.Plain{a}} None{}:
      Unit{}
    case Some{S.Packed{bits}} None{}:
      Unit{}
    case Some{S.Edge{s,i}} None{}:
      Unit{}
    case None{} _:
      Unit{}

def calculate(+k: Nat, op: S.Math, check: Bool, m: Nat, a: S.Value, b: S.Value, x: S.Value, y: S.Value,
              p: Refines(a,b), q: Refines(x,y)) ->
  Refines(S.calculate_at(k,op,check,S.Exact{},a,x), S.calculate_at(k,op,check,S.Modulo{m},b,y)):
  match a x:
    case S.Fault{} _:
      Unit{}
    case S.Good{u} S.Fault{}:
      Unit{}
    case S.Good{u} S.Good{v}:
      %p : Refines(S.calculate_at(k,op,check,S.Exact{},S.Good{u},S.Good{v}),
                   S.calculate_at(k,op,check,S.Modulo{m},_,y))
      %q : Refines(S.calculate_at(k,op,check,S.Exact{},S.Good{u},S.Good{v}),
                   S.calculate_at(k,op,check,S.Modulo{m},S.Good{u},_))
      operands(k,op,check,m,S.literal(u),S.pattern(v))

def debit(m: Nat, negative: Bool, a: Nat, b: Nat) ->
  Refines(S.debit(S.Exact{}, negative, a, b), S.debit(S.Modulo{m}, negative, a, b)):
  match negative:
    case True{}:
      Unit{}
    case False{}:
      subtract(m, a, b)

def arithmetic(
  op: S.Op, m: Nat, +a: Nat, +b: Nat
) -> Refines(S.arithmetic(op, S.Exact{}, a, b), S.arithmetic(op, S.effective(S.Modulo{m},op), a, b)):
  match op:
    case S.BitXor{width}:
      {==}
    case S.Multiply{width}:
      {==}
    case S.UnsignedDiv{residue}:
      refl(S.unsigned_divide(residue,a,b))
    case S.SignedRem{}:
      refl(S.remainder(a,b))
    case S.SignedDiv{check}:
      refl(S.divide(check,a,b))
    case S.SignedMul32{}:
      decide(m,False{},S.product_fits_at(31n,a,b),S.multiply(32n,a,b))
    case S.SignedMul{check}:
      decide(m,check,S.product_fits(a,b),S.multiply(64n,a,b))
    case S.WrapAdd{width}:
      {==}
    case S.WrapSub{width}:
      {==}
    case S.ShiftLeft{width}:
      {==}
    case S.BitOr{width}:
      {==}
    case S.BitAnd{width}:
      {==}
    case S.AndNot64{}:
      {==}
    case S.SignedLt{}:
      {==}
    case S.SignedGt{}:
      {==}
    case S.SignedLe{}:
      {==}
    case S.SignedGe{}:
      {==}
    case S.SignedLt32{}:
      {==}
    case S.SignedGt32{}:
      {==}
    case S.SignedLe32{}:
      {==}
    case S.SignedGe32{}:
      {==}
    case S.Join{n, True{}}:
      {==}
    case S.Join{n, False{}}:
      {==}
    case S.SignedSub{}:
      debit(m, Z.high(63n, a), a, b)
    case S.Sub{}:
      subtract(m, a, b)
    case S.And{}:
      Unit{}
    case S.Or{}:
      Unit{}
    case S.Eq{}:
      {==}
    case S.Ne{}:
      {==}
    case S.Lt{}:
      {==}
    case S.Gt{}:
      {==}
    case S.Le{}:
      {==}
    case S.Ge{}:
      {==}

def by_power(mul: Bool,+op: S.Op,+m: Nat,+x: Nat,+bits: Nat) ->
  Refines(S.by_power(mul,op,S.Exact{},x,bits),
          S.by_power(mul,op,S.effective(S.Modulo{m},op),x,bits)):
  match mul:
    case True{}: arithmetic(op,m,x,S.factor(x,bits))
    case False{}: refl(S.threshold(op,False{},bits,x))

def by_bits(+test: Maybe<&2,Bool>, +op: S.Op, +policy: S.Policy, +x: Nat, +bits: List<&2,Bool>) ->
  Refines(S.by_bits(test,op,S.Exact{},x,bits), S.by_bits(test,op,policy,x,bits)):
  match test:
    case Some{check}:
      match policy:
        case S.Exact{}:
          refl(S.decide(check,S.Exact{},S.literal_fits(x,bits),S.by_literal(64n,x,bits)))
        case S.Modulo{m}:
          decide(m,check,S.literal_fits(x,bits),S.by_literal(64n,x,bits))
    case None{}:
      refl(S.with_flags(op,x,bits))

def right(
  op: S.Op, m: Nat, x: Nat, a: S.Value, b: S.Value, p: Refines(a, b)
) -> Refines(S.right(op, S.Exact{}, x, a), S.right(op, S.effective(S.Modulo{m},op), x, b)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Good{S.Bit{t}}:
      Unit{}
    case S.Good{S.Int{width, bits}}:
      Unit{}
    case S.Good{S.Float{width, bits}}:
      Unit{}
    case S.Good{S.Limit{True{}, bits}}:
      %p : Refines(S.negative(op, bits, x), S.right(op, S.effective(S.Modulo{m},op), x, _))
      refl(S.negative(op, bits, x))
    case S.Good{S.Limit{False{}, bits}}:
      %p : Refines(S.threshold(op, True{}, bits, x), S.right(op, S.effective(S.Modulo{m},op), x, _))
      refl(S.threshold(op, True{}, bits, x))
    case S.Good{S.Flags{bits}}:
      +op = op
      %p : Refines(S.by_bits(S.checked_product(op),op,S.Exact{},x,bits), S.right(op,S.effective(S.Modulo{m},op),x,_))
      by_bits(S.checked_product(op),op,S.effective(S.Modulo{m},op),x,bits)
    case S.Good{S.Power{bits}}:
      +op = op
      %p : Refines(S.by_power(S.product(op),op,S.Exact{},x,bits), S.right(op,S.effective(S.Modulo{m},op),x,_))
      by_power(S.product(op),op,m,x,bits)
    case S.Good{S.Table{rows}}:
      Unit{}
    case S.Good{S.Row{cells}}:
      Unit{}
    case S.Good{S.PendingRow{cells}}:
      Unit{}
    case S.Good{S.EmptyRecord{}}:
      Unit{}
    case S.Good{S.Field{key, value, rest}}:
      Unit{}
    case S.Good{S.Buffer{start, xs}}:
      Unit{}
    case S.Good{S.View{i, j, d}}:
      Unit{}
    case S.Good{S.Pair{x, y}}:
      Unit{}
    case S.Good{S.Word{y}}:
      %p : Refines(S.right(op, S.Exact{}, x, S.word(y)), S.right(op, S.effective(S.Modulo{m},op), x, _))
      arithmetic(op, m, x, y)

def combine(op: S.Op, bits: List<&2,Bool>, x: S.Value, y: S.Value, q: Refines(x,y)) ->
  Refines(S.combine(x,op,bits), S.combine(y,op,bits)):
  match x:
    case S.Fault{}:
      Unit{}
    case S.Good{v}:
      %q : Refines(S.combine(S.Good{v},op,bits), S.combine(_,op,bits))
      refl(S.combine(S.Good{v},op,bits))

def from_boundary(low: Bool,op: S.Op,k: Nat,x: S.Value,y: S.Value,q: Refines(x,y)) ->
  Refines(S.from_boundary(x,low,op,k),S.from_boundary(y,low,op,k)):
  match x:
    case S.Fault{}: Unit{}
    case S.Good{v}:
      %q : Refines(S.from_boundary(S.Good{v},low,op,k),S.from_boundary(_,low,op,k))
      refl(S.from_boundary(S.Good{v},low,op,k))

def left_product(+op: S.Op,+m: Nat,+bits: Nat,+b: Maybe<&2,Nat>) ->
  Refines(S.left_product(op,S.Exact{},bits,b),S.left_product(op,S.effective(S.Modulo{m},op),bits,b)):
  match b:
    case Some{+x}: arithmetic(op,m,S.factor(x,bits),x)
    case None{}: Unit{}

def from_power(mul: Bool,+op: S.Op,+m: Nat,+bits: Nat,+x: S.Value,+y: S.Value,q: Refines(x,y)) ->
  Refines(S.from_power(mul,op,S.Exact{},bits,x),
          S.from_power(mul,op,S.effective(S.Modulo{m},op),bits,y)):
  match mul:
    case True{}:
      match x:
        case S.Fault{}: Unit{}
        case S.Good{v}:
          %q : Refines(S.left_product(op,S.Exact{},bits,S.pattern(v)),S.from_power(True{},op,S.effective(S.Modulo{m},op),bits,_))
          left_product(op,m,bits,S.pattern(v))
    case False{}: combine(op,B.unit64(bits),x,y,q)

def float_compare(enabled: Bool, op: S.Op, width: Nat, bits: Nat, x: S.Value, y: S.Value, q: Refines(x,y)) ->
  Refines(S.float_compare(enabled,x,op,width,bits), S.float_compare(enabled,y,op,width,bits)):
  match enabled x:
    case False{} _: Unit{}
    case True{} S.Fault{}: Unit{}
    case True{} S.Good{v}:
      %q : Refines(S.float_compare(True{},S.Good{v},op,width,bits), S.float_compare(True{},_,op,width,bits))
      refl(S.float_compare(True{},S.Good{v},op,width,bits))

def binary(
  op: S.Op, m: Nat, a: S.Value, b: S.Value, x: S.Value, y: S.Value,
  p: Refines(a, b), q: Refines(x, y)
) -> Refines(S.binary(op, S.Exact{}, a, x), S.binary(op, S.Modulo{m}, b, y)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Good{S.Bit{t}}:
      %p : Refines(S.logic(op, t, x), S.binary(op, S.Modulo{m}, _, y))
      logic(op, t, x, y, q)
    case S.Good{S.Word{n}}:
      %p : Refines(S.right(op, S.Exact{}, n, x), S.binary(op, S.Modulo{m}, _, y))
      right(op, m, n, x, y, q)
    case S.Good{S.Int{width, bits}}:
      Unit{}
    case S.Good{S.Float{width, bits}}:
      +op = op
      %p : Refines(S.float_compare(S.float_relation(op),x,op,width,bits), S.binary(op,S.Modulo{m},_,y))
      float_compare(S.float_relation(op),op,width,bits,x,y,q)
    case S.Good{S.Limit{low,bits}}:
      %p : Refines(S.from_boundary(x,low,op,bits), S.binary(op,S.Modulo{m},_,y))
      from_boundary(low,op,bits,x,y,q)
    case S.Good{S.Power{bits}}:
      +op = op
      %p : Refines(S.from_power(S.product(op),op,S.Exact{},bits,x), S.binary(op,S.Modulo{m},_,y))
      from_power(S.product(op),op,m,bits,x,y,q)
    case S.Good{S.Flags{xs}}:
      %p : Refines(S.combine(x,op,xs), S.binary(op,S.Modulo{m},_,y))
      combine(op,xs,x,y,q)
    case S.Good{S.Table{rows}}:
      Unit{}
    case S.Good{S.Row{cells}}:
      Unit{}
    case S.Good{S.PendingRow{cells}}:
      Unit{}
    case S.Good{S.EmptyRecord{}}:
      Unit{}
    case S.Good{S.Field{key, value, rest}}:
      Unit{}
    case S.Good{S.Buffer{start, xs}}:
      Unit{}
    case S.Good{S.View{i, j, d}}:
      Unit{}
    case S.Good{S.Pair{u, v}}:
      Unit{}

# In the successful cases rewrite the machine environment at the newly
# bound symbol. The tail induction hypothesis then uses a common environment.
def next(refresh: Bool, sym: Nat, env: G.Env, body: G.Expr, p: S.Policy, value: S.Value) -> S.Value:
  S.stage(refresh,value,+v => G.execute(body,G.Bind{sym,v,env},p))

def strict_let(flag: Bool, +sym: Nat, +env: G.Env, +body: G.Expr, +p: S.Policy, +v: S.Value) ->
  {next(flag,sym,env,body,p,v) == S.seq(v,G.execute(body,G.Bind{sym,v,env},p)) : S.Value}:
  match flag v:
    case False{} _:
      {==}
    case True{} S.Fault{}:
      {==}
    case True{} S.Good{x}:
      {==}

def bind(
  sym: Nat, env: G.Env, body: G.Expr, m: Nat,
  a: S.Value, b: S.Value, p: Refines(a, b),
  ih: Refines(G.execute(body, G.Bind{sym, a, env}, S.Exact{}),
              G.execute(body, G.Bind{sym, a, env}, S.Modulo{m}))
) -> Refines(S.seq(a, G.execute(body, G.Bind{sym, a, env}, S.Exact{})),
             S.seq(b, G.execute(body, G.Bind{sym, b, env}, S.Modulo{m}))):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Good{v}:
      %p : Refines(G.execute(body, G.Bind{sym, S.Good{v}, env}, S.Exact{}), S.seq(_, G.execute(body, G.Bind{sym, _, env}, S.Modulo{m})))
      ih

def staged(
  +flag: Bool, +sym: Nat, +env: G.Env, +body: G.Expr, +m: Nat,
  +a: S.Value, +b: S.Value, p: Refines(a, b),
  ih: Refines(G.execute(body, G.Bind{sym, a, env}, S.Exact{}),
              G.execute(body, G.Bind{sym, a, env}, S.Modulo{m}))
) -> Refines(next(flag,sym,env,body,S.Exact{},a), next(flag,sym,env,body,S.Modulo{m},b)):
  +left = next(flag,sym,env,body,S.Exact{},a)
  +right = next(flag,sym,env,body,S.Modulo{m},b)
  +x = S.seq(a,G.execute(body,G.Bind{sym,a,env},S.Exact{}))
  +y = S.seq(b,G.execute(body,G.Bind{sym,b,env},S.Modulo{m}))
  %Equal.sym(S.Value,left,x,strict_let(flag,sym,env,body,S.Exact{},a)) : Refines(_,right)
  %Equal.sym(S.Value,right,y,strict_let(flag,sym,env,body,S.Modulo{m},b)) : Refines(x,_)
  bind(sym,env,body,m,a,b,p,ih)

def scan(op: S.Op, byte: Nat, a: S.Value, b: S.Value, x: S.Value, y: S.Value,
         p: Refines(a, b), q: Refines(x, y)) ->
  Refines(S.scan(op, byte, a, x), S.scan(op, byte, b, y)):
  match a x:
    case S.Fault{} _:
      Unit{}
    case S.Good{z} S.Fault{}:
      Unit{}
    case S.Good{u} S.Good{v}:
      %p : Refines(S.scan(op, byte, S.Good{u}, S.Good{v}), S.scan(op, byte, _, y))
      %q : Refines(S.scan(op, byte, S.Good{u}, S.Good{v}), S.scan(op, byte, S.Good{u}, _))
      refl(S.scan(op, byte, S.Good{u}, S.Good{v}))

def update(record: S.Value, key: Nat, a: S.Value, b: S.Value, same: Refines(a, b)) ->
  Refines(S.update(a, record, key), S.update(b, record, key)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Good{v}:
      %same : Refines(S.update(S.Good{v}, record, key), S.update(_, record, key))
      refl(S.update(S.Good{v}, record, key))

def resume_both(part: S.Atom,
    f: @+a:S.Value -> @+b:S.Value -> S.Value,
    g: @+a:S.Value -> @+b:S.Value -> S.Value,
    ih: @+a:S.Value -> @+b:S.Value -> Refines(f(a,b),g(a,b))) ->
  Refines(S.resume(S.Good{part},f),S.resume(S.Good{part},g)):
  match part:
    case S.Pair{x,y}:
      ih(S.Good{x},S.Good{y})
    case S.Bit{b}:
      {==}
    case S.Word{x}:
      {==}
    case S.Limit{s,n}:
      {==}
    case S.Power{n}:
      {==}
    case S.Flags{bits}:
      {==}
    case S.Int{w,n}:
      {==}
    case S.Float{w,n}:
      {==}
    case S.View{i,j,xs}:
      {==}
    case S.Buffer{xs,ys}:
      {==}
    case S.Table{rows}:
      {==}
    case S.Row{cells}:
      {==}
    case S.PendingRow{cells}:
      {==}
    case S.EmptyRecord{}:
      {==}
    case S.Field{i,x,xs}:
      {==}

def resume(x: S.Value, y: S.Value, p: Refines(x,y),
    f: @+a:S.Value -> @+b:S.Value -> S.Value,
    g: @+a:S.Value -> @+b:S.Value -> S.Value,
    ih: @+a:S.Value -> @+b:S.Value -> Refines(f(a,b),g(a,b))) ->
  Refines(S.resume(x,f),S.resume(y,g)):
  match x:
    case S.Fault{}:
      Unit{}
    case S.Good{v}:
      %p : Refines(S.resume(S.Good{v},f),S.resume(_,g))
      resume_both(v,f,g,ih)

def slice_result(+row: Bool, +a: S.Value, +b: S.Value, p: Refines(a,b)) ->
  Refines(G.slice_value(row,a),G.slice_value(row,b)):
  match row:
    case True{}: unary(~S.as_slice,a,b,p,{==})
    case False{}: unary(~S.argument,a,b,p,{==})

law execute_simulation:
  for +e: G.Expr
  for +env: G.Env
  for +m: Nat
  Refines(G.execute(e, env, S.Exact{}), G.execute(e, env, S.Modulo{m}))

def execute_simulation(e, env, m):
  match e:
    case G.Step{+out, +state, body, +rest}:
      resume(G.execute(body,env,S.Exact{}), G.execute(body,env,S.Modulo{m}),
        execute_simulation(body,env,m),
        +a => +b => G.execute(rest,G.Bind{state,b,G.Bind{out,a,env}},S.Exact{}),
        +a => +b => G.execute(rest,G.Bind{state,b,G.Bind{out,a,env}},S.Modulo{m}),
        +a => +b => execute_simulation(rest,G.Bind{state,b,G.Bind{out,a,env}},m))
    case G.SearchVia{record, field, key, narrow, target, other, column, small, wanted, start}:
      search_via(G.lookup(env,wanted),G.execute(start,env,S.Exact{}),G.execute(start,env,S.Modulo{m}),
        S.member(G.lookup(env,record),field),key,narrow,S.member(G.lookup(env,target),other),column,small,
        execute_simulation(start,env,m))
    case G.Search{record, field, key, narrow, column, small, wanted, start}:
      search(G.lookup(env,wanted),G.execute(start,env,S.Exact{}),G.execute(start,env,S.Modulo{m}),
             S.member(G.lookup(env,record),field),key,narrow,column,small,execute_simulation(start,env,m))
    case G.LinkedRows{record, field, key, narrow, column, small, target, other, start}:
      linked(G.execute(start,env,S.Exact{}),G.execute(start,env,S.Modulo{m}),
             S.member(G.lookup(env,record),field),key,narrow,column,small,S.member(G.lookup(env,target),other),
             execute_simulation(start,env,m))
    case G.GuardedRows{record, field, key, narrow, column, small, target, other, test, start}:
      guarded(G.execute(start,env,S.Exact{}),G.execute(start,env,S.Modulo{m}),
             S.member(G.lookup(env,record),field),key,narrow,column,small,S.member(G.lookup(env,target),other),test,
             execute_simulation(start,env,m))
    case G.Chain{record, field, key, narrow, gate, start}:
      chain(G.execute(start,env,S.Exact{}),G.execute(start,env,S.Modulo{m}),
            S.member(G.lookup(env,record),field),key,narrow,gate,execute_simulation(start,env,m))
    case G.Follow{record, field, key, narrow, gate, start}:
      follow(G.execute(start,env,S.Exact{}),G.execute(start,env,S.Modulo{m}),
             S.member(G.lookup(env,record),field),key,narrow,gate,execute_simulation(start,env,m))
    case G.Trail{record, field, key, below, limit, previous, at}:
      refl(S.trail(S.member(G.lookup(env,record),field),key,below,G.lookup(env,limit),G.lookup(env,previous),G.lookup(env,at)))
    case G.OpenTable{record, field, target, other}:
      refl(S.open_table(S.member(G.lookup(env,record),field),S.member(G.lookup(env,target),other)))
    case G.Earlier{record, field, key, narrow}:
      refl(S.earlier(S.member(G.lookup(env,record),field),key,narrow))
    case G.Below{record, field, key, narrow, limit}:
      below(G.execute(limit,env,S.Exact{}),G.execute(limit,env,S.Modulo{m}),
            S.member(G.lookup(env,record),field),key,narrow,execute_simulation(limit,env,m))
    case G.RowsWithin{record, field, key, narrow, target, other}:
      refl(S.rows_within(S.member(G.lookup(env,record),field),key,narrow,S.member(G.lookup(env,target),other)))
    case G.ChildLists{record, field, first, next, others}:
      refl(S.child_lists(S.member(G.lookup(env,record),field),first,next,others))
    case G.Bitmap{record, data, summary, after}:
      +x = G.lookup(env,record)
      refl(S.bitmap(S.member(x,data),S.member(x,summary),G.lookup(env,after)))
    case G.ValidViews{record, field, lo, hi, bytes}:
      +x = G.lookup(env,record)
      refl(S.valid_views(S.member(x,field),lo,hi,S.member(x,bytes)))
    case G.ShortCells{record, field, key}:
      refl(S.short_cells(S.member(G.lookup(env,record),field),key))
    case G.Negatives{record, field, key}:
      refl(S.negatives(S.member(G.lookup(env,record),field),key))
    case G.SingleCells{record, field}:
      refl(S.single_cells(S.member(G.lookup(env,record),field)))
    case G.Reaches{record, field, routes, last, start, depth}:
      refl(S.reaches(G.lookup(env,record),field,routes,last,G.lookup(env,start),G.level(env,depth)))
    case G.Ends{record, field, routes, start}:
      refl(S.ends(G.lookup(env,record),field,routes,G.lookup(env,start)))
    case G.Tours{record, field, other, hops, start}:
      refl(S.tours(G.lookup(env,record),field,other,hops,G.lookup(env,start)))
    case G.VisitsTwo{record, field, other, hops, last, start, depth}:
      refl(S.visits_two(G.lookup(env,record),field,other,hops,last,G.lookup(env,start),G.level(env,depth)))
    case G.ValidRuns{record, field, first, count, target}:
      +x = G.lookup(env,record)
      refl(S.valid_runs(S.member(x,field),first,count,S.member(x,target)))
    case G.RankedLayout{record, types, nodes, key, shape}:
      +owner = G.lookup(env,record)
      refl(S.ranked_layout(shape,S.member(owner,nodes),S.member(owner,types),G.lookup(env,key)))
    case G.RankedRegion{record,types,nodes,key,shape,arrays,tuple,first,memo}:
      +owner = G.lookup(env,record)
      refl(S.region_entry(shape,arrays,tuple,first,memo,S.member(owner,nodes),S.member(owner,types),G.lookup(env,key)))
    case G.RankedClone{record,types,nodes,key,depth,shape,arrays,tuple,first,fixed,growing}:
      +owner = G.lookup(env,record)
      refl(S.clone_entry(shape,arrays,tuple,first,fixed,growing,S.member(owner,nodes),S.member(owner,types),G.lookup(env,key),G.lookup(env,depth)))
    case G.RankedTail{record,types,nodes,key,shape,arrays,tuple,first,fixed,memo,tails}:
      +owner = G.lookup(env,record)
      refl(S.ranked_tail(shape,arrays,tuple,first,fixed,memo,tails,S.member(owner,nodes),S.member(owner,types),G.lookup(env,key)))
    case G.RankedFrame{record,types,nodes,key,shape,arrays,tuple,first,fixed,memo,tails,frames}:
      +owner = G.lookup(env,record)
      refl(S.ranked_frame(shape,arrays,tuple,first,fixed,memo,tails,frames,S.member(owner,nodes),S.member(owner,types),G.lookup(env,key)))
    case G.RankedStorage{record,types,nodes,key,shape,arrays,tuple,first,fixed}:
      +owner = G.lookup(env,record)
      refl(S.ranked_storage(shape,arrays,tuple,first,fixed,S.member(owner,nodes),S.member(owner,types),G.lookup(env,key)))
    case G.RankedPrefix{record,types,nodes,key,shape,arrays}:
      +owner = G.lookup(env,record)
      refl(S.prefix_entry(shape,arrays,S.member(owner,nodes),S.member(owner,types),G.lookup(env,key)))
    case G.RankedImage{record, types, nodes, key, shape,arrays}:
      +owner = G.lookup(env,record)
      refl(S.ranked_image(shape,arrays,S.member(owner,nodes),S.member(owner,types),G.lookup(env,key)))
    case G.Walk{record, field, slot, test, stop, found, step, finish}:
      Unit{}
    case G.Passes{record, extent, field, slot, test, step, next}:
      Unit{}
    case G.Span{source,slot,stop,found,finish}:
      Unit{}
    case G.Across{source,body}:
      Unit{}
    case G.Each{src, item, index, acc, body, finish}:
      Unit{}
    case G.GrowRecord{array,target,bytes}:
      refl(S.grow_record(G.lookup(env,array),G.lookup(env,target),bytes))
    case G.GrowThrough{array,last,bytes}:
      refl(S.grow_through(G.lookup(env,array),G.lookup(env,last),bytes))
    case G.ScratchByte{byte,padding}:
      refl(S.scratch_byte(G.lookup(env,byte),padding))
    case G.CursorPrefix{result}:
      refl(S.cursor_prefix(G.lookup(env,result)))
    case G.ZeroBytes{n}:
      refl(S.buffer(S.zero_rows(n)))
    case G.CursorSuffix{data,start}:
      refl(S.apply(~S.suffix,G.lookup(env,data),G.lookup(env,start)))
    case G.SignedText{value}:
      refl(S.signed_text(G.lookup(env,value)))
    case G.SliceGroups{signed,dest,offset,input}:
      refl(S.slice_groups(signed,G.lookup(env,dest),G.lookup(env,offset),G.lookup(env,input)))
    case G.GrowScalar{array,target}:
      refl(S.grow_scalar(G.lookup(env,array),G.lookup(env,target)))
    case G.Loop{limit, out, state, body}:
      Unit{}
    case G.RankedTree{record,keys,links,body}:
      Unit{}
    case G.DepthTree{record,keys,links,body}:
      Unit{}
    case G.Deep{record,links,limit,body}:
      Unit{}
    case G.Rounds{limit,body}:
      Unit{}
    case G.Expanded{body}:
      execute_simulation(body,env,m)
    case G.Ranked{record,keys,links,body}:
      Unit{}
    case G.Limited{last,depth,body}:
      Unit{}
    case G.LimitedRows{record,table,body}:
      Unit{}
    case G.Recur{}:
      Unit{}
    case G.ShortFold{owner,cursor,acc,tmp,gate,step}:
      Unit{}
    case G.Fold{owner,cursor,acc,tmp,gate,step}:
      Unit{}
    case G.Relay{owner,source,field,cursor,tmp,gate,step}:
      Unit{}
    case G.SignedShr{x, y}:
      strict(~S.shr_signed, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Abort{}:
      Unit{}
    case G.Update{sym, ordinal, x}:
      update(G.lookup(env, sym), ordinal, G.execute(x, env, S.Exact{}),
        G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m))
    case G.Member{sym, ordinal}:
      refl(S.member(G.lookup(env, sym), ordinal))
    case G.Name{sym}:
      refl(G.lookup(env, sym))
    case G.Known{frame, shape, slot}:
      refl(S.answered(shape, G.lookup(env, slot), G.given(frame, env)))
    case G.Boolean{b}:
      {==}
    case G.Literal32{groups}:
      {==}
    case G.WidenUnsigned{source,target,x}:
      unary(~S.widen_unsigned,G.execute(x,env,S.Exact{}),G.execute(x,env,S.Modulo{m}),execute_simulation(x,env,m),{==})
    case G.Magnitude{groups}:
      {==}
    case G.NamedMagnitude{slot,groups}:
      {==}
    case G.NamedLimit{slot,bits}:
      {==}
    case G.NamedPower{slot, bits}:
      {==}
    case G.Constant{slot, n}:
      {==}
    case G.Power{bits}:
      {==}
    case G.Boundary{sign, bits}:
      {==}
    case G.Integer{n}:
      {==}
    case G.First{x}:
      unary(~S.first, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Second{x}:
      unary(~S.second, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Settle{x}:
      unary(~S.settle, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.DropRow{x}:
      unary(~S.drop_row, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.From32{x}:
      unary(~S.from32, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Ctz64{x}:
      unary(~S.ctz64, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.From64{x}:
      unary(~S.from64, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.To32{x}:
      unary(~S.to32, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.To64{x}:
      unary(~S.to64, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.FloatBytes{x}:
      unary(~S.float_bytes, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Demote{x}:
      unary(~S.demote, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Promote{x}:
      unary(~S.promote, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Ordered{x}:
      unary(~S.ordered, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.WrapI8{x}:
      unary(~S.wrap_i8, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.WrapI16{x}:
      unary(~S.wrap_i16, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Widen8{x}:
      unary(~S.widen8, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.CastInt{+k, x}:
      +v = G.execute(x,env,S.Exact{})
      +w = G.execute(x,env,S.Modulo{m})
      filtered(S.fits_int(k,v), S.apply(~S.int_low,S.word(1n+k),v), S.apply(~S.int_low,S.word(1n+k),w),
        strict(~S.int_low,S.word(1n+k),S.word(1n+k),v,w,{==},execute_simulation(x,env,m)))
    case G.Widen16{x}:
      unary(~S.widen16, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Cast32{x}:
      +v = G.execute(x,env,S.Exact{})
      +w = G.execute(x,env,S.Modulo{m})
      filtered(S.fits32(v), S.apply(~S.narrow,S.word(32n),v), S.apply(~S.narrow,S.word(32n),w),
        strict(~S.narrow,S.word(32n),S.word(32n),v,w,{==},execute_simulation(x,env,m)))
    case G.Widen32{x}:
      unary(~S.widen32, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Reinterpret{w, x}:
      execute_simulation(x, env, m)
    case G.Length{x}:
      unary(~S.length, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.AsSlice{+x}:
      slice_result(G.indexed(x), G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m))
    case G.Part{x}:
      unary(~S.part, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Call{id, frame}:
      execute_simulation(frame, env, m)
    case G.Index{x, y}:
      strict(~S.index, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Column{x, y}:
      strict(~S.column, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Endpoint{x, y}:
      strict(~S.endpoint, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Limit{x, y}:
      strict(~S.capped, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Slice{x, y}:
      strict(~S.subview, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.While{x, y, op, byte}:
      scan(op, byte, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
           G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
           execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Literal{xs}:
      {==}
    case G.EmptyView{}:
      {==}
    case G.EmptyBytes{}:
      {==}
    case G.Append{x, y}:
      strict(~S.splice, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.NoRows{}:
      {==}
    case G.EmptyRow{}:
      {==}
    case G.MaskWord{width}:
      {==}
    case G.RowCell{x, y}:
      strict(~S.row_cell, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.EmptyFields{}:
      {==}
    case G.Fields{i, x, y}:
      put_field(i, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
                G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
                execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.PushRow{x, y}:
      strict(~S.push_row, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Revise{x, y}:
      strict(~S.revise, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Resize{x, y}:
      strict(~S.resize, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Fit{x, y}:
      strict(~S.fit, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Clear{x}:
      unary(~S.clear, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Linked{x, y}:
      strict(~S.listed, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Push{x, y}:
      strict(~S.push, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.StoreByte{x, y}:
      strict(~S.store_byte, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Shr{x, y}:
      strict(~S.shr, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Unsigned{x}:
      unary(~S.unsigned, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.CheckedSigned{k, x}:
      +v = G.execute(x,env,S.Exact{})
      filtered(S.unsigned_fits(k,v),v,G.execute(x,env,S.Modulo{m}),execute_simulation(x,env,m))
    case G.CheckedNarrow{+w, x}:
      wrapping_cast(Nat.is_eq(w,32n),w,m,G.execute(x, env, S.Exact{}),G.execute(x, env, S.Modulo{m}),
                    execute_simulation(x,env,m))
    case G.Narrow{+w, x}:
      strict(~S.narrow, S.word(w), S.word(w), G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             {==}, execute_simulation(x, env, m))
    case G.Advance{x, y}:
      strict(~S.advance, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Pair{x, y}:
      strict(~S.pair, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.CastU64{x}:
      execute_simulation(x, env, m)
    case G.WrapU64{x}:
      execute_simulation(x, env, m)
    case G.Not{x}:
      unary(~S.invert, G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m), {==})
    case G.Compute32{op, x, y}:
      calculate(31n, op, False{}, m,
                G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
                G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
                execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Compute{op, check, x, y}:
      calculate(63n, op, check, m,
                G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
                G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
                execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.Binary{op, x, y}:
      binary(op, m,
             G.execute(x, env, S.Exact{}), G.execute(x, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             execute_simulation(x, env, m), execute_simulation(y, env, m))
    case G.If{c, y, n}:
      choose(G.execute(c, env, S.Exact{}), G.execute(c, env, S.Modulo{m}),
             G.execute(y, env, S.Exact{}), G.execute(y, env, S.Modulo{m}),
             G.execute(n, env, S.Exact{}), G.execute(n, env, S.Modulo{m}),
             execute_simulation(c, env, m), execute_simulation(y, env, m), execute_simulation(n, env, m))
    case G.Let{sym, x, tail}:
      +v = G.execute(x, env, S.Exact{})
      staged(G.replaces(sym,x), sym, env, tail, m, v, G.execute(x, env, S.Modulo{m}), execute_simulation(x, env, m),
           execute_simulation(tail, G.Bind{sym, v, env}, m))
    case G.Return{x}:
      execute_simulation(x, env, m)
    case G.Block{x}:
      execute_simulation(x, env, m)
    case G.Share{x}:
      execute_simulation(x, env, m)

law simulation:
  for +e: G.Expr
  for +env: G.Env
  for +m: Nat
  Refines(G.eval(e, env, S.Exact{}), G.eval(e, env, S.Modulo{m}))

def simulation(e, env, m):
  execute_simulation(G.prepare(e,env),env,m)

def HasAnswer(x: Maybe<&2, Bool>) -> Type:
  match x:
    case None{}:
      Empty
    case Some{b}:
      Unit

def impossible(
  b: Bool, p: {None{} == Some{b} : Maybe<&2, Bool>}
) -> Empty:
  %Equal.sym(Maybe<&2, Bool>, None{}, Some{b}, p) : HasAnswer(_)
  Unit{}

def answer(
  x: S.Value, y: S.Value, b: Bool, h: Refines(x, y),
  p: {S.predicate(x) == Some{b} : Maybe<&2, Bool>}
) -> {S.predicate(y) == Some{b} : Maybe<&2, Bool>}:
  match x:
    case S.Fault{}:
      Empty.absurd({S.predicate(y) == Some{b} : Maybe<&2, Bool>}, impossible(b, p))
    case S.Good{t}:
      %h : {S.predicate(_) == Some{b} : Maybe<&2, Bool>}
      p

def success(
  +e: G.Expr, +env: G.Env, +m: Nat, b: Bool,
  p: {S.predicate(G.eval(e, env, S.Exact{})) == Some{b} : Maybe<&2, Bool>}
) -> {S.predicate(G.eval(e, env, S.Modulo{m})) == Some{b} : Maybe<&2, Bool>}:
  answer(G.eval(e, env, S.Exact{}), G.eval(e, env, S.Modulo{m}), b, simulation(e, env, m), p)

def returned(+e: G.Expr, +env: G.Env, +m: Nat, v: S.Atom,
  p: {G.eval(e, env, S.Exact{}) == S.Good{v} : S.Value}
) -> {G.eval(e, env, S.Modulo{m}) == S.Good{v} : S.Value}:
  Equal.sym(S.Value, S.Good{v}, G.eval(e, env, S.Modulo{m}),
    %p : Refines(_, G.eval(e, env, S.Modulo{m}))
    simulation(e, env, m))

def duplicate(-A: Type, -x: A, -y: A, p: {x == y : A}) -> {x == y : A} & {x == y : A}:
  %p : {x == _ : A} & {x == _ : A}
  ({==}, {==})

def both(-P: Type, -Q: Type, ps: P & P, f: P -> Q) -> P & Q:
  (p, q) = ps
  (p, f(q))

def together(-A: Data, -B: Data, -answer: A -> B, -model: B, -machine: B,
  total: (&x:A -> {model == answer(x) : B}),
  carry: @x:A -> {model == answer(x) : B} -> {machine == answer(x) : B}
) -> (&x:A -> {model == answer(x) : B} & {machine == answer(x) : B}):
  (+x, ok) = total
  (x, both({model == answer(x) : B}, {machine == answer(x) : B},
           duplicate(B, model, answer(x), ok), p => carry(x, p)))

# Simple total functions reduce to a successful constructor on symbolic
# inputs. More complex functions supply the witness in PROOF.bend.
def bit_result(x: Maybe<&2, Bool>, ok: HasAnswer(x)) ->
  (&b:Bool -> {x == Some{b} : Maybe<&2, Bool>}):
  match x:
    case None{}:
      match ok:
    case Some{b}:
      (b, {==})

def Defined(v: S.Value) -> Type:
  match v:
    case S.Fault{}:
      Empty
    case S.Good{x}:
      Unit

def value_result(x: S.Value, ok: Defined(x)) ->
  (&v:S.Atom -> {x == S.Good{v} : S.Value}):
  match x:
    case S.Fault{}:
      match ok:
    case S.Good{v}:
      (v, {==})
