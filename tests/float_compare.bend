import Base
import ./Bits.bend as B
import ./FloatCast.bend as F
import ./Semantics.bend as S

# In the unsigned comparison of two bit lists, the low bit decides
# only when all higher bits agree.
def below(c: Cmp, tie: Bool) -> Bool:
  match c:
    case LT{}: True{}
    case EQ{}: tie
    case GT{}: False{}

def carry(+x: Bool, +y: Bool, tie: Bool) -> Bool:
  Bool.pick(Bool,Bool.xor(x,y),y,tie)

def step(+a: Nat, +b: Nat, +x: Bool, +y: Bool, +tie: Bool) ->
  {below(Nat.cmp(B.push(x,a),B.push(y,b)),tie) == below(Nat.cmp(a,b),carry(x,y,tie)) : Bool}:
  match a b x y:
    case 0n 0n False{} False{}: {==}
    case 0n 0n False{} True{}: {==}
    case 0n 0n True{} False{}: {==}
    case 0n 0n True{} True{}: {==}
    case 0n 1n+b False{} False{}: {==}
    case 0n 1n+b False{} True{}: {==}
    case 0n 1n+b True{} False{}: {==}
    case 0n 1n+b True{} True{}: {==}
    case 1n+a 0n False{} False{}: {==}
    case 1n+a 0n False{} True{}: {==}
    case 1n+a 0n True{} False{}: {==}
    case 1n+a 0n True{} True{}: {==}
    case 1n+ +i 1n+ +j +l +r:
      +want = below(Nat.cmp(i,j),carry(l,r,tie))
      %Equal.sym(Nat,B.push(l,1n+i),2n+B.push(l,i),B.push_step(l,i)) :
        {below(Nat.cmp(_,B.push(r,1n+j)),tie) == want : Bool}
      %Equal.sym(Nat,B.push(r,1n+j),2n+B.push(r,j),B.push_step(r,j)) :
        {below(Nat.cmp(2n+B.push(l,i),_),tie) == want : Bool}
      step(i,j,l,r,tie)

def head(+x: Bool, +xs: List<&2,Bool>) ->
  {B.value(x <> xs) == B.push(x,B.value(xs)) : Nat}:
  match x:
    case True{}: {==}
    case False{}: {==}

def unsigned(+xs: List<&2,Bool>, +ys: List<&2,Bool>, +tie: Bool, same: {B.width(xs) == B.width(ys) : Nat}) ->
  {B.unsigned_below(xs,ys,tie) == below(Nat.cmp(B.value(xs),B.value(ys)),tie) : Bool}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} y <> +bs:
      Empty.absurd({False{} == below(Nat.cmp(0n,B.value(y <> bs)),tie) : Bool},F.nonzero(B.width(bs),same))
    case x <> +as Nil{}:
      Empty.absurd({False{} == below(Nat.cmp(B.value(x <> as),0n),tie) : Bool},
        F.nonzero(B.width(as),Equal.sym(Nat,1n+B.width(as),0n,same)))
    case +x <> +as +y <> +bs:
      +a = B.value(as)
      +b = B.value(bs)
      +next = carry(x,y,tie)
      +got = B.unsigned_below(as,bs,next)
      %Equal.sym(Nat,B.value(x <> as),B.push(x,a),head(x,as)) :
        {got == below(Nat.cmp(_,B.value(y <> bs)),tie) : Bool}
      %Equal.sym(Nat,B.value(y <> bs),B.push(y,b),head(y,bs)) :
        {got == below(Nat.cmp(B.push(x,a),_),tie) : Bool}
      %Equal.sym(Bool,below(Nat.cmp(B.push(x,a),B.push(y,b)),tie),below(Nat.cmp(a,b),next),step(a,b,x,y,tie)) :
        {got == _ : Bool}
      unsigned(as,bs,next,F.down(B.width(as),B.width(bs),same))

def directions(+x: Nat, +y: Nat) ->
  {Bool.pick(Cmp,below(Nat.cmp(x,y),False{}),LT{},
    Bool.pick(Cmp,below(Nat.cmp(y,x),False{}),GT{},EQ{})) == Nat.cmp(x,y) : Cmp}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+b: {==}
    case 1n+a 0n: {==}
    case 1n+a 1n+b: directions(a,b)

# Comparing equal-width magnitude fields gives the ordinary order of
# their unsigned encodings, including the transition to normal numbers.
def magnitude(+a: List<&2,Bool>, +b: List<&2,Bool>, +same: {B.width(a) == B.width(b) : Nat}) ->
  {S.magnitude_order(a,b) == Nat.cmp(B.value(a),B.value(b)) : Cmp}:
  +x = B.value(a)
  +y = B.value(b)
  %Equal.sym(Bool,B.unsigned_below(a,b,False{}),below(Nat.cmp(x,y),False{}),unsigned(a,b,False{},same)) :
    {Bool.pick(Cmp,_,LT{},Bool.pick(Cmp,B.unsigned_below(b,a,False{}),GT{},EQ{})) == Nat.cmp(x,y) : Cmp}
  %Equal.sym(Bool,B.unsigned_below(b,a,False{}),below(Nat.cmp(y,x),False{}),
    unsigned(b,a,False{},Equal.sym(Nat,B.width(a),B.width(b),same))) :
    {Bool.pick(Cmp,below(Nat.cmp(x,y),False{}),LT{},Bool.pick(Cmp,_,GT{},EQ{})) == Nat.cmp(x,y) : Cmp}
  directions(x,y)

# Both signs of zero compare equal. This includes the mixed-sign test,
# where the order of the signs alone would give a different result.
def empty(n: Nat) -> {S.any_bit(B.zeros(n,Nil{})) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: empty(i)

def mixed_zeros(+n: Nat, +m: Nat) ->
  {S.float_magnitudes(True{},False{},B.zeros(n,Nil{}),B.zeros(m,Nil{})) == EQ{} : Cmp}:
  %Equal.sym(Bool,S.any_bit(B.zeros(n,Nil{})),False{},empty(n)) :
    {Bool.pick(Cmp,Bool.or(_,S.any_bit(B.zeros(m,Nil{}))),LT{},EQ{}) == EQ{} : Cmp}
  %Equal.sym(Bool,S.any_bit(B.zeros(m,Nil{})),False{},empty(m)) :
    {Bool.pick(Cmp,_,LT{},EQ{}) == EQ{} : Cmp}
  {==}

# A float cannot be the left operand of a short-circuit expression.
# The result is a fault even when the right operand is still unknown.
def blocked(+op: S.Op,p: S.Policy,+w: Nat,+x: Nat,+right: S.Value,off: {S.float_relation(op) == False{} : Bool}) ->
  {S.binary(op,p,S.Good{S.Float{w,x}},right) == S.Fault{} : S.Value}:
  %Equal.sym(Bool,S.float_relation(op),False{},off) :
    {S.float_compare(_,right,op,w,x) == S.Fault{} : S.Value}
  {==}

def logic(+w: Nat,+x: Nat,+other: S.Value) ->
  {S.binary(S.And{},S.Exact{},S.Good{S.Float{w,x}},other) == S.Fault{} : S.Value} &
  {S.binary(S.Or{},S.Exact{},S.Good{S.Float{w,x}},other) == S.Fault{} : S.Value}:
  (blocked(S.And{},S.Exact{},w,x,other,{==}),blocked(S.Or{},S.Exact{},w,x,other,{==}))

def enabled() ->
  {[S.float_relation(S.Eq{}),S.float_relation(S.Ne{}),S.float_relation(S.Lt{}),S.float_relation(S.Gt{}),
    S.float_relation(S.Le{}),S.float_relation(S.Ge{})] == [True{},True{},True{},True{},True{},True{}] : List<&2,Bool>}:
  {==}

# The compact bit-list tests below the ABI cover the actual source
# operation on the represented words, without evaluating huge naturals.
def binary32(+op: S.Op, +a: List<&2,Bool>, +b: List<&2,Bool>,
             allowed: {S.float_relation(op) == True{} : Bool},
             wa: {B.width(a) == 32n : Nat}, wb: {B.width(b) == 32n : Nat}) ->
  {S.binary(op,S.Exact{},S.f32(B.value(a)),S.f32(B.value(b))) == S.compare_float_bits(op,23n,8n,a,b) : S.Value}:
  +want = S.compare_float_bits(op,23n,8n,a,b)
  %Equal.sym(Bool,S.float_relation(op),True{},allowed) :
    {S.float_compare(_,S.f32(B.value(b)),op,32n,B.value(a)) == want : S.Value}
  %wa : {S.compare_float_bits(op,23n,8n,B.digits(_,B.value(a)),B.digits(32n,B.value(b))) == want : S.Value}
  %wb : {S.compare_float_bits(op,23n,8n,B.digits(B.width(a),B.value(a)),B.digits(_,B.value(b))) == want : S.Value}
  +x = B.digits(B.width(a),B.value(a))
  +y = B.digits(B.width(b),B.value(b))
  %F.reread(a) : {S.compare_float_bits(op,23n,8n,x,y) == S.compare_float_bits(op,23n,8n,_,b) : S.Value}
  %F.reread(b) : {S.compare_float_bits(op,23n,8n,x,y) == S.compare_float_bits(op,23n,8n,x,_) : S.Value}
  {==}

def binary64(+op: S.Op, +a: List<&2,Bool>, +b: List<&2,Bool>,
             allowed: {S.float_relation(op) == True{} : Bool},
             wa: {B.width(a) == 64n : Nat}, wb: {B.width(b) == 64n : Nat}) ->
  {S.binary(op,S.Exact{},S.f64(B.value(a)),S.f64(B.value(b))) == S.compare_float_bits(op,52n,11n,a,b) : S.Value}:
  +want = S.compare_float_bits(op,52n,11n,a,b)
  %Equal.sym(Bool,S.float_relation(op),True{},allowed) :
    {S.float_compare(_,S.f64(B.value(b)),op,64n,B.value(a)) == want : S.Value}
  %wa : {S.compare_float_bits(op,52n,11n,B.digits(_,B.value(a)),B.digits(64n,B.value(b))) == want : S.Value}
  %wb : {S.compare_float_bits(op,52n,11n,B.digits(B.width(a),B.value(a)),B.digits(_,B.value(b))) == want : S.Value}
  +x = B.digits(B.width(a),B.value(a))
  +y = B.digits(B.width(b),B.value(b))
  %F.reread(a) : {S.compare_float_bits(op,52n,11n,x,y) == S.compare_float_bits(op,52n,11n,_,b) : S.Value}
  %F.reread(b) : {S.compare_float_bits(op,52n,11n,x,y) == S.compare_float_bits(op,52n,11n,x,_) : S.Value}
  {==}

def answers(+frac: Nat, +exp: Nat, +a: List<&2,Bool>, +b: List<&2,Bool>) -> List<&2,S.Value>:
  [S.compare_float_bits(S.Eq{},frac,exp,a,b), S.compare_float_bits(S.Ne{},frac,exp,a,b),
   S.compare_float_bits(S.Lt{},frac,exp,a,b), S.compare_float_bits(S.Gt{},frac,exp,a,b),
   S.compare_float_bits(S.Le{},frac,exp,a,b), S.compare_float_bits(S.Ge{},frac,exp,a,b)]
