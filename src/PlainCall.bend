import Base
import ./Bits.bend as B
import ./CallMachine.bend as CM
import ./ImmediateMachine.bend as IM
import ./Leb.bend as D
import ./LebMachine.bend as LM
import ./Parts.bend as Parts
import ./Semantics.bend as S
import ./Signed.bend as Z

# The inlined end of a function that writes bytes and no event. The buffer
# is the first changed field of its record. See CallMachine.bend.
def written(v: S.Value, key: Nat, rest: S.Atom) -> S.Value:
  match v:
    case S.Good{S.Buffer{xs,ys}}: S.Good{S.Field{key,S.Buffer{S.concat(xs,ys),Nil{}},rest}}
    case _: S.Fault{}

def carried(+p: Bool, +q: Bool, +a: S.Value, +b: S.Value, +c: S.Value, +key: Nat, +rest: S.Atom) ->
  {S.choose(S.bit(p),S.choose(S.bit(q),written(c,key,rest),written(b,key,rest)),written(a,key,rest)) ==
   written(S.choose(S.bit(p),S.choose(S.bit(q),c,b),a),key,rest) : S.Value}:
  match p q:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def state(+xs: List<&2,Nat>, +key: Nat, +rest: S.Atom) -> S.Value:
  S.Good{S.Field{key,S.Buffer{xs,Nil{}},rest}}

def slowly(+key: Nat, +rest: S.Atom, +xs: List<&2,Nat>, +tag: Nat, +x: Nat) ->
  {state(S.joined(S.concat(xs,[tag]),D.encode(10n,B.low(64n,x))),key,rest) == state(S.concat(xs,tag <> Parts.unsigned(x)),key,rest) : S.Value}:
  +ys = D.encode(10n,B.low(64n,x))
  %Equal.sym(List<&2,Nat>,S.joined(S.concat(xs,[tag]),ys),S.concat(S.concat(xs,[tag]),ys),CM.joined(S.concat(xs,[tag]),ys)) :
    {state(_,key,rest) == state(S.concat(xs,tag <> ys),key,rest) : S.Value}
  %Equal.sym(List<&2,Nat>,S.concat(S.concat(xs,[tag]),ys),S.concat(xs,tag <> ys),Parts.assoc(xs,[tag],ys)) :
    {state(_,key,rest) == state(S.concat(xs,tag <> ys),key,rest) : S.Value}
  {==}

def instruction(+key: Nat, +rest: S.Atom, +xs: List<&2,Nat>, +tag: Nat, +x: Nat, +slow: S.Value,
                last: {slow == state(S.concat(xs,tag <> Parts.unsigned(x)),key,rest) : S.Value}) ->
  {LM.select(x,state(S.concat(xs,[tag,LM.low(x)]),key,rest),
     state(S.concat(xs,[tag,LM.leading(x),LM.low(S.signed_shift(x,7n))]),key,rest),slow) ==
   state(S.concat(xs,tag <> Parts.unsigned(x)),key,rest) : S.Value}:
  +a = Parts.buffer(xs,[tag,LM.low(x)])
  +b = Parts.buffer(xs,[tag,LM.leading(x),LM.low(S.signed_shift(x,7n))])
  +c = Parts.buffer(xs,tag <> Parts.unsigned(x))
  %Equal.sym(S.Value,slow,written(c,key,rest),last) :
    {LM.select(x,written(a,key,rest),written(b,key,rest),_) == written(c,key,rest) : S.Value}
  Equal.trans(S.Value,LM.select(x,written(a,key,rest),written(b,key,rest),written(c,key,rest)),
    written(LM.select(x,a,b,c),key,rest),written(c,key,rest),
    carried(Nat.is_ge(x,128n),Z.high(14n,x),a,b,c,key,rest),
    %Equal.sym(S.Value,LM.select(x,a,b,c),c,IM.opcode(xs,tag,x,c,{==})) : {written(_,key,rest) == written(c,key,rest) : S.Value}
    {==})
