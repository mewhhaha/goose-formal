import Base
import ./Signed.bend as Z
import ./ConstantWrap.bend as W
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def program(+id: Nat, +x: Nat) -> S.Value:
  W.path(x,Model.callee0(S.word(id)),Model.callee1(S.word(id)),S.Exact{})

def normalized(+id: Nat, +x: Nat) ->
  {Model.fn71804(S.word(x),S.word(id)) == program(id,x) : S.Value}:
  {==}

def inst(+id: Nat, +x: Nat, +n: Nat, +k: Nat, +more: Nat, +u: Bool,
         choose: {Model.callee0(S.word(id)) == S.word(n) : S.Value},
         flag: {Model.callee1(S.word(id)) == S.bit(u) : S.Value},
         spec: {W.result(x,id) == W.signed(n,k,more,x,u) : Nat},
         step: {n == 1n+k : Nat}, width: {64n == Nat.add(n,more) : Nat},
         ok: {Nat.is_lt(n,63n) == True{} : Bool}, go: {Cmp.is_ge(Z.compare(n,64n)) == False{} : Bool}) ->
  {W.path(x,Model.callee0(S.word(id)),Model.callee1(S.word(id)),S.Exact{}) == S.word(W.result(x,id)) : S.Value}:
  +goal = S.word(W.result(x,id))
  %Equal.sym(S.Value,Model.callee0(S.word(id)),S.word(n),choose) :
    {W.path(x,_,Model.callee1(S.word(id)),S.Exact{}) == goal : S.Value}
  %Equal.sym(S.Value,Model.callee1(S.word(id)),S.bit(u),flag) :
    {W.path(x,S.word(n),_,S.Exact{}) == goal : S.Value}
  %Equal.sym(Nat,W.result(x,id),W.signed(n,k,more,x,u),spec) :
    {W.path(x,S.word(n),S.bit(u),S.Exact{}) == S.word(_) : S.Value}
  W.narrow(n,k,more,x,u,step,width,ok,go)

def checked(+id: Nat, +x: Nat) ->
  {W.path(x,Model.callee0(S.word(id)),Model.callee1(S.word(id)),S.Exact{}) == S.word(W.result(x,id)) : S.Value}:
  match id:
    case 0n: {==}
    case 1n: {==}
    case 2n: inst(2n,x,8n,7n,56n,False{},{==},{==},{==},{==},{==},{==},{==})
    case 3n: inst(3n,x,16n,15n,48n,False{},{==},{==},{==},{==},{==},{==},{==})
    case 4n: inst(4n,x,32n,31n,32n,False{},{==},{==},{==},{==},{==},{==},{==})
    case 5n: {==}
    case 6n: inst(6n,x,8n,7n,56n,True{},{==},{==},{==},{==},{==},{==},{==})
    case 7n: inst(7n,x,16n,15n,48n,True{},{==},{==},{==},{==},{==},{==},{==})
    case 8n: inst(8n,x,32n,31n,32n,True{},{==},{==},{==},{==},{==},{==},{==})
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n+rest: {==}

def L.wrap(value,id):
  +x = S.bits64(value)
  +t = S.bits64(id)
  %Equal.sym(S.Value,Model.fn71804(S.word(x),S.word(t)),program(t,x),normalized(t,x)) :
    {_ == S.word(W.result(x,t)) : S.Value}
  checked(t,x)

def Safety.total(value,id):
  +value = value
  +id = id
  (S.Word{W.result(S.bits64(value),S.bits64(id))},L.wrap(value,id))
