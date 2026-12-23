import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./LAWS.bend as L
import ./Safety.bend as Safety

def written(+out: List<&2,Nat>, +ys: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{out,ys}}

def chosen(+out: List<&2,Nat>, answer: Bool) ->
  {S.choose(S.bit(answer),written(out,[123n,125n]),written(out,[123n,48n,125n])) ==
   written(out,Bool.pick(List<&2,Nat>,answer,[123n,125n],[123n,48n,125n])) : S.Value}:
  match answer:
    case True{}: {==}
    case False{}: {==}

def L.emit(types,out,id):
  +types = types
  +out = out
  +id = id
  +n = S.rows(types)
  +kind = S.cell(S.row_at(types,id),0n)
  +inside = Nat.is_lt(id,n)
  +neg = Z.high(63n,id)
  +huge = Z.high(63n,n)
  +value = K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),inside,kind)
  +answer = K.eval(L.rule(),value,inside,S.Exact{})
  %Equal.sym(S.Value,answer,S.bit(K.decision(neg,huge,inside,L.rule(),kind)),
      K.classify(neg,huge,id,n,kind,L.rule(),{==})) :
    {S.choose(_,written(out,[123n,125n]),written(out,[123n,48n,125n])) ==
     written(out,L.initializer(types,id)) : S.Value}
  chosen(out,K.decision(neg,huge,inside,L.rule(),kind))

def Safety.total(types,out,id):
  +types = types
  +out = out
  +id = id
  (S.Buffer{out,L.initializer(types,id)},L.emit(types,out,id))
