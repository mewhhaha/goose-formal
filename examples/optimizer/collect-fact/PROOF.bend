import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./RowSlot.bend as R
import ./FactRow.bend as Q
import ./FactRowTree.bend as X
import ./FactRowLaws.bend as P
import ./FactRowSafety.bend as F

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat) ->
  {M.run(xs,ys,zs,n,o,a,f,d) == G.eval(C.tree(),C.inputs(xs,ys,zs,n,o,a,f,d),S.Exact{}) : S.Value}:
  X.translation(xs,ys,zs,n,o,a,f,d)

def L.effect(xs,ys,zs,n,o,a,f,d):
  X.model(xs,ys,zs,n,o,a,f,d)

def L.direct(xs,ys,n,o,a,f,d):
  X.model(xs,ys,Nil{},n,o,a,f,d)

def L.inserted(xs,ys,zs,n,o,a,f,d,j,ok,clear):
  +xs = xs
  +ys = ys
  +zs = zs
  +n = n
  +o = o
  +a = a
  +f = f
  +d = d
  +j = j
  +t : Q.Facts = Q.Facts{xs,ys,zs,n,o}
  +k = X.words(a,f,d)
  Equal.trans(S.Value,M.run(xs,ys,zs,n,o,a,f,d),Q.result(t,k,S.Exact{}),Q.insert(t,k,P.slot(t,k,j),S.Exact{}),X.model(xs,ys,zs,n,o,a,f,d),P.inserted(t,k,j,ok,clear))

def L.joined(xs,ys,zs,n,o,a,f,d,j,ok,own):
  +xs = xs
  +ys = ys
  +zs = zs
  +n = n
  +o = o
  +a = a
  +f = f
  +d = d
  +j = j
  +t : Q.Facts = Q.Facts{xs,ys,zs,n,o}
  +k = X.words(a,f,d)
  Equal.trans(S.Value,M.run(xs,ys,zs,n,o,a,f,d),Q.result(t,k,S.Exact{}),Q.hit(t,k,P.slot(t,k,j),S.Exact{}),X.model(xs,ys,zs,n,o,a,f,d),P.joined(t,k,j,ok,own))

def L.started(xs,y,ys,zs,o,a,f,d,ok,clear):
  +xs = xs
  +y = y
  +ys = ys
  +zs = zs
  +o = o
  +a = a
  +f = f
  +d = d
  +t : Q.Facts = Q.Facts{xs,y <> ys,zs,0n,o}
  +k = X.words(a,f,d)
  +ok = ok
  +i = P.slot(t,k,0n)
  +out = Q.record(Q.Facts{xs,R.filled([S.bits64(a),S.bits32(f),S.bits32(d)],y,0n) <> ys,S.replaced(zs,i,0n,0n),1n,o})
  Equal.trans(S.Value,M.run(xs,y <> ys,zs,0n,o,a,f,d),Q.result(t,k,S.Exact{}),out,X.model(xs,y <> ys,zs,0n,o,a,f,d),
    Equal.trans(S.Value,Q.result(t,k,S.Exact{}),Q.insert(t,k,i,S.Exact{}),out,P.inserted(t,k,0n,ok,clear),
      P.started(Nat.is_lt(i,S.rows(zs)),xs,y,ys,zs,o,S.bits64(a),S.bits32(f),S.bits32(d),i,P.within(t,k,0n,ok))))

def Safety.total(xs,ys,zs,n,o,a,f,d,ok):
  +xs = xs
  +ys = ys
  +zs = zs
  +n = n
  +o = o
  +a = a
  +f = f
  +d = d
  %Equal.sym(S.Value,M.run(xs,ys,zs,n,o,a,f,d),Q.result(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),S.Exact{}),X.model(xs,ys,zs,n,o,a,f,d)) : F.Total(_)
  F.total(xs,ys,zs,n,o,a,f,d,ok)

# One slot that names the entry of symbol 1.
def Safety.satisfiable():
  (Nil{},[[1n,0n,0n]],[[0n]],1n,False{},1n,2n,1n,{==})
