import Base
import ./RowWalk.bend as Walk
import ./Semantics.bend as S
import ./Goose.bend as G
import ./LAWS.bend as L
import ./RowMatch.bend as F
import ./RowRange.bend as D
import ./RowProjection.bend as X
import ./RowRead.bend as Read

def step(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, +rest: S.Value) ->
  {X.body(L.owner(xs,limit),S.word(x),S.word(i),rest) ==
   D.enter(L.signed(),i,L.end(xs,limit),xs,L.find(x),rest) : S.Value}:
  +q = L.find(x)
  +end = L.end(xs,limit)
  +ok = Nat.is_lt(i,S.rows(xs))
  +row = S.row_at(xs,i)
  +test = S.bit(Cmp.is_lt(D.compare(L.signed(),i,end)))
  %Read.agree(L.direct(),q,ok,row,rest,Unit{}) :
    {X.body(L.owner(xs,limit),S.word(x),S.word(i),rest) ==
      S.choose(test,_,S.Good{F.fallback(q)}) : S.Value} {==}

def forward(+n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +limit: Nat,
            +x: Nat, +i: Nat, +e: G.Env, +owner: {G.lookup(e,0n) == L.owner(xs,limit) : S.Value},
            +key: {G.lookup(e,1n) == S.word(x) : S.Value}) ->
  {Walk.eval(n,e,S.word(i),p) == D.run(n,p,L.signed(),i,L.end(xs,limit),xs,L.find(x)) : S.Value}:
  X.forward(~step,n,p,xs,limit,x,i,e,owner,key)
