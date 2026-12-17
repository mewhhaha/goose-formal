import Base
import ./Semantics.bend as S
import ./TypeRow.bend as R
import ./TypeSize.bend as Y
import ./UnsignedQuery.bend as U
import ./ArrayRange.bend as G
import ./ArrayChoice.bend as C
import ./ArrayDecision.bend as D

def read(x: S.Value, y: S.Value, body: @+a:S.Value -> @+b:S.Value -> S.Value) -> S.Value:
  S.bind(x,+a => S.bind(y,+b => body(a,b)))

def eq(a: S.Value, b: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},a,S.word(b))

def ne(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},a,b)

def decide(+a: S.Value, b: S.Value, sizes: S.Value, ids: S.Value, counts: S.Value, signs: S.Value) -> S.Value:
  S.choose(ne(a,b),S.bit(True{}),
    S.choose(sizes,S.bit(True{}),
      S.choose(G.either(eq(a,8n),eq(a,9n)),ids,
        S.choose(eq(a,3n),G.either(counts,signs),S.bit(False{})))))

def rule(+a: Nat, +b: Nat, +p: S.Value, +q: S.Value, +u: S.Value, +v: S.Value,
         +s: Nat, +t: Nat, +x: Bool, +y: Bool, +ids: Bool, +counts: Bool,
         first: {p == S.word(s) : S.Value}, second: {q == S.word(t) : S.Value},
         left: {u == S.bit(x) : S.Value}, right: {v == S.bit(y) : S.Value}) ->
  {decide(S.word(a),S.word(b),ne(p,q),S.bit(ids),S.bit(counts),ne(u,v)) ==
   S.bit(D.compare(a,b,Nat.is_ne(s,t),ids,counts,D.different(x,y))) : S.Value}:
  +out = S.bit(D.compare(a,b,Nat.is_ne(s,t),ids,counts,D.different(x,y)))
  %Equal.sym(S.Value,p,S.word(s),first) :
    {decide(S.word(a),S.word(b),ne(_,q),S.bit(ids),S.bit(counts),ne(u,v)) == out : S.Value}
  %Equal.sym(S.Value,q,S.word(t),second) :
    {decide(S.word(a),S.word(b),ne(S.word(s),_),S.bit(ids),S.bit(counts),ne(u,v)) == out : S.Value}
  %Equal.sym(S.Value,u,S.bit(x),left) :
    {decide(S.word(a),S.word(b),S.bit(Nat.is_ne(s,t)),S.bit(ids),S.bit(counts),ne(_,v)) == out : S.Value}
  %Equal.sym(S.Value,v,S.bit(y),right) :
    {decide(S.word(a),S.word(b),S.bit(Nat.is_ne(s,t)),S.bit(ids),S.bit(counts),ne(S.bit(x),_)) == out : S.Value}
  C.finish(Nat.is_ne(a,b),Nat.is_ne(s,t),Nat.is_eq(a,8n),Nat.is_eq(a,9n),ids,Nat.is_eq(a,3n),counts,D.different(x,y))

def get(r: List<&2,Nat>, k: Nat, ok: Bool) -> S.Value:
  S.within(ok,S.word(S.cell(r,k)))

def inspect(+x: List<&2,Nat>, +y: List<&2,Nat>, +u: Bool, +v: Bool, ids: Bool,
            sizes: S.Value, signs: S.Value) -> S.Value:
  read(get(x,0n,u),get(y,0n,v),+a => +b =>
    decide(a,b,sizes,S.bit(ids),ne(get(x,2n,u),get(y,2n,v)),signs))

def test(+n: Nat, +i: Nat, +j: Nat, flag: Bool) -> S.Value:
  G.extra(flag,Nat.is_eq(i,j),G.checks(R.negative(i),R.negative(j),R.past(i,n),R.past(j,n)))

def elements(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool,
             +p: S.Value, +q: S.Value, +u: S.Value, +v: S.Value,
             first: {p == S.word(Y.answer(xs,i,w)) : S.Value},
             second: {q == S.word(Y.answer(xs,j,w)) : S.Value},
             left: {u == S.bit(U.answer(xs,i)) : S.Value},
             right: {v == S.bit(U.answer(xs,j)) : S.Value}) ->
  {S.choose(test(S.rows(xs),i,j,True{}),S.bit(False{}),
    inspect(S.row_at(xs,i),S.row_at(xs,j),Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(xs)),Nat.is_ne(i,j),ne(p,q),ne(u,v))) ==
   S.bit(D.elements(xs,i,j,w)) : S.Value}:
  +x = S.row_at(xs,i)
  +y = S.row_at(xs,j)
  +a = S.cell(x,0n)
  +b = S.cell(y,0n)
  +s = Y.answer(xs,i,w)
  +t = Y.answer(xs,j,w)
  +l = U.answer(xs,i)
  +r = U.answer(xs,j)
  +ids = Nat.is_ne(i,j)
  +counts = Nat.is_ne(S.cell(x,2n),S.cell(y,2n))
  G.guard(S.rows(xs),i,j,True{},D.compare(a,b,Nat.is_ne(s,t),ids,counts,D.different(l,r)),
    +h => +k => inspect(x,y,h,k,ids,ne(p,q),ne(u,v)),
    rule(a,b,p,q,u,v,s,t,l,r,ids,counts,first,second,left,right))

def unpack(+x: List<&2,Nat>, +y: List<&2,Nat>, +u: Bool, +v: Bool,
           body: @+i:S.Value -> @+j:S.Value -> S.Value) -> S.Value:
  read(get(x,0n,u),get(y,0n,v),+a => +b =>
    S.choose(G.either(C.both(eq(a,6n),eq(b,5n)),C.both(eq(a,5n),eq(b,6n))),S.bit(True{}),
      S.choose(G.either(ne(a,S.word(5n)),ne(b,S.word(5n))),S.bit(False{}),
        read(get(x,1n,u),get(y,1n,v),body))))

def arrays(~f: @+table:List<&2,List<&2,Nat>> -> @+wide:Bool -> @+a:S.Value -> @+b:S.Value -> S.Value,
           +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool,
           ok: {f(xs,w,S.word(S.cell(S.row_at(xs,i),1n)),S.word(S.cell(S.row_at(xs,j),1n))) ==
                S.bit(D.elements(xs,S.cell(S.row_at(xs,i),1n),S.cell(S.row_at(xs,j),1n),w)) : S.Value}) ->
  {S.choose(test(S.rows(xs),i,j,False{}),S.bit(False{}),
    unpack(S.row_at(xs,i),S.row_at(xs,j),Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(xs)),+m => +n => f(xs,w,m,n))) ==
   S.bit(D.answer(xs,i,j,w)) : S.Value}:
  +x = S.row_at(xs,i)
  +y = S.row_at(xs,j)
  +a = S.cell(x,0n)
  +b = S.cell(y,0n)
  +p = S.cell(x,1n)
  +q = S.cell(y,1n)
  +body = D.elements(xs,p,q,w)
  G.guard(S.rows(xs),i,j,False{},D.forms(a,b,body),+h => +k => unpack(x,y,h,k,+m => +n => f(xs,w,m,n)),
    C.forms(a,b,f(xs,w,S.word(p),S.word(q)),body,ok))
