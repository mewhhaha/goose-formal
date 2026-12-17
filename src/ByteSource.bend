import Base
import ./ByteAgreement.bend as A
import ./ByteClass.bend as D
import ./BytePath.bend as P
import ./ByteTests.bend as T
import ./FieldMemo.bend as F
import ./Goose.bend as G
import ./Semantics.bend as S

def env(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, f: Bool, test: Bool, p: S.Policy) -> G.Env:
  G.Bind{12n,T.known(ys,i,test,p),P.args(A.input(xs,ys),S.word(i),S.bit(f))}

def eval(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, f: Bool, test: Bool, p: S.Policy) -> S.Value:
  G.eval(P.tree(test),P.args(A.input(xs,ys),S.word(i),S.bit(f)),p)

def arm(test: Bool, k: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, f: Bool,
        p: S.Policy) -> S.Value:
  P.set(test,k,A.input(xs,ys),S.word(i),S.bit(f),p)

def split(+test: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool) ->
  {eval(xs,ys,i,f,test,p) ==
    T.start(xs,ys,i,test,p,arm(test,4n,xs,ys,i,f,p),
      S.seq(A.begin(ys,i),G.execute(P.loop(test,1n+S.rows(xs)),
        G.Bind{28n,A.begin(ys,i),env(xs,ys,i,f,test,p)},p))) : S.Value}:
  match test p:
    case True{} S.Exact{}: {==}
    case False{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Modulo{m}: {==}

def match_start(+inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
                +i: Nat, +yes: S.Value, +no: S.Value) ->
  {S.seq(S.within(inside,S.word(i)),P.walk(1n+S.rows(xs),A.input(xs,ys),S.within(inside,S.word(i)),yes,no)) ==
   S.within(inside,D.scan(1n+S.rows(xs),xs,ys,i,yes,no)) : S.Value}:
  match inside:
    case True{}: P.agree(1n+S.rows(xs),xs,ys,i,yes,no)
    case False{}: {==}

def link(+test: Bool, +p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +i: Nat, +f: Bool) ->
  {S.seq(A.begin(ys,i),G.execute(P.loop(test,1n+S.rows(xs)),
      G.Bind{28n,A.begin(ys,i),env(xs,ys,i,f,test,p)},p)) ==
   T.rest(xs,ys,i,arm(test,2n,xs,ys,i,f,p),arm(test,4n,xs,ys,i,f,p)) : S.Value}:
  +yes = arm(test,2n,xs,ys,i,f,p)
  +no = arm(test,4n,xs,ys,i,f,p)
  +v = A.begin(ys,i)
  +k = S.rows(xs)
  +ctx = env(xs,ys,i,f,test,p)
  %Equal.sym(S.Value,G.execute(P.loop(test,1n+k),G.Bind{28n,v,ctx},p),
    P.walk(1n+k,A.input(xs,ys),v,yes,no),P.run(1n+k,test,ctx,v,p)) :
    {S.seq(v,_) == T.rest(xs,ys,i,yes,no) : S.Value}
  match_start(Nat.is_lt(i,S.rows(ys)),xs,ys,D.cell(ys,i,4n),yes,no)

def reduce(+test: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool) ->
  {eval(xs,ys,i,f,test,p) == T.source(xs,ys,i,f,test,p) : S.Value}:
  +value = eval(xs,ys,i,f,test,p)
  +yes = arm(test,2n,xs,ys,i,f,p)
  +no = arm(test,4n,xs,ys,i,f,p)
  %P.output(test,True{},xs,ys,i,f,p) :
    {value == T.expression(xs,ys,i,test,p,_,F.source(xs,ys,i,f,False{},test,p)) : S.Value}
  %P.output(test,False{},xs,ys,i,f,p) :
    {value == T.expression(xs,ys,i,test,p,yes,_) : S.Value}
  %link(test,p,xs,ys,i,f) :
    {value == T.start(xs,ys,i,test,p,no,_) : S.Value}
  split(test,p,xs,ys,i,f)
