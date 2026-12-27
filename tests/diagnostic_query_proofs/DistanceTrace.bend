import Base
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Residue.bend as R
import ./DistanceCells.bend as C
import ./DistanceIndex.bend as I
import ./DistanceRotate.bend as D
import ./DistanceCandidate.bend as P
import ./DistanceCell.bend as E
import ./DistanceInner.bend as J

# Fold the row from its first character to its last. The result is a
# pair of ordinary data, with no machine state or interpreter policy.
type MeasuredRow is Data:
  Measured{cells:List<&2,List<&2,Nat>>,minimum:Nat}

def Row() -> Data:
  MeasuredRow

def values(v:Row()) -> List<&2,List<&2,Nat>>:
  match v:
    case Measured{cells,x}: cells

def best(v:Row()) -> Nat:
  match v:
    case Measured{cells,x}: x

def fold(left:Nat,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
         +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,+j:Nat,minimum:Nat) -> Row():
  match left:
    case 0n: Measured{c,minimum}
    case 1n+k:
      +x = E.value(a,b,c,ys,i,j,ca,prior)
      fold(k,ys,i,ca,prior,a,b,C.put(c,1n+j,x),1n+j,P.min(minimum,x))

def measured(+ys:List<&2,Nat>,+i:Nat,ca:Nat,prior:Nat,
             a:List<&2,List<&2,Nat>>,b:List<&2,List<&2,Nat>>,c:List<&2,List<&2,Nat>>) -> Row():
  fold(S.count(ys),ys,i,ca,prior,a,b,c,0n,1n+i)

def Exact(+n:Nat,+v:S.Value,+m:Row()) -> Type:
  {v == J.result(values(m),best(m)) : S.Value} & {S.rows(values(m)) == 65n : Nat} &
  {C.valid(1n+n,values(m)) == True{} : Bool} & {Nat.is_lt(best(m),65n) == True{} : Bool}

def transfer(+n:Nat,+current:S.Value,+next:S.Value,+m:Row(),
             eq:{current == next : S.Value},step:Exact(n,next,m)) ->
  Exact(n,current,m):
  %Equal.sym(S.Value,current,next,eq) : Exact(n,_,m)
  step

def pack(+n:Nat,+c:List<&2,List<&2,Nat>>,+minimum:Nat,+v:S.Value,
         ok:{v == J.result(c,minimum) : S.Value},
         width:{S.rows(c) == 65n : Nat},safe:{C.valid(1n+n,c) == True{} : Bool},
         low:{Nat.is_lt(minimum,65n) == True{} : Bool}) ->
  Exact(n,v,Measured{c,minimum}):
  (ok,(width,(safe,low)))

def finish(+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
           +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+minimum: Nat,
           same:{j == S.count(ys) : Nat},cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool}) ->
  {J.run(1n,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum) == J.result(c,minimum) : S.Value}:
  %Equal.sym(Nat,j,S.count(ys),same) :
    {J.run(1n,env,ys,i,ca,prior,a,b,c,S.word(1n+_),minimum) == J.result(c,minimum) : S.Value}
  J.stop(env,ys,i,ca,prior,a,b,c,minimum,cols)

def replace(+n:Nat,+v:S.Value,+m:Row(),+out:Row(),same:{m == out : Row()},ok:Exact(n,v,out)) ->
  Exact(n,v,m):
  %Equal.sym(Row(),m,out,same) : Exact(n,v,_)
  ok

def final(+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
           +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+minimum: Nat,+n: Nat,
           +ends: {Nat.add(j,0n) == S.count(ys) : Nat},+rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},
           +cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
           +wa: {S.rows(a) == 65n : Nat},+wb: {S.rows(b) == 65n : Nat},+wc: {S.rows(c) == 65n : Nat},
           +va: {C.valid(n,a) == True{} : Bool},+vb: {C.valid(n,b) == True{} : Bool},
           +vc: {C.valid(1n+n,c) == True{} : Bool},+low: {Nat.is_lt(minimum,65n) == True{} : Bool}) ->
  Exact(n,J.run(1n,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum),fold(0n,ys,i,ca,prior,a,b,c,j,minimum)):
  +same = Equal.trans(Nat,j,Nat.add(j,0n),S.count(ys),Equal.sym(Nat,Nat.add(j,0n),j,A.right_zero(j)),ends)
  +v = J.run(1n,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum)
  replace(n,v,fold(0n,ys,i,ca,prior,a,b,c,j,minimum),Measured{c,minimum},{==},
    pack(n,c,minimum,v,finish(env,ys,i,ca,prior,a,b,c,j,minimum,same,cols),wc,vc,low))

def Continue(+k:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
             +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+j:Nat,+n:Nat) -> Type:
  @+c:List<&2,List<&2,Nat>> -> @+minimum:Nat ->
  @+width:{S.rows(c) == 65n : Nat} -> @+safe:{C.valid(1n+n,c) == True{} : Bool} ->
  @+low:{Nat.is_lt(minimum,65n) == True{} : Bool} ->
  Exact(n,J.run(1n+k,env,ys,i,ca,prior,a,b,c,S.word(2n+j),minimum),fold(k,ys,i,ca,prior,a,b,c,1n+j,minimum))

def next(+k:Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
           +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+minimum: Nat,+n: Nat,
           +ends: {Nat.add(j,1n+k) == S.count(ys) : Nat},+rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},
           +cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
           +wa: {S.rows(a) == 65n : Nat},+wb: {S.rows(b) == 65n : Nat},+wc: {S.rows(c) == 65n : Nat},
           +va: {C.valid(n,a) == True{} : Bool},+vb: {C.valid(n,b) == True{} : Bool},
           +vc: {C.valid(1n+n,c) == True{} : Bool},+low: {Nat.is_lt(minimum,65n) == True{} : Bool},
         go:Continue(k,env,ys,i,ca,prior,a,b,j,n)) ->
  Exact(n,J.run(2n+k,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum),fold(1n+k,ys,i,ca,prior,a,b,c,j,minimum)):
  +more : {Nat.is_lt(j,S.count(ys)) == True{} : Bool} =
    %ends : {Nat.is_lt(j,_) == True{} : Bool} R.more(j,k)
  +inside = I.widen(j,S.count(ys),64n,more,cols)
  +x = E.value(a,b,c,ys,i,j,ca,prior)
  +next = C.put(c,1n+j,x)
  +best = P.min(minimum,x)
  +v = J.run(2n+k,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum)
  +out = fold(k,ys,i,ca,prior,a,b,next,1n+j,best)
  replace(n,v,fold(1n+k,ys,i,ca,prior,a,b,c,j,minimum),out,{==},
    transfer(n,v,J.run(1n+k,env,ys,i,ca,prior,a,b,next,S.word(2n+j),best),out,
    J.step(1n+k,env,ys,i,ca,prior,a,b,c,j,minimum,n,more,rows,cols,small,wa,wb,wc,va,vb,vc,low),
    go(next,best,D.retains(1n+j,x,c,wc),
       C.changed(1n+n,c,1n+j,x,vc,E.bounded(n,a,b,c,ys,i,j,ca,prior,inside,wb,vb)),
       P.smaller(minimum,x,65n,low))))

def repeat(left: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
           +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+minimum: Nat,+n: Nat,
           +ends: {Nat.add(j,left) == S.count(ys) : Nat},+rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},
           +cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
           +wa: {S.rows(a) == 65n : Nat},+wb: {S.rows(b) == 65n : Nat},+wc: {S.rows(c) == 65n : Nat},
           +va: {C.valid(n,a) == True{} : Bool},+vb: {C.valid(n,b) == True{} : Bool},
           +vc: {C.valid(1n+n,c) == True{} : Bool},+low: {Nat.is_lt(minimum,65n) == True{} : Bool}) ->
  Exact(n,J.run(1n+left,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum),fold(left,ys,i,ca,prior,a,b,c,j,minimum)):
  match left:
    case 0n:
      final(env,ys,i,ca,prior,a,b,c,j,minimum,n,ends,rows,cols,small,wa,wb,wc,va,vb,vc,low)
    case 1n++k:
      next(k,env,ys,i,ca,prior,a,b,c,j,minimum,n,ends,rows,cols,small,wa,wb,wc,va,vb,vc,low,
        (+row => +best => +width => +safe => +bound =>
          repeat(k,env,ys,i,ca,prior,a,b,row,1n+j,best,n,
            Equal.trans(Nat,1n+Nat.add(j,k),Nat.add(j,1n+k),S.count(ys),
              Equal.sym(Nat,Nat.add(j,1n+k),1n+Nat.add(j,k),A.right_succ(j,k)),ends),
            rows,cols,small,wa,wb,width,va,vb,safe,bound)))

def complete(+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
             +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+n: Nat,
             +rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},
             small: {Nat.is_lt(n,129n) == True{} : Bool},wa: {S.rows(a) == 65n : Nat},
             wb: {S.rows(b) == 65n : Nat},wc: {S.rows(c) == 65n : Nat},
             va: {C.valid(n,a) == True{} : Bool},vb: {C.valid(n,b) == True{} : Bool},
             vc: {C.valid(1n+n,c) == True{} : Bool}) ->
  Exact(n,J.run(S.visits(S.view(ys)),env,ys,i,ca,prior,a,b,c,S.word(1n),1n+i),measured(ys,i,ca,prior,a,b,c)):
  %Equal.sym(Nat,S.visits(S.view(ys)),1n+S.count(ys),{==}) :
    Exact(n,J.run(_,env,ys,i,ca,prior,a,b,c,S.word(1n),1n+i),measured(ys,i,ca,prior,a,b,c))
  replace(n,J.run(1n+S.count(ys),env,ys,i,ca,prior,a,b,c,S.word(1n),1n+i),
    measured(ys,i,ca,prior,a,b,c),fold(S.count(ys),ys,i,ca,prior,a,b,c,0n,1n+i),{==},
    repeat(S.count(ys),env,ys,i,ca,prior,a,b,c,0n,1n+i,n,{==},rows,cols,small,wa,wb,wc,va,vb,vc,rows))
