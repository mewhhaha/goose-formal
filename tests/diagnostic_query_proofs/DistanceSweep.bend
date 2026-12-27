import Base
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Residue.bend as R
import ./DistanceCells.bend as C
import ./DistanceIndex.bend as I
import ./DistanceRotate.bend as D
import ./DistanceSeed.bend as N

# A read from any column after overwriting an in-bounds column.
# The payload may depend on the written index. At a hit use the
# read index, which lets the rotation proof relate the two histories.
def readback(+xs:List<&2,List<&2,Nat>>,+i:Nat,+j:Nat,v:@+k:Nat -> Nat,
             fit:{Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {C.get(C.put(xs,i,v(i)),j) == Bool.pick(Nat,Nat.is_eq(i,j),v(j),C.get(xs,j)) : Nat}:
  match xs i j:
    case Nil{} 0n +j:
      C.fail({C.get(C.put(Nil{},0n,v(0n)),j) == Bool.pick(Nat,Nat.is_eq(0n,j),v(j),C.get(Nil{},j)) : Nat},fit)
    case Nil{} 1n++i +j:
      C.fail({C.get(C.put(Nil{},1n+i,v(1n+i)),j) == Bool.pick(Nat,Nat.is_eq(1n+i,j),v(j),C.get(Nil{},j)) : Nat},fit)
    case +h <> t 0n 0n: C.cell(h,v(0n))
    case h <> t 0n 1n+j: {==}
    case h <> t 1n+i 0n: {==}
    case h <> +t 1n++i 1n++j: readback(t,i,j,+k => v(1n+k),fit)

# Positions less than i have been updated, including position zero
# when the first iteration finishes. The other cells are unchanged.
def point(i:Nat,j:Nat,old:Nat,new:Nat) -> Nat:
  Bool.pick(Nat,Nat.is_lt(j,i),new,old)

def before(+j:Nat,+old:Nat,+new:Nat) -> {old == point(0n,j,old,new) : Nat}:
  match j:
    case 0n: {==}
    case 1n+k: {==}

def same(i:Nat,j:Nat,+x:Nat) ->
  {x == point(i,j,x,x) : Nat}:
  match i j:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+k 0n: {==}
    case 1n+n 1n+k: same(n,k,x)

def advance(i:Nat,j:Nat,+x:Nat,+y:Nat,+z:Nat) ->
  {Bool.pick(Nat,Nat.is_eq(i,j),point(i,j,y,z),point(i,j,x,y)) == point(1n+i,j,x,y) : Nat}:
  match i j:
    case 0n 0n: {==}
    case 0n 1n+k: before(k,x,y)
    case 1n+k 0n: {==}
    case 1n+n 1n+k: advance(n,k,x,y,z)

def join(+i:Nat,+j:Nat,+x:Nat,+y:Nat,+z:Nat,+updated:Nat,+old:Nat,+new:Nat,
         effect:{updated == Bool.pick(Nat,Nat.is_eq(i,j),new,old) : Nat},
         left:{old == point(i,j,x,y) : Nat},right:{new == point(i,j,y,z) : Nat}) ->
  {updated == point(1n+i,j,x,y) : Nat}:
  +end = point(1n+i,j,x,y)
  %Equal.sym(Nat,updated,Bool.pick(Nat,Nat.is_eq(i,j),new,old),effect) : {_ == end : Nat}
  %Equal.sym(Nat,new,point(i,j,y,z),right) : {Bool.pick(Nat,Nat.is_eq(i,j),_,old) == end : Nat}
  %Equal.sym(Nat,old,point(i,j,x,y),left) : {Bool.pick(Nat,Nat.is_eq(i,j),point(i,j,y,z),_) == end : Nat}
  advance(i,j,x,y,z)

def step(+xs:List<&2,List<&2,Nat>>,+i:Nat,+j:Nat,+x:Nat,+y:Nat,+z:Nat,
         +ys:List<&2,List<&2,Nat>>,width:{S.rows(xs) == 65n : Nat},fit:{Nat.is_lt(i,65n) == True{} : Bool},
         left:{C.get(xs,j) == point(i,j,x,y) : Nat},right:{C.get(ys,j) == point(i,j,y,z) : Nat}) ->
  {C.get(D.row(i,xs,ys),j) == point(1n+i,j,x,y) : Nat}:
  +valid : {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(xs),65n,width) : {Nat.is_lt(i,_) == True{} : Bool} fit
  join(i,j,x,y,z,C.get(D.row(i,xs,ys),j),C.get(xs,j),C.get(ys,j),readback(xs,i,j,+k => C.get(ys,k),valid),left,right)

def seeded(n:Nat,+i:Nat,xs:List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match n:
    case 0n: xs
    case 1n+k: seeded(k,1n+i,C.put(xs,i,i))

def first(n:Nat,+i:Nat,a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>) ->
  List<&2,List<&2,Nat>>:
  match n:
    case 0n: a
    case 1n+k: first(k,1n+i,D.row(i,a,b),D.row(i,b,c),c)

def second(n:Nat,+i:Nat,b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>) ->
  List<&2,List<&2,Nat>>:
  match n:
    case 0n: b
    case 1n+k: second(k,1n+i,D.row(i,b,c),c)

def bound(+i:Nat,+k:Nat,+end:Nat,
          ok:{Nat.is_lt(end,66n) == True{} : Bool},ends:{Nat.add(i,1n+k) == end : Nat}) ->
  {Nat.is_lt(i,65n) == True{} : Bool}:
  I.widen(i,end,65n,%ends : {Nat.is_lt(i,_) == True{} : Bool} R.more(i,k),ok)

def continues(+i:Nat,+k:Nat,+end:Nat,ends:{Nat.add(i,1n+k) == end : Nat}) ->
  {Nat.add(1n+i,k) == end : Nat}:
  Equal.trans(Nat,1n+Nat.add(i,k),Nat.add(i,1n+k),end,
    Equal.sym(Nat,Nat.add(i,1n+k),1n+Nat.add(i,k),A.right_succ(i,k)),ends)

def finish(+i:Nat,+end:Nat,ends:{Nat.add(i,0n) == end : Nat}) -> {i == end : Nat}:
  Equal.trans(Nat,i,Nat.add(i,0n),end,Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)),ends)

# Prove the two loop bodies return exactly these rows. The seed loop
# hands both copies to the real outer loop, so its continuation is
# kept in the statement, including any fault it might produce.
def seed(n:Nat,+extra:Nat,+env:List<&2,S.Value>,+xs:List<&2,List<&2,Nat>>,
         +i:Nat,+end:Nat,+ok:{Nat.is_lt(end,66n) == True{} : Bool},
         +ends:{Nat.add(i,n) == end : Nat},+width:{S.rows(xs) == 65n : Nat}) ->
  {N.run(1n+Nat.add(n,extra),env,xs,i,end) == N.outer(env,seeded(n,i,xs)) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(Nat,i,end,finish(i,end,ends)) : {N.run(1n+extra,env,xs,_,end) == N.outer(env,xs) : S.Value}
      N.stop(extra,env,xs,end,ok)
    case 1n++k:
      +more : {Nat.is_lt(i,end) == True{} : Bool} =
        %ends : {Nat.is_lt(i,_) == True{} : Bool} R.more(i,k)
      +fuel : Nat = 1n+Nat.add(k,extra)
      +next = C.put(xs,i,i)
      %Equal.sym(S.Value,N.run(1n+fuel,env,xs,i,end),N.run(fuel,env,next,1n+i,end),
        N.step(fuel,env,xs,i,end,ok,more,width)) : {_ == N.outer(env,seeded(k,1n+i,next)) : S.Value}
      seed(k,extra,env,next,1n+i,end,ok,continues(i,k,end,ends),D.retains(i,i,xs,width))

def rotate(n:Nat,+extra:Nat,+env:List<&2,S.Value>,+a:List<&2,List<&2,Nat>>,
           +b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,+i:Nat,+end:Nat,
           +ok:{Nat.is_lt(end,66n) == True{} : Bool},+ends:{Nat.add(i,n) == end : Nat},
           +wa:{S.rows(a) == 65n : Nat},+wb:{S.rows(b) == 65n : Nat},+wc:{S.rows(c) == 65n : Nat}) ->
  {D.run(1n+Nat.add(n,extra),env,a,b,c,i,end) == D.pair(first(n,i,a,b,c),second(n,i,b,c)) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(Nat,i,end,finish(i,end,ends)) : {D.run(1n+extra,env,a,b,c,_,end) == D.pair(a,b) : S.Value}
      D.stop(extra,env,a,b,c,end,ok)
    case 1n++k:
      +more : {Nat.is_lt(i,end) == True{} : Bool} =
        %ends : {Nat.is_lt(i,_) == True{} : Bool} R.more(i,k)
      +fuel : Nat = 1n+Nat.add(k,extra)
      +left = D.row(i,a,b)
      +right = D.row(i,b,c)
      %Equal.sym(S.Value,D.run(1n+fuel,env,a,b,c,i,end),D.run(fuel,env,left,right,c,1n+i,end),
        D.step(fuel,env,a,b,c,i,end,ok,more,wa,wb,wc)) :
        {_ == D.pair(first(k,1n+i,left,right,c),second(k,1n+i,right,c)) : S.Value}
      rotate(k,extra,env,left,right,c,1n+i,end,ok,continues(i,k,end,ends),
        D.retains(i,C.get(b,i),a,wa),D.retains(i,C.get(c,i),b,wb),wc)

def seed_result(+env:List<&2,S.Value>,+end:Nat,+ok:{Nat.is_lt(end,66n) == True{} : Bool}) ->
  {N.run(66n,env,C.zero(),0n,end) == N.outer(env,seeded(end,0n,C.zero())) : S.Value}:
  %I.room(end,65n,ok) : {N.run(1n+_,env,C.zero(),0n,end) == N.outer(env,seeded(end,0n,C.zero())) : S.Value}
  seed(end,Nat.sub(65n,end),env,C.zero(),0n,end,ok,{==},C.count())

def rotate_result(+env:List<&2,S.Value>,+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,
                  +c:List<&2,List<&2,Nat>>,+end:Nat,+ok:{Nat.is_lt(end,66n) == True{} : Bool},
                  wa:{S.rows(a) == 65n : Nat},wb:{S.rows(b) == 65n : Nat},wc:{S.rows(c) == 65n : Nat}) ->
  {D.run(66n,env,a,b,c,0n,end) == D.pair(first(end,0n,a,b,c),second(end,0n,b,c)) : S.Value}:
  %I.room(end,65n,ok) :
    {D.run(1n+_,env,a,b,c,0n,end) == D.pair(first(end,0n,a,b,c),second(end,0n,b,c)) : S.Value}
  rotate(end,Nat.sub(65n,end),env,a,b,c,0n,end,ok,{==},wa,wb,wc)

def zero(n:Nat,j:Nat) -> {C.get(S.repeated_rows(n,[0n]),j) == 0n : Nat}:
  match n j:
    case 0n _: {==}
    case 1n+k 0n: {==}
    case 1n+i 1n+k: zero(i,k)

def writes(n:Nat,+xs:List<&2,List<&2,Nat>>,+i:Nat,+j:Nat,+end:Nat,
           +ok:{Nat.is_lt(end,66n) == True{} : Bool},+ends:{Nat.add(i,n) == end : Nat},
           +width:{S.rows(xs) == 65n : Nat},prior:{C.get(xs,j) == point(i,j,0n,j) : Nat}) ->
  {C.get(seeded(n,i,xs),j) == point(end,j,0n,j) : Nat}:
  match n:
    case 0n:
      %finish(i,end,ends) : {C.get(xs,j) == point(_,j,0n,j) : Nat}
      prior
    case 1n++k:
      +fit = bound(i,k,end,ok,ends)
      valid : {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(xs),65n,width) : {Nat.is_lt(i,_) == True{} : Bool} fit
      +next = C.put(xs,i,i)
      changed = join(i,j,0n,j,j,C.get(next,j),C.get(xs,j),j,readback(xs,i,j,+k => k,valid),prior,same(i,j,j))
      writes(k,next,1n+i,j,end,ok,continues(i,k,end,ends),D.retains(i,i,xs,width),changed)

def moved(n:Nat,+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
          +i:Nat,+j:Nat,+end:Nat,+x:Nat,+y:Nat,
          +ok:{Nat.is_lt(end,66n) == True{} : Bool},+ends:{Nat.add(i,n) == end : Nat},
          +wa:{S.rows(a) == 65n : Nat},+wb:{S.rows(b) == 65n : Nat},
          left:{C.get(a,j) == point(i,j,x,y) : Nat},+right:{C.get(b,j) == point(i,j,y,C.get(c,j)) : Nat}) ->
  {C.get(first(n,i,a,b,c),j) == point(end,j,x,y) : Nat} &
  {C.get(second(n,i,b,c),j) == point(end,j,y,C.get(c,j)) : Nat}:
  match n:
    case 0n:
      %finish(i,end,ends) : {C.get(a,j) == point(_,j,x,y) : Nat} &
        {C.get(b,j) == point(_,j,y,C.get(c,j)) : Nat}
      (left,right)
    case 1n++k:
      +fit = bound(i,k,end,ok,ends)
      +z = C.get(c,j)
      prior = step(a,i,j,x,y,z,b,wa,fit,left,right)
      current = step(b,i,j,y,z,z,c,wb,fit,right,same(i,j,z))
      moved(k,D.row(i,a,b),D.row(i,b,c),c,1n+i,j,end,x,y,ok,continues(i,k,end,ends),
        D.retains(i,C.get(b,i),a,wa),D.retains(i,C.get(c,i),b,wb),prior,current)

# These specify every observed column, including zero and 64 at length
# 65, as well as the untouched suffix at all shorter lengths.
def seed_at(+j:Nat,+end:Nat,ok:{Nat.is_lt(end,66n) == True{} : Bool}) ->
  {C.get(seeded(end,0n,C.zero()),j) == point(end,j,0n,j) : Nat}:
  writes(end,C.zero(),0n,j,end,ok,{==},C.count(),
    Equal.trans(Nat,C.get(C.zero(),j),0n,point(0n,j,0n,j),zero(65n,j),before(j,0n,j)))

def rotate_at(+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
              +j:Nat,+end:Nat,ok:{Nat.is_lt(end,66n) == True{} : Bool},
              wa:{S.rows(a) == 65n : Nat},wb:{S.rows(b) == 65n : Nat}) ->
  {C.get(first(end,0n,a,b,c),j) == point(end,j,C.get(a,j),C.get(b,j)) : Nat} &
  {C.get(second(end,0n,b,c),j) == point(end,j,C.get(b,j),C.get(c,j)) : Nat}:
  moved(end,a,b,c,0n,j,end,C.get(a,j),C.get(b,j),ok,{==},wa,wb,
    before(j,C.get(a,j),C.get(b,j)),before(j,C.get(b,j),C.get(c,j)))
