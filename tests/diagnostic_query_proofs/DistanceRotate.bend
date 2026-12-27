import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./Bounds.bend as A
import ./Residue.bend as R
import ./DistanceCells.bend as C
import ./DistanceIndex.bend as I

# The extractor threads the unchanged locals through the rotation. Keep
# them arbitrary, including the pair returned by the completed cell loop.
def at(i: Nat, env: List<&2,S.Value>) -> S.Value:
  match i env:
    case _ Nil{}: S.Fault{}
    case 0n x <> t: x
    case 1n+n x <> t: at(n,t)

def apply(fuel: Nat,+env: List<&2,S.Value>,a: S.Value,b: S.Value,c: S.Value,i: S.Value,end: Nat) -> S.Value:
  M.loop0_2(fuel,at(0n,env),at(1n,env),at(2n,env),at(3n,env),at(4n,env),at(5n,env),a,b,c,
            at(6n,env),at(7n,env),at(8n,env),at(9n,env),at(10n,env),at(11n,env),i,S.word(end))

def run(fuel: Nat,env: List<&2,S.Value>,a: List<&2,List<&2,Nat>>,b: List<&2,List<&2,Nat>>,
        c: List<&2,List<&2,Nat>>,i: Nat,end: Nat) -> S.Value:
  apply(fuel,env,S.table(a),S.table(b),S.table(c),S.word(i),end)

def row(+i: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  C.put(xs,i,C.get(ys,i))

def write(i: Nat,xs: List<&2,List<&2,Nat>>,v: S.Value) -> S.Value:
  S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),v)))

def move(+i: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  write(i,xs,S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.word(i),S.word(0n))))

def update(+i: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           first: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},second: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {move(i,xs,ys) == S.table(row(i,xs,ys)) : S.Value}:
  +old = S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.word(i),S.word(0n)))
  %Equal.sym(S.Value,old,S.word(C.get(ys,i)),C.read(ys,i,second)) :
    {write(i,xs,_) == S.table(row(i,xs,ys)) : S.Value}
  C.replace(xs,i,C.get(ys,i),first)

def turn(+fuel: Nat,+env: List<&2,S.Value>,+c: List<&2,List<&2,Nat>>,+end: Nat,
         +a: S.Value,+b: S.Value,+i: S.Value) -> S.Value:
  S.bind(a,+x => S.bind(b,+y => apply(fuel,env,x,y,S.table(c),i,end)))

def pair(a: List<&2,List<&2,Nat>>,b: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Pair{S.Table{a},S.Table{b}}}

def stop(+fuel: Nat,+env: List<&2,S.Value>,+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,
         +c: List<&2,List<&2,Nat>>,+end: Nat,ok: {Nat.is_lt(end,66n) == True{} : Bool}) ->
  {run(1n+fuel,env,a,b,c,end,end) == pair(a,b) : S.Value}:
  +test = S.binary(S.SignedLt{},S.Exact{},S.word(end),S.word(end))
  +inc = S.calculate(S.Plus{},False{},S.Exact{},S.word(end),S.word(1n))
  +next = turn(fuel,env,c,end,move(end,a,b),move(end,b,c),inc)
  %Equal.sym(S.Value,test,S.bit(False{}),I.exits(end,I.widen(end,66n,131n,ok,{==}))) :
    {S.choose(_,next,pair(a,b)) == pair(a,b) : S.Value}
  {==}

def step(+fuel: Nat,+env: List<&2,S.Value>,+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,
         +c: List<&2,List<&2,Nat>>,+i: Nat,+end: Nat,+ok: {Nat.is_lt(end,66n) == True{} : Bool},
         +more: {Nat.is_lt(i,end) == True{} : Bool},wa: {S.rows(a) == 65n : Nat},
         +wb: {S.rows(b) == 65n : Nat},wc: {S.rows(c) == 65n : Nat}) ->
  {run(1n+fuel,env,a,b,c,i,end) == run(fuel,env,row(i,a,b),row(i,b,c),c,1n+i,end) : S.Value}:
  +next = run(fuel,env,row(i,a,b),row(i,b,c),c,1n+i,end)
  +fit = I.widen(i,end,65n,more,ok)
  +ia : {Nat.is_lt(i,S.rows(a)) == True{} : Bool} = %Equal.sym(Nat,S.rows(a),65n,wa) : {Nat.is_lt(i,_) == True{} : Bool} fit
  +ib : {Nat.is_lt(i,S.rows(b)) == True{} : Bool} = %Equal.sym(Nat,S.rows(b),65n,wb) : {Nat.is_lt(i,_) == True{} : Bool} fit
  +ic : {Nat.is_lt(i,S.rows(c)) == True{} : Bool} = %Equal.sym(Nat,S.rows(c),65n,wc) : {Nat.is_lt(i,_) == True{} : Bool} fit
  +test = S.binary(S.SignedLt{},S.Exact{},S.word(i),S.word(end))
  +inc = S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(1n))
  +x = move(i,a,b)
  +y = move(i,b,c)
  %Equal.sym(S.Value,test,S.bit(True{}),I.continues(i,end,more,I.widen(end,66n,131n,ok,{==}))) :
    {S.choose(_,turn(fuel,env,c,end,x,y,inc),pair(a,b)) == next : S.Value}
  %Equal.sym(S.Value,x,S.table(row(i,a,b)),update(i,a,b,ia,ib)) :
    {turn(fuel,env,c,end,_,y,inc) == next : S.Value}
  %Equal.sym(S.Value,y,S.table(row(i,b,c)),update(i,b,c,ib,ic)) :
    {turn(fuel,env,c,end,S.table(row(i,a,b)),_,inc) == next : S.Value}
  %Equal.sym(S.Value,inc,S.word(1n+i),I.first(i,fit)) :
    {turn(fuel,env,c,end,S.table(row(i,a,b)),S.table(row(i,b,c)),_) == next : S.Value}
  {==}

def Ready(+limit: Nat,+v: S.Value) -> Type:
  (&a:List<&2,List<&2,Nat>> -> (&b:List<&2,List<&2,Nat>> ->
    {v == pair(a,b) : S.Value} & {S.rows(a) == 65n : Nat} & {S.rows(b) == 65n : Nat} &
    {C.valid(limit,a) == True{} : Bool} & {C.valid(limit,b) == True{} : Bool}))

def retains(+i: Nat,+x: Nat,+xs: List<&2,List<&2,Nat>>,size: {S.rows(xs) == 65n : Nat}) ->
  {S.rows(C.put(xs,i,x)) == 65n : Nat}:
  Equal.trans(Nat,S.rows(C.put(xs,i,x)),S.rows(xs),65n,C.width(xs,i,x),size)

def moved(+i: Nat,+limit: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          ok: {Nat.is_lt(i,65n) == True{} : Bool},size: {S.rows(ys) == 65n : Nat},
          a: {C.valid(limit,xs) == True{} : Bool},b: {C.valid(limit,ys) == True{} : Bool}) ->
  {C.valid(limit,row(i,xs,ys)) == True{} : Bool}:
  C.changed(limit,xs,i,C.get(ys,i),a,
    C.weight(limit,ys,i,b,%Equal.sym(Nat,S.rows(ys),65n,size) : {Nat.is_lt(i,_) == True{} : Bool} ok))

def rotate(n: Nat,+extra: Nat,+env: List<&2,S.Value>,+limit: Nat,
           +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,
           +i: Nat,+end: Nat,+ok: {Nat.is_lt(end,66n) == True{} : Bool},
           +ends: {Nat.add(i,n) == end : Nat},+wa: {S.rows(a) == 65n : Nat},+wb: {S.rows(b) == 65n : Nat},
           +wc: {S.rows(c) == 65n : Nat},+va: {C.valid(limit,a) == True{} : Bool},
           +vb: {C.valid(limit,b) == True{} : Bool},+vc: {C.valid(limit,c) == True{} : Bool}) ->
  Ready(limit,run(1n+Nat.add(n,extra),env,a,b,c,i,end)):
  match n:
    case 0n:
      +same = Equal.trans(Nat,i,Nat.add(i,0n),end,Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)),ends)
      %Equal.sym(Nat,i,end,same) : Ready(limit,run(1n+extra,env,a,b,c,_,end))
      (a,(b,(stop(extra,env,a,b,c,end,ok),(wa,(wb,(va,vb))))))
    case 1n++j:
      +more : {Nat.is_lt(i,end) == True{} : Bool} =
        %ends : {Nat.is_lt(i,_) == True{} : Bool}
        R.more(i,j)
      +fit = I.widen(i,end,65n,more,ok)
      +fuel : Nat = 1n+Nat.add(j,extra)
      +a1 = row(i,a,b)
      +b1 = row(i,b,c)
      %Equal.sym(S.Value,run(1n+fuel,env,a,b,c,i,end),run(fuel,env,a1,b1,c,1n+i,end),
        step(fuel,env,a,b,c,i,end,ok,more,wa,wb,wc)) : Ready(limit,_)
      rotate(j,extra,env,limit,a1,b1,c,1n+i,end,ok,
        Equal.trans(Nat,1n+Nat.add(i,j),Nat.add(i,1n+j),end,
          Equal.sym(Nat,Nat.add(i,1n+j),1n+Nat.add(i,j),A.right_succ(i,j)),ends),
        retains(i,C.get(b,i),a,wa),retains(i,C.get(c,i),b,wb),wc,
        moved(i,limit,a,b,fit,wb,va,vb),moved(i,limit,b,c,fit,wc,vb,vc),vc)

def complete(+env: List<&2,S.Value>,+limit: Nat,+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,
             +c: List<&2,List<&2,Nat>>,+end: Nat,+ok: {Nat.is_lt(end,66n) == True{} : Bool},
             wa: {S.rows(a) == 65n : Nat},wb: {S.rows(b) == 65n : Nat},wc: {S.rows(c) == 65n : Nat},
             va: {C.valid(limit,a) == True{} : Bool},vb: {C.valid(limit,b) == True{} : Bool},
             vc: {C.valid(limit,c) == True{} : Bool}) ->
  Ready(limit,run(66n,env,a,b,c,0n,end)):
  %I.room(end,65n,ok) : Ready(limit,run(1n+_,env,a,b,c,0n,end))
  rotate(end,Nat.sub(65n,end),env,limit,a,b,c,0n,end,ok,{==},wa,wb,wc,va,vb,vc)
