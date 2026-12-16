import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./RowPush.bend as P
import ./Resize.bend as R

# Each logical row is the little-endian byte image of one array element.
# Keep row boundaries through every push. Flatten only at the Wasm boundary.
def packed(xs: List<&2,List<&2,Nat>>) -> List<&2,Nat>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: S.concat(h,packed(t))

def pushes(k: Nat, xs: List<&2,List<&2,Nat>>, +p: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  match k:
    case 0n: xs
    case 1n+j: pushes(j,S.extend_rows(xs,p),p)

def one(+xs: List<&2,List<&2,Nat>>, +p: List<&2,Nat>) ->
  {packed(S.extend_rows(xs,p)) == S.concat(packed(xs),p) : List<&2,Nat>}:
  match xs:
    case Nil{}: Equal.sym(List<&2,Nat>,p,S.concat(p,Nil{}),R.blank(p))
    case +h <> +t:
      %Equal.sym(List<&2,Nat>,S.concat(S.concat(h,packed(t)),p),S.concat(h,S.concat(packed(t),p)),
                 R.append_twice(h,packed(t),p)) :
        {S.concat(h,packed(S.extend_rows(t,p))) == _ : List<&2,Nat>}
      %one(t,p) :
        {S.concat(h,packed(S.extend_rows(t,p))) == S.concat(h,_) : List<&2,Nat>}
      {==}

def length(+k: Nat, +xs: List<&2,List<&2,Nat>>, +p: List<&2,Nat>) ->
  {S.rows(pushes(k,xs,p)) == Nat.add(k,S.rows(xs)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+j:
      +n = S.rows(xs)
      +out = S.rows(pushes(j,S.extend_rows(xs,p),p))
      %A.right_succ(j,n) : {out == _ : Nat}
      %P.count(xs,p) : {out == Nat.add(j,_) : Nat}
      length(j,S.extend_rows(xs,p),p)

def contents(+k: Nat, +xs: List<&2,List<&2,Nat>>, +p: List<&2,Nat>) ->
  {packed(pushes(k,xs,p)) == S.concat(packed(xs),R.copies(k,p)) : List<&2,Nat>}:
  match k:
    case 0n: R.blank(packed(xs))
    case 1n+j:
      +out = packed(pushes(j,S.extend_rows(xs,p),p))
      +tail = R.copies(j,p)
      %R.append_twice(packed(xs),p,tail) : {out == _ : List<&2,Nat>}
      %one(xs,p) : {out == S.concat(_,tail) : List<&2,Nat>}
      contents(j,S.extend_rows(xs,p),p)

def observed(+k: Nat, xs: List<&2,List<&2,Nat>>, +p: List<&2,Nat>, c: Nat, r: Nat) -> R.Outcome:
  +ys = pushes(k,xs,p)
  R.Published{S.rows(ys),Nat.add(c,S.count(R.copies(k,p))),packed(ys),r}

def Reserved(+src: List<&2,Nat>, +dst: List<&2,Nat>) -> Type:
  @+xs:List<&2,List<&2,Nat>> -> @+t:Z.Signed -> @+c:Nat -> @+r:Nat ->
  {observed(R.gap(S.rows(xs),R.target(t)),xs,src,c,r) ==
   R.run(dst,S.rows(xs),t,c,packed(xs),Nat.add(R.gap(S.rows(xs),R.target(t)),r)) : R.Outcome}

def success(+p: List<&2,Nat>) -> Reserved(p,p):
  +p = p
  +xs => +t => +c => +r =>
    +n = S.rows(xs)
    +k = R.gap(n,R.target(t))
    +end = Nat.add(c,S.count(R.copies(k,p)))
    %R.postcondition(p)(n,t,c,packed(xs),r) :
      {observed(k,xs,p,c,r) == _ : R.Outcome}
    %length(k,xs,p) :
      {observed(k,xs,p,c,r) == R.Published{_,end,S.concat(packed(xs),R.copies(k,p)),r} : R.Outcome}
    %contents(k,xs,p) :
      {observed(k,xs,p,c,r) == R.Published{S.rows(pushes(k,xs,p)),end,_,r} : R.Outcome}
    {==}

# At the first failed allocation only the already completed rows are visible.
def stopped(+r: Nat, xs: List<&2,List<&2,Nat>>, +p: List<&2,Nat>, c: Nat) -> R.Outcome:
  +ys = pushes(r,xs,p)
  R.Exhausted{S.rows(ys),Nat.add(c,S.count(R.copies(r,p))),packed(ys)}

def Short(+src: List<&2,Nat>, +dst: List<&2,Nat>) -> Type:
  @+xs:List<&2,List<&2,Nat>> -> @+t:Z.Signed -> @+c:Nat -> @+r:Nat ->
  Z.Below(r,R.gap(S.rows(xs),R.target(t))) ->
  {stopped(r,xs,src,c) == R.run(dst,S.rows(xs),t,c,packed(xs),r) : R.Outcome}

def exhaustion(+p: List<&2,Nat>) -> Short(p,p):
  +xs => +t => +c => +r => small =>
    +end = Nat.add(c,S.count(R.copies(r,p)))
    %R.insufficient(p)(S.rows(xs),t,c,packed(xs),r,small) :
      {stopped(r,xs,p,c) == _ : R.Outcome}
    %length(r,xs,p) :
      {stopped(r,xs,p,c) == R.Exhausted{_,end,S.concat(packed(xs),R.copies(r,p))} : R.Outcome}
    %contents(r,xs,p) :
      {stopped(r,xs,p,c) == R.Exhausted{S.rows(pushes(r,xs,p)),end,_} : R.Outcome}
    {==}

def Rows(+src: List<&2,Nat>, +dst: List<&2,Nat>) -> Type:
  Reserved(src,dst) & Short(src,dst)

law grow:
  for +p: List<&2,Nat>
  Rows(p,p)

def grow(p):
  +p = p
  (success(p),exhaustion(p))
