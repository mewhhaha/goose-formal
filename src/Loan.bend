import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Memory.bend as M
import ./Store.bend as T

# Each effect receives a base pointer into the same flat memory. Calls
# restore the caller's base on return. A fault stops the continuation.
type Effect is Data:
  Observe{}
  Write{data: List<&2,Nat>}
  Call{offset: Nat, body: Effect}
  Then{first: Effect, second: Effect}

def resume(next: List<&2,Nat> -> Maybe<&2,List<&2,Nat>>, result: Maybe<&2,List<&2,Nat>>) ->
  Maybe<&2,List<&2,Nat>>:
  match result:
    case None{}: None{}
    case Some{mem}: next(mem)

def run(e: Effect, +base: Nat, mem: List<&2,Nat>) -> Maybe<&2,List<&2,Nat>>:
  match e:
    case Observe{}: Some{mem}
    case Write{data}: T.put_block(base,data,mem)
    case Call{offset,body}: run(body,Nat.add(base,offset),mem)
    case Then{a,b}: resume(xs => run(b,base,xs),run(a,base,mem))

def image(prefix: List<&2,Nat>, bytes: List<&2,Nat>, rest: List<&2,Nat>) -> List<&2,Nat>:
  M.append(prefix,M.append(bytes,rest))

# Equal width is part of the certificate. No guessed final address,
# callee-local memory snapshot, or promise about surrounding bytes.
def Frame(+e: Effect, +xs: List<&2,Nat>, +ys: List<&2,Nat>) -> Type:
  {S.count(xs) == S.count(ys) : Nat} &
  (@+p:List<&2,Nat> -> @+q:List<&2,Nat> ->
   {run(e,S.count(p),image(p,xs,q)) == Some{image(p,ys,q)} : Maybe<&2,List<&2,Nat>>})

def read(xs: List<&2,Nat>) -> Frame(Observe{},xs,xs):
  ({==},+p => +q => {==})

def size(+a: List<&2,Nat>, +b: List<&2,Nat>) ->
  {Nat.add(S.count(a),S.count(b)) == S.count(M.append(a,b)) : Nat}:
  match a:
    case Nil{}: {==}
    case h <> +t:
      %size(t,b) : {1n+Nat.add(S.count(t),S.count(b)) == 1n+_ : Nat}
      {==}

def equal(+x: Nat, +y: Nat, width: {x == y : Nat}) ->
  {x == y : Nat} & {True{} == Nat.is_eq(y,x) : Bool}:
  %width : {x == _ : Nat} & {True{} == Nat.is_eq(_,x) : Bool}
  ({==},Equal.sym(Bool,Nat.is_eq(x,x),True{},T.same(x)))

def write(+xs: List<&2,Nat>, +ys: List<&2,Nat>,
          width: {S.count(xs) == S.count(ys) : Nat} & {True{} == Nat.is_eq(S.count(ys),S.count(xs)) : Bool}) ->
  Frame(Write{ys},xs,ys):
  (same,fits) = width
  (same,+p => +q =>
    %A.right_zero(S.count(p)) :
      {T.put_block(_,ys,image(p,xs,q)) == Some{image(p,ys,q)} : Maybe<&2,List<&2,Nat>>}
    T.block_offset(p,0n,ys,M.append(xs,q),M.append(ys,q),T.replaced(ys,xs,q,fits)))

law store:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for width: {S.count(xs) == S.count(ys) : Nat}
  Frame(Write{ys},xs,ys)

def store(xs,ys,width):
  +xs = xs
  +ys = ys
  write(xs,ys,equal(S.count(xs),S.count(ys),width))

law sequence:
  for +a: Effect
  for +b: Effect
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +zs: List<&2,Nat>
  for first: Frame(a,xs,ys)
  for second: Frame(b,ys,zs)
  Frame(Then{a,b},xs,zs)

def sequence(a,b,xs,ys,zs,first,second):
  (l,f) = first
  (r,g) = second
  +a = a
  +b = b
  +xs = xs
  +ys = ys
  +zs = zs
  (%r : {S.count(xs) == _ : Nat} l,+p => +q =>
    %Equal.sym(Maybe<&2,List<&2,Nat>>,run(a,S.count(p),image(p,xs,q)),Some{image(p,ys,q)},f(p,q)) :
      {resume(mem => run(b,S.count(p),mem),_) ==
       Some{image(p,zs,q)} : Maybe<&2,List<&2,Nat>>}
    g(p,q))

def join(+a: List<&2,Nat>, +b: List<&2,Nat>, +c: List<&2,Nat>) ->
  {M.append(M.append(a,b),c) == M.append(a,M.append(b,c)) : List<&2,Nat>}:
  match a:
    case Nil{}: {==}
    case +h <> +t:
      %join(t,b,c) : {h <> M.append(M.append(t,b),c) == h <> _ : List<&2,Nat>}
      {==}

def focus(+p: List<&2,Nat>, +a: List<&2,Nat>, +x: List<&2,Nat>, +b: List<&2,Nat>, +q: List<&2,Nat>) ->
  {image(M.append(p,a),x,M.append(b,q)) == image(p,image(a,x,b),q) : List<&2,Nat>}:
  %Equal.sym(List<&2,Nat>,M.append(image(a,x,b),q),M.append(a,M.append(M.append(x,b),q)),
    join(a,M.append(x,b),q)) :
    {image(M.append(p,a),x,M.append(b,q)) == M.append(p,_) : List<&2,Nat>}
  %Equal.sym(List<&2,Nat>,M.append(M.append(x,b),q),M.append(x,M.append(b,q)),join(x,b,q)) :
    {image(M.append(p,a),x,M.append(b,q)) == M.append(p,M.append(a,_)) : List<&2,Nat>}
  join(p,a,image(x,b,q))

def widths(+a: List<&2,Nat>, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +b: List<&2,Nat>,
           width: {S.count(xs) == S.count(ys) : Nat}) ->
  {S.count(image(a,xs,b)) == S.count(image(a,ys,b)) : Nat}:
  %size(a,M.append(xs,b)) : {_ == S.count(image(a,ys,b)) : Nat}
  %size(a,M.append(ys,b)) : {Nat.add(S.count(a),S.count(M.append(xs,b))) == _ : Nat}
  %size(xs,b) : {Nat.add(S.count(a),_) == Nat.add(S.count(a),S.count(M.append(ys,b))) : Nat}
  %size(ys,b) : {Nat.add(S.count(a),Nat.add(S.count(xs),S.count(b))) == Nat.add(S.count(a),_) : Nat}
  %width : {Nat.add(S.count(a),Nat.add(S.count(xs),S.count(b))) ==
    Nat.add(S.count(a),Nat.add(_,S.count(b))) : Nat}
  {==}

# The child receives only the middle interval. The caller cannot touch
# it until return. No reference is returned from the effect language.
law reborrow:
  for +e: Effect
  for +a: List<&2,Nat>
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +b: List<&2,Nat>
  for child: Frame(e,xs,ys)
  Frame(Call{S.count(a),e},image(a,xs,b),image(a,ys,b))

def reborrow(e,a,xs,ys,b,child):
  (width,step) = child
  +e = e
  +a = a
  +xs = xs
  +ys = ys
  +b = b
  (widths(a,xs,ys,b,width),+p => +q =>
    %focus(p,a,xs,b,q) :
      {run(e,Nat.add(S.count(p),S.count(a)),_) == Some{image(p,image(a,ys,b),q)} : Maybe<&2,List<&2,Nat>>}
    %focus(p,a,ys,b,q) :
      {run(e,Nat.add(S.count(p),S.count(a)),image(M.append(p,a),xs,M.append(b,q))) == Some{_} :
        Maybe<&2,List<&2,Nat>>}
    %Equal.sym(Nat,Nat.add(S.count(p),S.count(a)),S.count(M.append(p,a)),size(p,a)) :
      {run(e,_,image(M.append(p,a),xs,M.append(b,q))) == Some{image(M.append(p,a),ys,M.append(b,q))} :
        Maybe<&2,List<&2,Nat>>}
    step(M.append(p,a),M.append(b,q)))
