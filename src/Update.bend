import Base
import ./Access.bend as A
import ./Semantics.bend as S
import ./Store.bend as T
import ./Memory.bend as M

# Compute an absolute address, retaining the current data suffix so
# nested pointers and non-inline arrays can reset the running base.
def start(kind: A.Storage, pos: Nat, data: List<&2,Nat>) -> Nat:
  match kind:
    case A.Inline{n}: pos
    case A.Growing{}: A.word(data)
    case A.Slice{}: A.word(data)

def address(path: A.Place, +mem: List<&2,Nat>, +data: List<&2,Nat>, +pos: Nat, idx: List<&2,Nat>) -> Nat:
  match path:
    case A.Scalar{w}: pos
    case A.Member{+off,t}: address(t,mem,A.skip(off,data),Nat.add(pos,off),idx)
    case A.Follow{t}: address(t,mem,A.skip(A.word(data),mem),A.word(data),idx)
    case A.Element{+kind,w,t}:
      match idx:
        case Nil{}: 0n
        case i <> rest:
          +off = Nat.mul(i,w)
          address(t,mem,A.skip(off,A.base(kind,mem,data)),Nat.add(start(kind,pos,data),off),rest)

def suffix(x: A.Selection) -> List<&2,Nat>:
  match x:
    case A.Bytes{v,s}: s
    case A.Inside{p,s,r}: suffix(r)
    case A.Borrow{ptr,r}: suffix(r)
    case A.Row{rows,s,r}: suffix(r)

def empty(n: Nat) -> {A.skip(n,[]) == [] : List<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+i: {==}

def step(+p: Nat, +n: Nat, +mem: List<&2,Nat>) ->
  {A.skip(n,A.skip(p,mem)) == A.skip(Nat.add(p,n),mem) : List<&2,Nat>}:
  match p mem:
    case 0n _: {==}
    case 1n+i Nil{}: empty(n)
    case 1n+i h <> t: step(i,n,t)

def base_ok(+kind: A.Storage, +p: Nat, +data: List<&2,Nat>, +mem: List<&2,Nat>,
            ok: {data == A.skip(p,mem) : List<&2,Nat>}) ->
  {A.base(kind,mem,data) == A.skip(start(kind,p,data),mem) : List<&2,Nat>}:
  match kind:
    case A.Inline{n}: ok
    case A.Growing{}: {==}
    case A.Slice{}: {==}

def advance(+p: Nat, +n: Nat, +mem: List<&2,Nat>, +data: List<&2,Nat>, +rest: List<&2,Nat>,
            ok: {data == A.skip(p,mem) : List<&2,Nat>},
            tail: {rest == A.skip(n,data) : List<&2,Nat>}) ->
  {rest == A.skip(Nat.add(p,n),mem) : List<&2,Nat>}:
  %step(p,n,mem) : {rest == _ : List<&2,Nat>}
  %ok : {rest == A.skip(n,_) : List<&2,Nat>}
  tail

def locate(+path: A.Place, +x: A.Selection, +mem: List<&2,Nat>, +data: List<&2,Nat>, +pos: Nat,
           same: {data == A.skip(pos,mem) : List<&2,Nat>}, ok: A.Represents(path,x,mem,data)) ->
  {S.concat(A.value(x),suffix(x)) == A.skip(address(path,mem,data,pos,A.indices(x)),mem) : List<&2,Nat>}:
  match path x:
    case A.Scalar{w} A.Bytes{+v,+s}:
      (size,image) = ok
      %same : {S.concat(v,s) == _ : List<&2,Nat>}
      image
    case A.Member{+off,+t} A.Inside{+p,+s,+r}:
      (size,(image,inner)) = ok
      +tail : {s == A.skip(off,data) : List<&2,Nat>} =
        %size : {s == A.skip(_,data) : List<&2,Nat>}
        %image : {s == A.skip(S.count(p),_) : List<&2,Nat>}
        A.offset(p,s)
      %tail : {S.concat(A.value(r),suffix(r)) == A.skip(address(t,mem,_,Nat.add(pos,off),A.indices(r)),mem) : List<&2,Nat>}
      locate(t,r,mem,s,Nat.add(pos,off),advance(pos,off,mem,data,s,same,tail),inner)
    case A.Follow{+t} A.Borrow{+ptr,+r}:
      (room,(pointer,inner)) = ok
      %pointer : {S.concat(A.value(r),suffix(r)) == A.skip(address(t,mem,A.skip(_,mem),_,A.indices(r)),mem) : List<&2,Nat>}
      locate(t,r,mem,A.skip(ptr,mem),ptr,{==},inner)
    case A.Element{+kind,+w,+t} A.Row{+rows,+s,+r}:
      (header,(uniform,(valid,(image,inner)))) = ok
      +n = Nat.mul(S.rows(rows),w)
      +p = start(kind,pos,data)
      +tail : {s == A.skip(n,A.base(kind,mem,data)) : List<&2,Nat>} =
        %image : {s == A.skip(n,_) : List<&2,Nat>}
        A.row_offset(rows,w,s,uniform)
      %tail : {S.concat(A.value(r),suffix(r)) == A.skip(address(t,mem,_,Nat.add(p,n),A.indices(r)),mem) : List<&2,Nat>}
      locate(t,r,mem,s,Nat.add(p,n),advance(p,n,mem,A.base(kind,mem,data),s,base_ok(kind,pos,data,mem,same),tail),inner)
    case A.Scalar{w} A.Inside{p,s,r}:
      match ok:
    case A.Scalar{w} A.Borrow{ptr,r}:
      match ok:
    case A.Scalar{w} A.Row{rows,s,r}:
      match ok:
    case A.Member{o,t} A.Bytes{v,s}:
      match ok:
    case A.Member{o,t} A.Borrow{ptr,r}:
      match ok:
    case A.Member{o,t} A.Row{rows,s,r}:
      match ok:
    case A.Follow{t} A.Bytes{v,s}:
      match ok:
    case A.Follow{t} A.Inside{p,s,r}:
      match ok:
    case A.Follow{t} A.Row{rows,s,r}:
      match ok:
    case A.Element{k,w,t} A.Bytes{v,s}:
      match ok:
    case A.Element{k,w,t} A.Inside{p,s,r}:
      match ok:
    case A.Element{k,w,t} A.Borrow{ptr,r}:
      match ok:

def join(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {M.append(xs,ys) == S.concat(xs,ys) : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      %join(t,ys) : {h <> M.append(t,ys) == h <> _ : List<&2,Nat>}
      {==}

def present(xs: List<&2,Nat>) -> Type:
  match xs:
    case Nil{}: Empty
    case h <> t: Unit

def nonempty(+xs: List<&2,Nat>, +ys: List<&2,Nat>, ok: present(xs)) -> present(S.concat(xs,ys)):
  match xs:
    case Nil{}:
      match ok:
    case h <> t: Unit{}

def frame(+pos: Nat, +mem: List<&2,Nat>, +old: List<&2,Nat>, +rest: List<&2,Nat>, +data: List<&2,Nat>,
          ok: {S.concat(old,rest) == A.skip(pos,mem) : List<&2,Nat>}, exists: present(old),
          width: {True{} == Nat.is_eq(S.count(data),S.count(old)) : Bool}) ->
  {T.put_block(pos,data,mem) == Some{S.concat(A.take(pos,mem),M.append(data,rest))} : Maybe<&2,List<&2,Nat>>}:
  match pos mem:
    case 0n +xs:
      %ok : {T.replace_bytes(data,_) == Some{M.append(data,rest)} : Maybe<&2,List<&2,Nat>>}
      %join(old,rest) : {T.replace_bytes(data,_) == Some{M.append(data,rest)} : Maybe<&2,List<&2,Nat>>}
      T.replaced(data,old,rest,width)
    case 1n+i Nil{}:
      Empty.absurd({None{} == Some{M.append(data,rest)} : Maybe<&2,List<&2,Nat>>},
        %ok : present(_) nonempty(old,rest,exists))
    case 1n+i +h <> +t:
      %frame(i,t,old,rest,data,ok,exists,width) :
        {T.keep(h,T.put_block(i,data,t)) == T.keep(h,_) : Maybe<&2,List<&2,Nat>>}
      {==}

def Frame(+path: A.Place) -> Type:
  @+x:A.Selection -> @+mem:List<&2,Nat> -> @+root:Nat -> @+data:List<&2,Nat> ->
  A.Represents(path,x,mem,A.skip(root,mem)) -> present(A.value(x)) ->
  {True{} == Nat.is_eq(S.count(data),S.count(A.value(x))) : Bool} ->
  {T.put_block(address(path,mem,A.skip(root,mem),root,A.indices(x)),data,mem) ==
   Some{S.concat(A.take(address(path,mem,A.skip(root,mem),root,A.indices(x)),mem),M.append(data,suffix(x)))} :
   Maybe<&2,List<&2,Nat>>}

law certify:
  for +path: A.Place
  Frame(path)

def certify(path):
  +path = path
  +x => +mem => +root => +data => ok => exists => width =>
    frame(address(path,mem,A.skip(root,mem),root,A.indices(x)),mem,A.value(x),suffix(x),data,
          locate(path,x,mem,A.skip(root,mem),root,{==},ok),exists,width)
