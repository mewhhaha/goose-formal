import Base
import ./Semantics.bend as S

# A checked place is a path through a Wasm32 record or array. Input is
# the pointee for a borrowed parameter. Only nested references load a
# pointer. Widths here describe the bytes before any sign extension.
type Storage is Data:
  Inline{bound: Nat}
  Growing{}
  Slice{}

type Place is Data:
  Scalar{width: Nat}
  Member{offset: Nat, rest: Place}
  Follow{rest: Place}
  Element{storage: Storage, stride: Nat, rest: Place}

# A logical read gives the preceding field bytes (including padding),
# or the complete rows before a selected element. These are witnesses
# for a representation, never arguments to the flat memory evaluator.
type Selection is Data:
  Bytes{value: List<&2,Nat>, suffix: List<&2,Nat>}
  Inside{prefix: List<&2,Nat>, suffix: List<&2,Nat>, rest: Selection}
  Borrow{target: Nat, rest: Selection}
  Row{previous: List<&2,List<&2,Nat>>, suffix: List<&2,Nat>, rest: Selection}

def value(x: Selection) -> List<&2,Nat>:
  match x:
    case Bytes{v,s}: v
    case Inside{p,s,r}: value(r)
    case Borrow{ptr,r}: value(r)
    case Row{rows,s,r}: value(r)

def indices(x: Selection) -> List<&2,Nat>:
  match x:
    case Bytes{v,s}: []
    case Inside{p,s,r}: indices(r)
    case Borrow{ptr,r}: indices(r)
    case Row{rows,s,r}: S.rows(rows) <> indices(r)

def skip(n: Nat, data: List<&2,Nat>) -> List<&2,Nat>:
  match n data:
    case 0n xs: xs
    case 1n+i Nil{}: []
    case 1n+i h <> t: skip(i,t)

def take(n: Nat, data: List<&2,Nat>) -> List<&2,Nat>:
  match n data:
    case 0n _: []
    case 1n+i Nil{}: []
    case 1n+i h <> t: h <> take(i,t)

def word(+data: List<&2,Nat>) -> Nat:
  +top = Nat.add(S.cell(data,2n),Nat.mul(S.cell(data,3n),256n))
  +middle = Nat.add(S.cell(data,1n),Nat.mul(top,256n))
  Nat.add(S.cell(data,0n),Nat.mul(middle,256n))

def base(kind: Storage, +mem: List<&2,Nat>, +data: List<&2,Nat>) -> List<&2,Nat>:
  match kind:
    case Inline{n}: data
    case Growing{}: skip(word(data),mem)
    case Slice{}: skip(word(data),mem)

def bound(kind: Storage, data: List<&2,Nat>) -> Nat:
  match kind:
    case Inline{n}: n
    case Growing{}: word(skip(4n,data))
    case Slice{}: word(skip(4n,data))

def guard(ok: Bool, result: Maybe<&2,List<&2,Nat>>) -> Maybe<&2,List<&2,Nat>>:
  match ok:
    case True{}: result
    case False{}: None{}

def read(path: Place, +mem: List<&2,Nat>, +data: List<&2,Nat>, idx: List<&2,Nat>) ->
  Maybe<&2,List<&2,Nat>>:
  match path:
    case Scalar{w}: Some{take(w,data)}
    case Member{off,t}: read(t,mem,skip(off,data),idx)
    case Follow{t}: read(t,mem,skip(word(data),mem),idx)
    case Element{+kind,w,t}:
      match idx:
        case Nil{}: None{}
        case +i <> rest:
          guard(Nat.is_lt(i,bound(kind,data)),read(t,mem,skip(Nat.mul(i,w),base(kind,mem,data)),rest))

def flatten(rows: List<&2,List<&2,Nat>>) -> List<&2,Nat>:
  match rows:
    case Nil{}: []
    case h <> t: S.concat(h,flatten(t))

def Uniform(rows: List<&2,List<&2,Nat>>, +w: Nat) -> Type:
  match rows:
    case Nil{}: Unit
    case h <> t: {S.count(h) == w : Nat} & Uniform(t,w)

def Header(kind: Storage, +data: List<&2,Nat>) -> Type:
  match kind:
    case Inline{n}: Unit
    case Growing{}:
      {Nat.is_le(24n,S.count(data)) == True{} : Bool} & {word(skip(20n,data)) == 0n : Nat}
    case Slice{}: {Nat.is_le(8n,S.count(data)) == True{} : Bool}

def Represents(path: Place, x: Selection, +mem: List<&2,Nat>, +data: List<&2,Nat>) -> Type:
  match path x:
    case Scalar{w} Bytes{+v,s}:
      {S.count(v) == w : Nat} & {S.concat(v,s) == data : List<&2,Nat>}
    case Member{off,t} Inside{+p,+s,r}:
      {S.count(p) == off : Nat} & ({S.concat(p,s) == data : List<&2,Nat>} & Represents(t,r,mem,s))
    case Follow{t} Borrow{+ptr,r}:
      {Nat.is_le(4n,S.count(data)) == True{} : Bool} &
      ({ptr == word(data) : Nat} & Represents(t,r,mem,skip(ptr,mem)))
    case Element{+kind,+w,t} Row{+rows,+s,r}:
      Header(kind,data) & (Uniform(rows,w) &
        ({True{} == Nat.is_lt(S.rows(rows),bound(kind,data)) : Bool} &
        ({S.concat(flatten(rows),s) == base(kind,mem,data) : List<&2,Nat>} & Represents(t,r,mem,s))))
    case _ _: Empty

def prefix(+v: List<&2,Nat>, +s: List<&2,Nat>) ->
  {v == take(S.count(v),S.concat(v,s)) : List<&2,Nat>}:
  match v:
    case Nil{}: {==}
    case +h <> +t:
      %prefix(t,s) : {h <> t == h <> _ : List<&2,Nat>}
      {==}

def offset(+p: List<&2,Nat>, +s: List<&2,Nat>) ->
  {s == skip(S.count(p),S.concat(p,s)) : List<&2,Nat>}:
  match p:
    case Nil{}: {==}
    case h <> t: offset(t,s)

def skip_more(+p: List<&2,Nat>, +n: Nat, +s: List<&2,Nat>) ->
  {skip(n,s) == skip(Nat.add(S.count(p),n),S.concat(p,s)) : List<&2,Nat>}:
  match p:
    case Nil{}: {==}
    case h <> t: skip_more(t,n,s)

def join(+a: List<&2,Nat>, +b: List<&2,Nat>, +c: List<&2,Nat>) ->
  {S.concat(a,S.concat(b,c)) == S.concat(S.concat(a,b),c) : List<&2,Nat>}:
  match a:
    case Nil{}: {==}
    case +h <> +t:
      %join(t,b,c) : {h <> S.concat(t,S.concat(b,c)) == h <> _ : List<&2,Nat>}
      {==}

def row_offset(+rows: List<&2,List<&2,Nat>>, +w: Nat, +s: List<&2,Nat>, ok: Uniform(rows,w)) ->
  {s == skip(Nat.mul(S.rows(rows),w),S.concat(flatten(rows),s)) : List<&2,Nat>}:
  match rows:
    case Nil{}: {==}
    case +h <> +t:
      (size,rest) = ok
      +n = Nat.mul(S.rows(t),w)
      %size : {s == skip(Nat.add(_,n),S.concat(S.concat(h,flatten(t)),s)) : List<&2,Nat>}
      %join(h,flatten(t),s) : {s == skip(Nat.add(S.count(h),n),_) : List<&2,Nat>}
      %skip_more(h,n,S.concat(flatten(t),s)) : {s == _ : List<&2,Nat>}
      row_offset(t,w,s,rest)

def agree(+path: Place, +x: Selection, +mem: List<&2,Nat>, +data: List<&2,Nat>,
          ok: Represents(path,x,mem,data)) ->
  {Some{value(x)} == read(path,mem,data,indices(x)) : Maybe<&2,List<&2,Nat>>}:
  match path x:
    case Scalar{+w} Bytes{+v,+s}:
      (size,image) = ok
      %size : {Some{v} == Some{take(_,data)} : Maybe<&2,List<&2,Nat>>}
      %image : {Some{v} == Some{take(S.count(v),_)} : Maybe<&2,List<&2,Nat>>}
      %prefix(v,s) : {Some{v} == Some{_} : Maybe<&2,List<&2,Nat>>}
      {==}
    case Member{+off,+t} Inside{+p,+s,+r}:
      (size,(image,inner)) = ok
      %size : {Some{value(r)} == read(t,mem,skip(_,data),indices(r)) : Maybe<&2,List<&2,Nat>>}
      %image : {Some{value(r)} == read(t,mem,skip(S.count(p),_),indices(r)) : Maybe<&2,List<&2,Nat>>}
      %offset(p,s) : {Some{value(r)} == read(t,mem,_,indices(r)) : Maybe<&2,List<&2,Nat>>}
      agree(t,r,mem,s,inner)
    case Follow{+t} Borrow{+ptr,+r}:
      (room,(address,inner)) = ok
      %address : {Some{value(r)} == read(t,mem,skip(_,mem),indices(r)) : Maybe<&2,List<&2,Nat>>}
      agree(t,r,mem,skip(ptr,mem),inner)
    case Element{+kind,+w,+t} Row{+rows,+s,+r}:
      (header,(uniform,(valid,(image,inner)))) = ok
      +n = Nat.mul(S.rows(rows),w)
      %valid : {Some{value(r)} == guard(_,read(t,mem,skip(n,base(kind,mem,data)),indices(r))) : Maybe<&2,List<&2,Nat>>}
      %image : {Some{value(r)} == read(t,mem,skip(n,_),indices(r)) : Maybe<&2,List<&2,Nat>>}
      %row_offset(rows,w,s,uniform) : {Some{value(r)} == read(t,mem,_,indices(r)) : Maybe<&2,List<&2,Nat>>}
      agree(t,r,mem,s,inner)
    case Scalar{w} Inside{p,s,r}:
      match ok:
    case Scalar{w} Borrow{ptr,r}:
      match ok:
    case Scalar{w} Row{rows,s,r}:
      match ok:
    case Member{o,t} Bytes{v,s}:
      match ok:
    case Member{o,t} Borrow{ptr,r}:
      match ok:
    case Member{o,t} Row{rows,s,r}:
      match ok:
    case Follow{t} Bytes{v,s}:
      match ok:
    case Follow{t} Inside{p,s,r}:
      match ok:
    case Follow{t} Row{rows,s,r}:
      match ok:
    case Element{k,w,t} Bytes{v,s}:
      match ok:
    case Element{k,w,t} Inside{p,s,r}:
      match ok:
    case Element{k,w,t} Borrow{ptr,r}:
      match ok:

def Correct(+path: Place) -> Type:
  @+x:Selection -> @+mem:List<&2,Nat> -> @+address:Nat ->
  Represents(path,x,mem,skip(address,mem)) ->
  {Some{value(x)} == read(path,mem,skip(address,mem),indices(x)) : Maybe<&2,List<&2,Nat>>}

law certify:
  for +path: Place
  Correct(path)

def certify(path):
  +path = path
  +x => +mem => +address => ok => agree(path,x,mem,skip(address,mem),ok)
