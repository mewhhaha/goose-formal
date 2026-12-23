import Base
import ./DecimalRun.bend as R
import ./DecimalScan.bend as D
import ./DecimalSource.bend as Source
import ./DecimalText.bend as T
import ./Bounds.bend as A
import ./Goose.bend as G
import ./Refine.bend as Refine
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SuffixText.bend as X

# The reader on the front of a text is the reader on those bytes alone.
def front(+n: Nat, +xs: List<&2,Nat>) -> S.Value:
  S.Good{S.View{0n,n,xs}}

# The checked subslice of the first bytes is that front.
def slice(+held: Bool, +e: Nat, +xs: List<&2,Nat>) -> S.Value:
  S.within(held,S.within(Nat.is_le(0n,e),S.Good{S.View{0n,Nat.sub(e,0n),xs}}))

def opened(+e: Nat, +xs: List<&2,Nat>) -> {front(e,xs) == slice(True{},e,xs) : S.Value}:
  match e:
    case 0n: {==}
    case 1n+i: {==}

def Fits(+n: Nat, +xs: List<&2,Nat>) -> Data:
  {Nat.is_le(n,S.count(xs)) == True{} : Bool}

def taken(n: Nat, xs: List<&2,Nat>, fit: Fits(n,xs)) -> {S.count(X.take(n,xs)) == n : Nat}:
  match n xs:
    case 0n _: {==}
    case 1n+i Nil{}:
      Empty.absurd({0n == 1n+i : Nat},%Equal.sym(Bool,False{},True{},fit) : A.Truth(_) Unit{})
    case 1n+ +i x <> +rest:
      %Equal.sym(Nat,S.count(X.take(i,rest)),i,taken(i,rest,fit)) : {1n+_ == 1n+i : Nat}
      {==}

def fetched(n: Nat, xs: List<&2,Nat>, v: Nat) ->
  {S.within(Nat.is_lt(v,n),S.fetch(xs,v)) == S.within(Nat.is_lt(v,n),S.fetch(X.take(n,xs),v)) : S.Value}:
  match n xs v:
    case 0n _ 0n: {==}
    case 0n _ 1n+j: {==}
    case 1n+i Nil{} _: {==}
    case 1n+i x <> rest 0n: {==}
    case 1n+i x <> rest 1n+j: fetched(i,rest,j)

# A trip uses the text only through its length and the byte it reads.
def digit(+p: S.Policy, +b: S.Value) -> S.Value:
  S.widen_unsigned(S.binary(S.WrapSub{8n},p,b,S.word(48n)))

def turn(+k: Nat, +p: S.Policy, +len: Nat, +xs: S.Value, +start: S.Value, +v: S.Value, +n: S.Value, +b: S.Value) -> S.Value:
  +d = digit(p,b)
  test = S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.SignedLt{},p,v,S.word(len)),
    S.binary(S.Ge{},p,b,S.word(48n))),S.binary(S.Le{},p,b,S.word(57n)))
  S.choose(test,
    S.seq(d,S.choose(D.over(p,n,d),D.out(S.word(0n),False{},v),
      S.seq(D.grown(p,n,d),S.seq(D.moved(p,v),D.trip(k,p,xs,start,D.moved(p,v),D.grown(p,n,d)))))),
    D.finish(p,start,v,n))

def byte(+len: Nat, +xs: List<&2,Nat>, v: S.Value) ->
  {D.byte(front(len,xs),v) == D.byte(front(len,X.take(len,xs)),v) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{at}}: fetched(len,xs,at)
    case S.Good{S.Bit{b}}: {==}
    case S.Good{S.Limit{a,b}}: {==}
    case S.Good{S.Power{b}}: {==}
    case S.Good{S.Flags{b}}: {==}
    case S.Good{S.Int{a,b}}: {==}
    case S.Good{S.Float{a,b}}: {==}
    case S.Good{S.View{a,b,c}}: {==}
    case S.Good{S.Pair{a,b}}: {==}
    case S.Good{S.Buffer{a,b}}: {==}
    case S.Good{S.Table{a}}: {==}
    case S.Good{S.Row{a}}: {==}
    case S.Good{S.PendingRow{a}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{a,b,c}}: {==}

def cut(+k: Nat, +p: S.Policy, +len: Nat, +xs: List<&2,Nat>, +start: S.Value, +v: S.Value, +n: S.Value) ->
  {D.trip(k,p,front(len,xs),start,v,n) == D.trip(k,p,front(len,X.take(len,xs)),start,v,n) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +i:
      +ys = X.take(len,xs)
      +b = D.byte(front(len,xs),v)
      +d = digit(p,b)
      %byte(len,xs,v) :
        {D.trip(1n+i,p,front(len,xs),start,v,n) == turn(i,p,len,front(len,ys),start,v,n,_) : S.Value}
      %cut(i,p,len,xs,start,D.moved(p,v),D.grown(p,n,d)) :
        {D.trip(1n+i,p,front(len,xs),start,v,n) ==
          S.choose(S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.SignedLt{},p,v,S.word(len)),
              S.binary(S.Ge{},p,b,S.word(48n))),S.binary(S.Le{},p,b,S.word(57n))),
            S.seq(d,S.choose(D.over(p,n,d),D.out(S.word(0n),False{},v),S.seq(D.grown(p,n,d),S.seq(D.moved(p,v),_)))),
            D.finish(p,start,v,n)) : S.Value}
      {==}

def alone(+k: Nat, +p: S.Policy, +len: Nat, +xs: List<&2,Nat>, fit: Fits(len,xs)) ->
  {D.trip(k,p,front(len,xs),S.word(0n),S.word(0n),S.word(0n)) ==
    D.trip(k,p,S.view(X.take(len,xs)),S.word(0n),S.word(0n),S.word(0n)) : S.Value}:
  +z = S.word(0n)
  +ys = X.take(len,xs)
  %Equal.sym(Nat,S.count(ys),len,taken(len,xs,fit)) :
    {D.trip(k,p,front(len,xs),z,z,z) == D.trip(k,p,S.Good{S.View{0n,_,ys}},z,z,z) : S.Value}
  cut(k,p,len,xs,z,z,z)

# More trips than the text needs do not change the answer.
def read(+xs: List<&2,Nat>) -> S.Atom:
  T.number(T.signed(xs),0n,0n,False{})

def some(+xs: List<&2,Nat>, +extra: Nat, b: {Z.high(63n,S.count(xs)) == False{} : Bool} & R.Under(0n,S.count(xs))) ->
  R.Outcome(1n+Nat.add(S.count(xs),extra),xs,0n,0n,0n,T.number(xs,0n,0n,False{})):
  (+fit,+less) = b
  R.run(xs,extra,xs,0n,0n,0n,False{},{==},fit,{==},{==},{==},{==})

def begun(+xs: List<&2,Nat>, +extra: Nat, +inside: Bool,
          link: {Cmp.is_lt(Z.order(False{},Z.high(63n,S.count(xs)),0n,S.count(xs))) == inside : Bool}) ->
  R.Outcome(1n+Nat.add(S.count(xs),extra),xs,0n,0n,0n,T.number(Bool.pick(List<&2,Nat>,inside,xs,Nil{}),0n,0n,False{})):
  match inside:
    case True{}:
      some(xs,extra,R.bounded(Z.high(63n,S.count(xs)),0n,S.count(xs),link))
    case False{}:
      +k = Nat.add(S.count(xs),extra)
      %Equal.sym(S.Value,D.trip(1n+k,S.Exact{},S.view(xs),S.word(0n),S.word(0n),S.word(0n)),
          D.finish(S.Exact{},S.word(0n),S.word(0n),S.word(0n)),
          R.stopped(k,xs,0n,0n,0n,R.closed(xs,0n,{==},link))) :
        {_ == S.Good{T.answer(0n,False{},0n)} : S.Value}
      {==}

def exact(+xs: List<&2,Nat>, +extra: Nat) ->
  {D.trip(1n+Nat.add(S.count(xs),extra),S.Exact{},S.view(xs),S.word(0n),S.word(0n),S.word(0n)) == S.Good{read(xs)} : S.Value}:
  begun(xs,extra,Cmp.is_lt(Z.compare(0n,S.count(xs))),{==})

def frame(+xs: List<&2,Nat>) -> G.Env:
  +z = S.word(0n)
  G.Bind{0n,S.view(xs),G.Bind{1n,z,G.Bind{2n,z,G.Bind{3n,z,G.EmptyEnv{}}}}}

def wrapped(+xs: List<&2,Nat>, +extra: Nat, +m: Nat) ->
  {D.trip(1n+Nat.add(S.count(xs),extra),S.Modulo{m},S.view(xs),S.word(0n),S.word(0n),S.word(0n)) == S.Good{read(xs)} : S.Value}:
  +z = S.word(0n)
  +k : Nat = 1n+Nat.add(S.count(xs),extra)
  +place : Source.Place = Source.Alone{}
  +tree = G.descend(k,0n,Source.body(0n))
  +env = frame(xs)
  +ok = Equal.trans(S.Value,G.execute(tree,env,S.Exact{}),D.trip(k,S.Exact{},S.view(xs),z,z,z),S.Good{read(xs)},
    Source.raw(k,place,env,S.Exact{}),exact(xs,extra))
  %Source.raw(k,place,env,S.Modulo{m}) : {_ == S.Good{read(xs)} : S.Value}
  Equal.sym(S.Value,S.Good{read(xs)},G.execute(tree,env,S.Modulo{m}),
    %ok : Refine.Refines(_,G.execute(tree,env,S.Modulo{m}))
    Refine.execute_simulation(tree,env,m))

def rest(len: Nat, n: Nat, fit: {Nat.is_le(len,n) == True{} : Bool}) -> {Nat.add(len,Nat.sub(n,len)) == n : Nat}:
  match len n:
    case 0n 0n: {==}
    case 0n 1n+i: {==}
    case 1n+i 0n:
      Empty.absurd({Nat.add(1n+i,Nat.sub(0n,1n+i)) == 0n : Nat},%Equal.sym(Bool,False{},True{},fit) : A.Truth(_) Unit{})
    case 1n+ +i 1n+ +j:
      %Equal.sym(Nat,Nat.add(i,Nat.sub(j,i)),j,rest(i,j,fit)) : {1n+_ == 1n+j : Nat}
      {==}

# Every amount of fuel from the front's own length upward reads the same.
def spare(+len: Nat, +xs: List<&2,Nat>, +extra: Nat, +m: Nat, +fit: Fits(len,xs)) ->
  {D.trip(1n+Nat.add(len,extra),S.Modulo{m},front(len,xs),S.word(0n),S.word(0n),S.word(0n)) == S.Good{read(X.take(len,xs))} : S.Value}:
  +z = S.word(0n)
  +ys = X.take(len,xs)
  %Equal.sym(S.Value,D.trip(1n+Nat.add(len,extra),S.Modulo{m},front(len,xs),z,z,z),
      D.trip(1n+Nat.add(len,extra),S.Modulo{m},S.view(ys),z,z,z),alone(1n+Nat.add(len,extra),S.Modulo{m},len,xs,fit)) :
    {_ == S.Good{read(ys)} : S.Value}
  %taken(len,xs,fit) : {D.trip(1n+Nat.add(_,extra),S.Modulo{m},S.view(ys),z,z,z) == S.Good{read(ys)} : S.Value}
  wrapped(ys,extra,m)

def same(+len: Nat, +xs: List<&2,Nat>, +m: Nat, +fit: Fits(len,xs)) ->
  {D.trip(1n+S.count(xs),S.Modulo{m},front(len,xs),S.word(0n),S.word(0n),S.word(0n)) ==
    D.trip(1n+len,S.Modulo{m},front(len,xs),S.word(0n),S.word(0n),S.word(0n)) : S.Value}:
  +z = S.word(0n)
  +a : S.Value = S.Good{read(X.take(len,xs))}
  Equal.trans(S.Value,D.trip(1n+S.count(xs),S.Modulo{m},front(len,xs),z,z,z),a,D.trip(1n+len,S.Modulo{m},front(len,xs),z,z,z),
    %rest(len,S.count(xs),fit) : {D.trip(1n+_,S.Modulo{m},front(len,xs),z,z,z) == a : S.Value}
    spare(len,xs,Nat.sub(S.count(xs),len),m,fit),
    Equal.sym(S.Value,D.trip(1n+len,S.Modulo{m},front(len,xs),z,z,z),a,
      %A.right_zero(len) : {D.trip(1n+_,S.Modulo{m},front(len,xs),z,z,z) == a : S.Value}
      spare(len,xs,0n,m,fit)))
