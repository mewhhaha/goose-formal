import Base
import ./Bounds.bend as A
import ./DecimalAgreement.bend as DA
import ./Goose.bend as G
import ./Grid.bend as Gr
import ./LocationFuel.bend as Fu
import ./LocationSource.bend as Src
import ./LocationText.bend as T
import ./LocationTrip.bend as Q
import ./ProbeStep.bend as Pr
import ./Residue.bend as R
import ./RowBound.bend as H
import ./RowRange.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Threshold.bend as Th
import ./Wasm.bend as W

# Bounds that can be used more than once.
def Less(+a: Nat,+b: Nat) -> Data: {Nat.is_lt(a,b) == True{} : Bool}

def less(+a: Nat,+b: Nat,+p: Less(a,b)) -> Z.Below(a,b): H.less(a,b,p)
def fact(+a: Nat,+b: Nat,p: Z.Below(a,b)) -> Less(a,b): R.smaller(a,b,p)

# The first byte of a part, and the part behind it.
def opened(i: Nat,+d: Nat,xs: List<&2,Nat>,p: Z.Below(i,S.count(xs))) ->
  {T.part(xs,i,1n+d) == W.byte(xs,i) <> T.part(xs,1n+i,d) : List<&2,Nat>}:
  match i xs:
    case 0n Nil{}: Empty.absurd({T.part([],0n,1n+d) == W.byte([],0n) <> T.part([],1n,d) : List<&2,Nat>},p)
    case 1n+ +j Nil{}: Empty.absurd({T.part([],1n+j,1n+d) == W.byte([],1n+j) <> T.part([],2n+j,d) : List<&2,Nat>},Fu.none(1n+j,p))
    case 0n x <> t: {==}
    case 1n+j x <> t: opened(j,d,t,p)

def compared(+i: Nat,+e: Nat,p: Z.Below(i,Z.weight(63n)),q: Z.Below(e,Z.weight(63n))) -> {Z.compare(i,e) == Nat.cmp(i,e) : Cmp}:
  D.same(True{},i,e,p,q)

def counted(+text: List<&2,Nat>,+d: Nat,+l: Nat,+c: Nat,+i: Nat) -> S.Value:
  Src.pair(T.line(T.part(text,i,d),l),T.column(T.part(text,i,d),c))

def after(+n: Nat,+env: G.Env,+z: Nat,v: S.Value) -> S.Value:
  G.execute(Src.loop(n),G.Bind{7n,S.word(z),G.Bind{9n,v,env}},S.Exact{})

def branches(+h: Bool,+n: Nat,+env: G.Env,+i: Nat,+x: Nat,+t: List<&2,Nat>,+l: Nat,+c: Nat,+same: {Nat.is_eq(x,10n) == h : Bool},
             line: {after(n,env,i,Src.pair(1n+l,1n)) == Src.pair(T.line(t,1n+l),T.column(t,1n)) : S.Value},
             on: {after(n,env,i,Src.pair(l,1n+c)) == Src.pair(T.line(t,l),T.column(t,1n+c)) : S.Value}) ->
  {S.chain(S.choose(S.bit(Nat.is_eq(x,10n)),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+v => after(n,env,i,v)) ==
   Src.pair(T.line(x <> t,l),T.column(x <> t,c)) : S.Value}:
  match h:
    case True{}:
      %Equal.sym(Bool,Nat.is_eq(x,10n),True{},same) :
        {S.chain(S.choose(S.bit(_),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+v => after(n,env,i,v)) ==
         Src.pair(T.line(t,Bool.pick(Nat,_,1n+l,l)),T.column(t,Bool.pick(Nat,_,1n,1n+c))) : S.Value}
      line
    case False{}:
      %Equal.sym(Bool,Nat.is_eq(x,10n),False{},same) :
        {S.chain(S.choose(S.bit(_),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+v => after(n,env,i,v)) ==
         Src.pair(T.line(t,Bool.pick(Nat,_,1n+l,l)),T.column(t,Bool.pick(Nat,_,1n,1n+c))) : S.Value}
      on

# A counter that starts at one is at most one ahead of the cursor.
def Counter(+l: Nat,+i: Nat) -> Data: Less(l,2n+i)

def grown(+l: Nat,+i: Nat,+p: Counter(l,i)) -> Counter(1n+l,1n+i): p
def reset(+i: Nat) -> Counter(1n,1n+i): {==}

# A counter stays below the largest word while the cursor is inside.
def room(+w: Nat,+l: Nat,+i: Nat,+e: Nat,+p: Counter(l,i),q: Z.Below(i,e),+fit: Less(1n+e,w)) -> Less(1n+l,w):
  fact(1n+l,w,Th.grow(1n+l,2n+e,w,Gr.chain(l,1n+i,e,less(l,2n+i,p),q),less(1n+e,w,fit)))

def counts(+k: Nat,+l: Nat,+fit: Less(1n+l,Z.weight(k))) -> {S.calculate_at(k,S.Plus{},False{},S.Exact{},S.word(l),S.word(1n)) == S.word(1n+l) : S.Value}:
  Pr.plus_one(k,l,less(1n+l,Z.weight(k),fit))

def low(+w: Nat,+x: Nat,+fit: Less(1n+x,w)) -> Z.Below(x,w):
  Th.grow(x,1n+x,w,R.self(x),A.weaken(1n+x,w,less(1n+x,w,fit)))

def inner(+w: Nat,+i: Nat,+e: Nat,+go: Less(i,e),+fit: Less(1n+e,w)) -> Z.Below(i,w):
  Th.grow(i,e,w,less(i,e,go),A.weaken(e,w,low(w,e,fit)))

# At the limit the loop keeps its counters.
def stopped(+n: Nat,+env: G.Env,+record: S.Value,+i: Nat,+x: S.Value,+fit: Less(1n+i,Z.weight(63n))) ->
  {Src.turn(n,S.Exact{},env,record,S.word(i),S.word(i),x) == x : S.Value}:
  +go = Src.visited(S.Exact{},record,S.word(i),x)
  +more = S.chain(go,+v => S.seq(Src.plus(S.Exact{},S.word(i)),G.execute(Src.loop(n),G.Bind{7n,Src.plus(S.Exact{},S.word(i)),G.Bind{9n,v,env}},S.Exact{})))
  %Equal.sym(Cmp,Z.compare(i,i),Nat.cmp(i,i),compared(i,i,low(Z.weight(63n),i,fit),low(Z.weight(63n),i,fit))) : {S.choose(S.bit(Cmp.is_lt(_)),more,x) == x : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,i),False{},R.same(i)) : {S.choose(S.bit(_),more,x) == x : S.Value}
  {==}

# Below the limit it reads one byte and moves on.
def moved(+n: Nat,+env: G.Env,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+go: Less(i,e),+inside: Less(e,1n+S.count(text)),
          +fit: Less(1n+e,Z.weight(63n)),+pl: Counter(l,i),+pc: Counter(c,i)) ->
  {Src.turn(n,S.Exact{},env,S.view(text),S.word(i),S.word(e),Src.pair(l,c)) ==
   S.chain(S.choose(S.bit(Nat.is_eq(W.byte(text,i),10n)),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+v => after(n,env,1n+i,v)) : S.Value}:
  +o : S.Policy = S.Exact{}
  +y = W.byte(text,i)
  +want = S.chain(S.choose(S.bit(Nat.is_eq(y,10n)),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+v => after(n,env,1n+i,v))
  +in = fact(i,S.count(text),Th.grow(i,e,S.count(text),less(i,e,go),less(e,1n+S.count(text),inside)))
  +seen = Src.visited(o,S.view(text),S.word(i),Src.pair(l,c))
  +next = S.chain(seen,+v => S.seq(Src.plus(o,S.word(i)),G.execute(Src.loop(n),G.Bind{7n,Src.plus(o,S.word(i)),G.Bind{9n,v,env}},o)))
  %Equal.sym(Cmp,Z.compare(i,e),Nat.cmp(i,e),compared(i,e,inner(Z.weight(63n),i,e,go,fit),low(Z.weight(63n),e,fit))) :
    {S.choose(S.bit(Cmp.is_lt(_)),next,Src.pair(l,c)) == want : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,e),True{},go) : {S.choose(S.bit(_),next,Src.pair(l,c)) == want : S.Value}
  %Equal.sym(S.Value,Src.plus(o,S.word(i)),S.word(1n+i),counts(63n,i,room(Z.weight(63n),i,i,e,fact(i,2n+i,A.weaken(i,1n+i,R.self(i))),less(i,e,go),fit))) :
    {S.chain(seen,+v => S.seq(_,G.execute(Src.loop(n),G.Bind{7n,_,G.Bind{9n,v,env}},o))) == want : S.Value}
  %Equal.sym(S.Value,Src.plus(o,S.word(l)),S.word(1n+l),counts(63n,l,room(Z.weight(63n),l,i,e,pl,less(i,e,go),fit))) :
    {S.chain(S.choose(S.binary_with(S.Eq{},o,S.apply(~S.index,S.view(text),S.word(i)),S.Good{S.Word{10n}}),
      S.seq(_,S.apply(~S.pair,_,S.Good{S.Word{1n}})),S.seq(Src.plus(o,S.word(c)),S.apply(~S.pair,S.word(l),Src.plus(o,S.word(c))))),+v => after(n,env,1n+i,v)) == want : S.Value}
  %Equal.sym(S.Value,Src.plus(o,S.word(c)),S.word(1n+c),counts(63n,c,room(Z.weight(63n),c,i,e,pc,less(i,e,go),fit))) :
    {S.chain(S.choose(S.binary_with(S.Eq{},o,S.apply(~S.index,S.view(text),S.word(i)),S.Good{S.Word{10n}}),
      Src.pair(1n+l,1n),S.seq(_,S.apply(~S.pair,S.word(l),_))),+v => after(n,env,1n+i,v)) == want : S.Value}
  %Equal.sym(S.Value,S.fetch(text,i),S.within(Nat.is_lt(i,S.count(text)),S.word(y)),DA.fetched(text,i)) :
    {S.chain(S.choose(S.binary_with(S.Eq{},o,S.within(Nat.is_lt(i,S.count(text)),_),S.Good{S.Word{10n}}),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+v => after(n,env,1n+i,v)) == want : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.count(text)),True{},in) :
    {S.chain(S.choose(S.binary_with(S.Eq{},o,S.within(_,S.within(_,S.word(y))),S.Good{S.Word{10n}}),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+v => after(n,env,1n+i,v)) == want : S.Value}
  {==}

def moved_limit(+w: Nat,+i: Nat,+e: Nat,end: {i == e : Nat},+fit: Less(1n+e,w)) -> Less(1n+i,w):
  %Equal.sym(Nat,i,e,end) : Less(1n+_,w) fit

def reads(+n: Nat,+o: S.Policy,+env: G.Env,+record: S.Value,+text: List<&2,Nat>,+i: Nat,+e: Nat,+x: S.Value,
          +hr: Src.Reads(env,0n,record),+ht: {S.member(record,0n) == S.view(text) : S.Value},
          +hi: Src.Reads(env,7n,S.word(i)),+he: Src.Reads(env,8n,S.word(e)),+hx: Src.Reads(env,9n,x)) ->
  {G.execute(Src.loop(1n+n),env,o) == Src.turn(n,o,env,S.view(text),S.word(i),S.word(e),x) : S.Value}:
  +want = Src.turn(n,o,env,S.view(text),S.word(i),S.word(e),x)
  %Equal.sym(S.Value,G.execute(Src.loop(1n+n),env,o),
    Src.turn(n,o,env,S.member(G.lookup(env,0n),0n),G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)),Src.values(n,env,o)) : {_ == want : S.Value}
  %Equal.sym(S.Value,G.lookup(env,0n),record,hr) :
    {Src.turn(n,o,env,S.member(_,0n),G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)) == want : S.Value}
  %Equal.sym(S.Value,S.member(record,0n),S.view(text),ht) : {Src.turn(n,o,env,_,G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)) == want : S.Value}
  %Equal.sym(S.Value,G.lookup(env,7n),S.word(i),hi) : {Src.turn(n,o,env,S.view(text),_,G.lookup(env,8n),G.lookup(env,9n)) == want : S.Value}
  %Equal.sym(S.Value,G.lookup(env,8n),S.word(e),he) : {Src.turn(n,o,env,S.view(text),S.word(i),_,G.lookup(env,9n)) == want : S.Value}
  %Equal.sym(S.Value,G.lookup(env,9n),x,hx) : {Src.turn(n,o,env,S.view(text),S.word(i),S.word(e),_) == want : S.Value}
  {==}

# The rest of the loop, from any later cursor and counters. All of them
# stay variables, so that no sum is computed.
def Rest(+n: Nat,+j: Nat,+env: G.Env,+text: List<&2,Nat>,+i: Nat) -> Type:
  @+z: Nat -> @+a: Nat -> @+b: Nat -> @+eq: {1n+i == z : Nat} -> @+pa: Counter(a,z) -> @+pb: Counter(b,z) ->
    {after(n,env,z,Src.pair(a,b)) == counted(text,j,a,b,z) : S.Value}

def further(+j: Nat,+i: Nat,+e: Nat,+z: Nat,eq: {1n+i == z : Nat},+end: {1n+Nat.add(j,i) == e : Nat}) -> {Nat.add(j,z) == e : Nat}:
  %eq : {Nat.add(j,_) == e : Nat}
  Equal.trans(Nat,Nat.add(j,1n+i),1n+Nat.add(j,i),e,A.right_succ(j,i),end)

def step(+n: Nat,+j: Nat,+env: G.Env,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+go: Less(i,e),+inside: Less(e,1n+S.count(text)),
         +fit: Less(1n+e,Z.weight(63n)),+pl: Counter(l,i),+pc: Counter(c,i),line: Rest(n,j,env,text,i),on: Rest(n,j,env,text,i)) ->
  {Src.turn(n,S.Exact{},env,S.view(text),S.word(i),S.word(e),Src.pair(l,c)) == counted(text,1n+j,l,c,i) : S.Value}:
  +y = W.byte(text,i)
  +t = T.part(text,1n+i,j)
  +in = fact(i,S.count(text),Th.grow(i,e,S.count(text),less(i,e,go),less(e,1n+S.count(text),inside)))
  Equal.trans(S.Value,Src.turn(n,S.Exact{},env,S.view(text),S.word(i),S.word(e),Src.pair(l,c)),
    S.chain(S.choose(S.bit(Nat.is_eq(y,10n)),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+w => after(n,env,1n+i,w)),counted(text,1n+j,l,c,i),
    moved(n,env,text,l,c,i,e,go,inside,fit,pl,pc),
    %Equal.sym(List<&2,Nat>,T.part(text,i,1n+j),y <> t,opened(i,j,text,less(i,S.count(text),in))) :
      {S.chain(S.choose(S.bit(Nat.is_eq(y,10n)),Src.pair(1n+l,1n),Src.pair(l,1n+c)),+w => after(n,env,1n+i,w)) == Src.pair(T.line(_,l),T.column(_,c)) : S.Value}
    branches(Nat.is_eq(y,10n),n,env,1n+i,y,t,l,c,{==},line(1n+i,1n+l,1n,{==},pl,reset(i)),
      on(1n+i,l,1n+c,{==},fact(l,3n+i,A.weaken(l,2n+i,less(l,2n+i,pl))),pc)))

# Without overflow the captured loop counts the lines and columns of the
# bytes between its cursor and its limit.
def loops(d: Nat,+x: Nat,+env: G.Env,+record: S.Value,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+end: {Nat.add(d,i) == e : Nat},
          +hr: Src.Reads(env,0n,record),+ht: {S.member(record,0n) == S.view(text) : S.Value},
          +hi: Src.Reads(env,7n,S.word(i)),+he: Src.Reads(env,8n,S.word(e)),+hx: Src.Reads(env,9n,Src.pair(l,c)),
          +inside: Less(e,1n+S.count(text)),+fit: Less(1n+e,Z.weight(63n)),+pl: Counter(l,i),+pc: Counter(c,i)) ->
  {G.execute(Src.loop(1n+Nat.add(d,x)),env,S.Exact{}) == counted(text,d,l,c,i) : S.Value}:
  match d:
    case 0n:
      +o : S.Policy = S.Exact{}
      Equal.trans(S.Value,G.execute(Src.loop(1n+x),env,o),Src.turn(x,o,env,S.view(text),S.word(i),S.word(e),Src.pair(l,c)),Src.pair(l,c),
        reads(x,o,env,record,text,i,e,Src.pair(l,c),hr,ht,hi,he,hx),
        %end : {Src.turn(x,o,env,S.view(text),S.word(i),S.word(_),Src.pair(l,c)) == Src.pair(l,c) : S.Value}
        stopped(x,env,S.view(text),i,Src.pair(l,c),moved_limit(Z.weight(63n),i,e,end,fit)))
    case 1n+ +j:
      +o : S.Policy = S.Exact{}
      +n : Nat = 1n+Nat.add(j,x)
      +go = fact(i,e,%end : Z.Below(i,_) %A.swap(i,j) : Z.Below(i,1n+_) A.room(i,1n+i,j,R.self(i)))
      Equal.trans(S.Value,G.execute(Src.loop(1n+n),env,o),Src.turn(n,o,env,S.view(text),S.word(i),S.word(e),Src.pair(l,c)),counted(text,1n+j,l,c,i),
        reads(n,o,env,record,text,i,e,Src.pair(l,c),hr,ht,hi,he,hx),
        step(n,j,env,text,l,c,i,e,go,inside,fit,pl,pc,
          +z => +a => +b => +eq => +pa => +pb => loops(j,x,G.Bind{7n,S.word(z),G.Bind{9n,Src.pair(a,b),env}},record,text,a,b,z,e,further(j,i,e,z,eq,end),
            hr,ht,{==},he,{==},inside,fit,pa,pb),
          +z => +a => +b => +eq => +pa => +pb => loops(j,x,G.Bind{7n,S.word(z),G.Bind{9n,Src.pair(a,b),env}},record,text,a,b,z,e,further(j,i,e,z,eq,end),
            hr,ht,{==},he,{==},inside,fit,pa,pb)))
