import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./ListLinks.bend as L
import ./MemoRows.bend as M
import ./MemoInsert.bend as I
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./TwoBits.bend as U
import ./Semantics.bend as S
import ./Goose.bend as G

def store(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
          ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {M.write(P.input(xs,ys),i,k,S.word(v)) == P.input(xs,S.replaced(ys,i,k,v)) : S.Value}:
  %L.allowed(ys,i,k,v,ok) :
    {S.update(S.set_row(ys,i,k,v),P.input(xs,ys),5n) == S.update(_,P.input(xs,ys),5n) : S.Value}
  {==}

def reset(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, tag: S.Value) -> S.Value:
  S.chain(M.write(P.input(xs,ys),i,24n,tag),+p => M.write(p,i,25n,S.word(0n)))

def clear(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+tag: Nat,
          +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {reset(xs,ys,i,S.word(tag)) == P.input(xs,M.reset(ys,i,tag)) : S.Value}:
  +zs = S.replaced(ys,i,24n,tag)
  %Equal.sym(S.Value,M.write(P.input(xs,ys),i,24n,S.word(tag)),P.input(xs,zs),store(xs,ys,i,24n,tag,ok)) :
    {S.chain(_,+p => M.write(p,i,25n,S.word(0n))) == P.input(xs,M.reset(ys,i,tag)) : S.Value}
  store(xs,zs,i,25n,0n,(%Equal.sym(Nat,S.rows(zs),S.rows(ys),M.length(ys,i,24n,tag)) :
    {Nat.is_lt(i,_) == True{} : Bool} ok))

def prepare(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+tag: S.Value,inside: Bool) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(M.tag(ys,i))),tag),
    reset(xs,ys,i,tag),P.input(xs,ys))

def branch(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>,
           +miss: Bool,+r: S.Value,ok: {r == P.input(xs,zs) : S.Value}) ->
  {S.choose(S.bit(miss),r,P.input(xs,ys)) ==
   P.input(xs,Bool.pick(List<&2,List<&2,Nat>>,miss,zs,ys)) : S.Value}:
  match miss:
    case True{}: ok
    case False{}: {==}

def insert(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+k: Nat,+v: Nat,
           +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {I.assign(P.input(xs,ys),i,k,v) == P.input(xs,I.replace(ys,i,k,v)) : S.Value}:
  +bits = M.bits(ys,i)
  +value = B.value(U.raw(32n,B.low(5n,k),bits,v))
  %U.faithful(32n,B.low(5n,k),bits,v) :
    {I.assign(P.input(xs,ys),i,k,v) == P.input(xs,S.replaced(ys,i,25n,B.value(_))) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},ok) :
    {M.write(P.input(xs,ys),i,25n,I.calculate(S.within(_,S.word(bits)),k,v)) ==
     P.input(xs,S.replaced(ys,i,25n,value)) : S.Value}
  store(xs,ys,i,25n,value,ok)

def written(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+tag: Nat,+k: Nat,+v: Nat,
            +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {I.after(prepare(xs,ys,i,S.word(tag),True{}),i,k,v) ==
    P.input(xs,I.replace(M.clean(ys,i,tag),i,k,v)) : S.Value}:
  +zs = M.clean(ys,i,tag)
  %Equal.sym(S.Value,prepare(xs,ys,i,S.word(tag),True{}),P.input(xs,zs),
    branch(xs,ys,M.reset(ys,i,tag),Nat.is_ne(M.tag(ys,i),tag),reset(xs,ys,i,S.word(tag)),clear(xs,ys,i,tag,ok))) :
    {I.after(_,i,k,v) == P.input(xs,I.replace(zs,i,k,v)) : S.Value}
  insert(xs,zs,i,k,v,(%Equal.sym(Nat,S.rows(zs),S.rows(ys),I.size(ys,i,tag)) :
    {Nat.is_lt(i,_) == True{} : Bool} ok))

def encode(+p: S.Policy,c: S.Value) -> S.Value:
  S.convert_unsigned(True{},p,32n,S.calculate(S.Plus{},False{},p,c,S.word(1n)))

def call(+p: S.Policy,+r: S.Value,+i: Nat,+v: S.Value) -> S.Value:
  S.seq(r,S.seq(v,G.execute(N.setter(),G.Bind{N.set_value(),v,G.Bind{N.set_shift(),S.word(0n),
    G.Bind{N.set_id(),S.word(i),G.Bind{N.set_owner(),r,G.EmptyEnv{}}}}},p)))

def save(+p: S.Policy,+i: Nat,result: S.Value) -> S.Value:
  S.chain(result,+pair =>
    S.bind(S.second(pair),+r => S.bind(S.first(pair),+c =>
      S.chain(call(p,r,i,encode(p,c)),+after => S.apply(~S.pair,c,after)))))

def plus(+p: S.Policy,+c: D.Class) ->
  {encode(p,S.word(D.size(c))) == S.word(1n+D.size(c)) : S.Value}:
  match p c:
    case S.Exact{} D.Class0{}: {==}
    case S.Exact{} D.Class1{}: {==}
    case S.Exact{} D.Class2{}: {==}
    case S.Modulo{m} D.Class0{}: {==}
    case S.Modulo{m} D.Class1{}: {==}
    case S.Modulo{m} D.Class2{}: {==}

def expand(+p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+v: Nat) ->
  {call(p,P.input(xs,ys),i,S.word(v)) ==
    I.after(prepare(xs,ys,i,S.cast32(p,S.word(i)),Nat.is_lt(i,S.rows(ys))),i,0n,v) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def fits(+p: S.Policy,+i: Nat,ok: {D.valid_key(p,i) == True{} : Bool}) ->
  {S.cast32(p,S.word(i)) == S.word(B.low(32n,i)) : S.Value}:
  match p:
    case S.Exact{}:
      %Equal.sym(Bool,D.valid_key(S.Exact{},i),True{},ok) :
        {S.within(_,S.word(B.low(32n,i))) == S.word(B.low(32n,i)) : S.Value}
      {==}
    case S.Modulo{m}: {==}

def finish(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+c: D.Class,+inside: Bool,
           ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {S.chain(I.after(prepare(xs,ys,i,S.word(B.low(32n,i)),inside),i,0n,1n+D.size(c)),
     +after => S.apply(~S.pair,S.word(D.size(c)),after)) ==
   D.value(xs,Bool.pick(D.Reply,inside,D.Sized{c,D.changed(ys,i,c)},D.Failed{})) : S.Value}:
  match inside:
    case True{}:
      +v : Nat = 1n+D.size(c)
      +tag = B.low(32n,i)
      +zs = D.changed(ys,i,c)
      %Equal.sym(S.Value,I.after(prepare(xs,ys,i,S.word(tag),True{}),i,0n,v),P.input(xs,zs),
        written(xs,ys,i,tag,0n,v,ok)) :
        {S.chain(_,+after => S.apply(~S.pair,S.word(D.size(c)),after)) == D.value(xs,D.Sized{c,zs}) : S.Value}
      {==}
    case False{}: {==}

def commit(+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +i: Nat,+reply: D.Reply,
           ok: {D.valid_key(p,i) == True{} : Bool}) ->
  {save(p,i,D.value(xs,reply)) == D.value(xs,D.write(i,reply)) : S.Value}:
  match reply:
    case D.Failed{}: {==}
    case D.Sized{+c,+ys}:
      +r = P.input(xs,ys)
      +target = D.value(xs,D.write(i,D.Sized{c,ys}))
      +a = S.word(D.size(c))
      +v : Nat = 1n+D.size(c)
      +inside = Nat.is_lt(i,S.rows(ys))
      +tag = S.cast32(p,S.word(i))
      %Equal.sym(S.Value,encode(p,a),S.word(v),plus(p,c)) :
        {S.chain(call(p,r,i,_),+after => S.apply(~S.pair,a,after)) == target : S.Value}
      %Equal.sym(S.Value,call(p,r,i,S.word(v)),I.after(prepare(xs,ys,i,tag,inside),i,0n,v),expand(p,xs,ys,i,v)) :
        {S.chain(_,+after => S.apply(~S.pair,a,after)) == target : S.Value}
      %Equal.sym(S.Value,tag,S.word(B.low(32n,i)),fits(p,i,ok)) :
        {S.chain(I.after(prepare(xs,ys,i,_,inside),i,0n,v),+after => S.apply(~S.pair,a,after)) == target : S.Value}
      finish(xs,ys,i,c,inside,{==})
