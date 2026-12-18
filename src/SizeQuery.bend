import Base
import ./BINDINGS.bend as N
import ./SizeRoot.bend as R
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./SizeStart.bend as A
import ./SizeDecision.bend as C
import ./SizeMemo.bend as H
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z

def encode(hit: Maybe<&2,D.Class>) -> S.Value:
  match hit:
    case None{}: S.word(0n)
    case Some{c}: S.word(1n+D.size(c))

def unpack(+miss: Bool,+low: Bool,+high: Bool) ->
  {S.choose(S.bit(miss),S.word(0n),S.word(B.push(low,B.push(high,0n)))) ==
   encode(D.cached(miss,low,high)) : S.Value}:
  match miss low high:
    case True{} _ _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}

def read(+ys: List<&2,List<&2,Nat>>, +i: Nat,+ok: Bool,+fits: Bool) ->
  {A.read(ys,i,ok,S.within(fits,S.word(B.low(32n,i)))) ==
    S.within(Bool.and(ok,fits),encode(D.lookup(ys,i))) : S.Value}:
  match ok fits:
    case True{} True{}:
      +old = M.bits(ys,i)
      unpack(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))
    case True{} False{}: {==}
    case False{} _: {==}

def cast(+p: S.Policy,+i: Nat) ->
  {S.cast32(p,S.word(i)) == S.within(D.valid_key(p,i),S.word(B.low(32n,i))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def result(+checks: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
           +i: Nat,neg: Bool,ok: Bool,fits: Bool,h: Maybe<&2,D.Class>) -> S.Value:
  kind = D.choose(xs,S.row_at(ys,i))
  choice = D.select(h,ys,i,D.route(checks,s,p,xs,ys,i,kind))
  D.value(xs,Bool.pick(D.Reply,neg,D.Sized{D.Class0{},ys},
    Bool.pick(D.Reply,Bool.and(ok,fits),choice,D.Failed{})))

def miss(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +i: Nat,+e: G.Env,ih: P.Fields(s,p,xs),
         sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         width: {D.valid_key(p,i) == True{} : Bool}) ->
  {A.begin(P.code(s),p,xs,ys,i,P.environment(xs,ys,i,e),False{},True{},S.word(0n)) ==
    result(False{},s,p,xs,ys,i,False{},True{},True{},None{}) : S.Value}:
  +base = A.base(P.environment(xs,ys,i,e),S.word(0n),S.word(i))
  +reply = D.path(s,p,xs,ys,i,D.choose(xs,S.row_at(ys,i)))
  +computed = A.compute(N.root(),P.code(s),p,xs,ys,i,base,S.word(i))
  %Equal.sym(S.Value,computed,D.value(xs,reply),C.classify(False{},N.root(),P.code(s),s,p,xs,ys,i,base,ih,
    +r => nonnegative => R.promote_class(p,xs,i,r,nonnegative),{==},sign,inside)) :
    {H.save(p,i,_) == D.value(xs,D.write(i,reply)) : S.Value}
  H.commit(p,xs,i,reply,width)

def apply(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +i: Nat,+e: G.Env,+neg: Bool,+ok: Bool,+fits: Bool,+h: Maybe<&2,D.Class>,ih: P.Fields(s,p,xs),
          sign: {Cmp.is_lt(Z.compare(i,0n)) == neg : Bool},
          inside: {Nat.is_lt(i,S.rows(ys)) == ok : Bool},
          width: {D.valid_key(p,i) == fits : Bool}) ->
  {A.begin(P.code(s),p,xs,ys,i,P.environment(xs,ys,i,e),neg,ok,S.within(Bool.and(ok,fits),encode(h))) ==
    result(False{},s,p,xs,ys,i,neg,ok,fits,h) : S.Value}:
  match neg ok fits h:
    case True{} _ _ _: {==}
    case False{} False{} _ _: {==}
    case False{} True{} False{} _: {==}
    case False{} True{} True{} None{}: miss(s,p,xs,ys,i,e,ih,sign,inside,width)
    case False{} True{} True{} Some{D.Class0{}}: {==}
    case False{} True{} True{} Some{D.Class1{}}: {==}
    case False{} True{} True{} Some{D.Class2{}}: {==}

def simulate(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,ih: P.Fields(s,p,xs)) ->
  P.Query(S.Query{s},p,xs):
  +ys => +i => +e =>
    +env = P.environment(xs,ys,i,e)
    +fields = P.code(s)
    +neg = Cmp.is_lt(Z.compare(i,0n))
    +ok = Nat.is_lt(i,S.rows(ys))
    +fits = D.valid_key(p,i)
    +tag = S.cast32(p,S.word(i))
    +raw = S.within(fits,S.word(B.low(32n,i)))
    +hit = D.lookup(ys,i)
    +want = result(False{},s,p,xs,ys,i,neg,ok,fits,hit)
    %Equal.sym(S.Value,G.execute(G.Block{N.region(fields)},env,p),
      A.begin(fields,p,xs,ys,i,env,neg,ok,A.read(ys,i,ok,tag)),A.split(fields,p,xs,ys,i,e)) :
      {_ == want : S.Value}
    %Equal.sym(S.Value,tag,raw,cast(p,i)) :
      {A.begin(fields,p,xs,ys,i,env,neg,ok,A.read(ys,i,ok,_)) == want : S.Value}
    %Equal.sym(S.Value,A.read(ys,i,ok,raw),S.within(Bool.and(ok,fits),encode(hit)),read(ys,i,ok,fits)) :
      {A.begin(fields,p,xs,ys,i,env,neg,ok,_) == want : S.Value}
    apply(s,p,xs,ys,i,e,neg,ok,fits,hit,ih,{==},{==},{==})
