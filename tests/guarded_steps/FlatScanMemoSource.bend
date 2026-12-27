import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as L
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

# Match the code at bits 6..7. The caller treats code 3 as false.
def cache(+ys: K.Rows(),+i: Nat) -> Maybe<&2,D.Class>:
  +old = B.high(6n,L.bits(ys,i))
  D.cached(Nat.is_ne(L.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))

def result(xs: K.Rows(),ys: K.Rows(),v: D.Class) -> S.Value:
  X.value(xs,X.Flagged{Nat.is_eq(D.size(v),1n),ys})

# On a tag mismatch or a zero code, continue with the actual miss
# expression. Both front ends bind zero to the memo result first.
def answer(xs: K.Rows(),ys: K.Rows(),code: Maybe<&2,D.Class>,miss: S.Value) -> S.Value:
  match code:
    case None{}: miss
    case Some{v}: result(xs,ys,v)

def choice(+xs: K.Rows(),+ys: K.Rows(),+code: Maybe<&2,D.Class>,+miss: X.Reply) ->
  {X.value(xs,X.select(ys,code,miss)) == answer(xs,ys,code,X.value(xs,miss)) : S.Value}:
  match code:
    case None{}: {==}
    case Some{_}: {==}

def gate(+check: K.Mode,+ys: K.Rows(),+i: Nat,miss: X.Reply) -> X.Reply:
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check),i))
  Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,valid,X.select(ys,cache(ys,i),miss),X.Failed{}))

def select(+check: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: Maybe<&2,D.Class>,+miss: X.Reply,
           valid: {X.outside(i,ys) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           fits: {D.valid_key(K.policy(check),i) == True{} : Bool},stored: {cache(ys,i) == v : Maybe<&2,D.Class>}) ->
  {X.value(xs,gate(check,ys,i,miss)) == answer(xs,ys,v,X.value(xs,miss)) : S.Value}:
  +h = cache(ys,i)
  +a = Nat.is_lt(i,S.rows(ys))
  +b = D.valid_key(K.policy(check),i)
  +r = X.select(ys,h,miss)
  +goal = answer(xs,ys,v,X.value(xs,miss))
  %Equal.sym(Bool,X.outside(i,ys),False{},valid) :
    {X.value(xs,Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(a,b),r,X.Failed{}))) == goal : S.Value}
  %Equal.sym(Bool,a,True{},inside) : {X.value(xs,Bool.pick(X.Reply,Bool.and(_,b),r,X.Failed{})) == goal : S.Value}
  %Equal.sym(Bool,b,True{},fits) : {X.value(xs,Bool.pick(X.Reply,_,r,X.Failed{})) == goal : S.Value}
  %Equal.sym(Maybe<&2,D.Class>,h,v,stored) : {X.value(xs,X.select(ys,_,miss)) == goal : S.Value}
  choice(xs,ys,v,miss)

def rule(+check: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: Maybe<&2,D.Class>,
         valid: {X.outside(i,ys) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         fits: {D.valid_key(K.policy(check),i) == True{} : Bool},stored: {cache(ys,i) == v : Maybe<&2,D.Class>}) ->
  {X.value(xs,Z.run(check,xs,ys,i)) == answer(xs,ys,v,X.value(xs,Z.miss(check,xs,ys,i))) : S.Value}:
  select(check,xs,ys,i,v,Z.miss(check,xs,ys,i),valid,inside,fits,stored)

def get(+ys: K.Rows(),+i: Nat,+inside: Bool,tag: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(L.tag(ys,i))),tag),S.word(0n),
    S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,S.within(inside,S.word(L.bits(ys,i))),S.word(6n)),S.word(3n)))

def encode(h: Maybe<&2,D.Class>) -> S.Value:
  match h:
    case None{}: S.word(0n)
    case Some{c}: S.word(1n+D.size(c))

def unpack(+miss: Bool,+low: Bool,+high: Bool) ->
  {S.choose(S.bit(miss),S.word(0n),S.word(B.push(low,B.push(high,0n)))) == encode(D.cached(miss,low,high)) : S.Value}:
  match miss low high:
    case True{} _ _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}

def cast(+p: S.Policy,+i: Nat) ->
  {S.cast32(p,S.word(i)) == S.within(D.valid_key(p,i),S.word(B.low(32n,i))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def getter(+p: S.Policy,+ys: K.Rows(),+i: Nat,+v: Maybe<&2,D.Class>,
          inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          fits: {D.valid_key(p,i) == True{} : Bool},stored: {cache(ys,i) == v : Maybe<&2,D.Class>}) ->
  {get(ys,i,Nat.is_lt(i,S.rows(ys)),S.cast32(p,S.word(i))) == encode(v) : S.Value}:
  +word = S.word(B.low(32n,i))
  +old = B.high(6n,L.bits(ys,i))
  +goal = encode(v)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) : {get(ys,i,_,S.cast32(p,S.word(i))) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(p,S.word(i)),S.within(D.valid_key(p,i),word),cast(p,i)) : {get(ys,i,True{},_) == goal : S.Value}
  %Equal.sym(Bool,D.valid_key(p,i),True{},fits) : {get(ys,i,True{},S.within(_,word)) == goal : S.Value}
  %stored : {get(ys,i,True{},word) == encode(_) : S.Value}
  unpack(Nat.is_ne(L.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))

def decide(+r: S.Value,h: S.Value,miss: @+v: S.Value -> S.Value) -> S.Value:
  S.bind(h,+tag => S.choose(S.binary(S.Ne{},S.Exact{},tag,S.word(0n)),
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},tag,S.word(2n)),r),miss(tag)))

def encoded(+xs: K.Rows(),+ys: K.Rows(),+v: Maybe<&2,D.Class>,miss: @+value: S.Value -> S.Value) ->
  {decide(E.record(xs,ys),encode(v),miss) == answer(xs,ys,v,miss(S.word(0n))) : S.Value}:
  match v:
    case None{}: {==}
    case Some{D.Class0{}}: {==}
    case Some{D.Class1{}}: {==}
    case Some{D.Class2{}}: {==}

def accept(+xs: K.Rows(),+ys: K.Rows(),+v: Maybe<&2,D.Class>,+h: S.Value,miss: @+value: S.Value -> S.Value,
           ok: {h == encode(v) : S.Value}) ->
  {decide(E.record(xs,ys),h,miss) == answer(xs,ys,v,miss(S.word(0n))) : S.Value}:
  %Equal.sym(S.Value,h,encode(v),ok) : {decide(E.record(xs,ys),_,miss) == answer(xs,ys,v,miss(S.word(0n))) : S.Value}
  encoded(xs,ys,v,miss)

# Eliminate the failed bounds branch before substituting the model.
def available(+out: Bool,+v: S.Value,+yes: S.Value,+no: S.Value,+expected: S.Value,
              valid: {out == False{} : Bool},entry: {v == Bool.pick(S.Value,out,yes,no) : S.Value},
              next: {no == expected : S.Value}) ->
  {v == expected : S.Value}:
  %Equal.sym(S.Value,v,Bool.pick(S.Value,out,yes,no),entry) : {_ == expected : S.Value}
  %Equal.sym(Bool,out,False{},valid) : {Bool.pick(S.Value,_,yes,no) == expected : S.Value}
  next

def model(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+v: Maybe<&2,D.Class>,
          valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
          inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
          fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
          stored: {cache(ys,S.bits64(id)) == v : Maybe<&2,D.Class>}) ->
  {M.run(xs,ys,id) == answer(xs,ys,v,E.miss(E.record(xs,ys),S.word64(id))) : S.Value}:
  +r = E.record(xs,ys)
  +i = S.bits64(id)
  +goal = answer(xs,ys,v,E.miss(r,S.word(i)))
  available(X.outside(i,ys),M.run(xs,ys,id),E.rejected(xs,ys),E.read(r,S.word(i)),goal,
    valid,E.model_entry(xs,ys,id),accept(xs,ys,v,M.callee0(r,S.word(i),S.word(6n)),+h => E.miss(r,S.word(i)),
      getter(S.Exact{},ys,i,v,inside,fits,stored)))

def rest(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,_,G.If{_,_,tail}}: tail
    case _: G.Abort{}

def frame(tail: G.Expr) -> G.Expr:
  G.Let{5n,G.Call{1n,G.Let{2n,G.Name{0n},G.Let{3n,G.Name{1n},G.Let{4n,G.Integer{6n},C.body1()}}}},
    G.If{G.Binary{S.Ne{},G.Name{5n},G.Integer{0n}},
      G.Block{G.Return{G.Pair{G.Binary{S.Eq{},G.Name{5n},G.Integer{2n}},G.Name{0n}}}},tail}}

def run(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,+tail: G.Expr,+v: Maybe<&2,D.Class>,
        ok: {get(ys,S.bits64(id),Nat.is_lt(S.bits64(id),S.rows(ys)),S.cast32(p,S.word64(id))) == encode(v) : S.Value}) ->
  {G.execute(frame(tail),C.inputs(xs,ys,id),p) == answer(xs,ys,v,G.execute(tail,G.Bind{5n,S.word(0n),C.inputs(xs,ys,id)},p)) : S.Value}:
  match p:
    case S.Exact{}:
      +env = C.inputs(xs,ys,id)
      +i = S.bits64(id)
      +b = Nat.is_lt(i,S.rows(ys))
      accept(xs,ys,v,get(ys,i,b,S.cast32(S.Exact{},S.word(i))),
        +h => G.execute(tail,G.Bind{5n,h,env},S.Exact{}),ok)
    case S.Modulo{+m}:
      +env = C.inputs(xs,ys,id)
      +i = S.bits64(id)
      +b = Nat.is_lt(i,S.rows(ys))
      accept(xs,ys,v,get(ys,i,b,S.cast32(S.Modulo{m},S.word(i))),
        +h => G.execute(tail,G.Bind{5n,h,env},S.Modulo{m}),ok)

def prepare(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {E.rest(G.prepare(C.tree(),C.inputs(xs,ys,id))) ==
    frame(rest(E.rest(G.prepare(C.tree(),C.inputs(xs,ys,id))))) : G.Expr}:
  {==}

# Pass the expression explicitly, keeping the miss continuation
# suspended even when the caller provides the complete capture.
def miss(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,p: S.Policy,text: G.Expr) -> S.Value:
  +env = C.inputs(xs,ys,id)
  +tail = rest(E.rest(G.prepare(text,env)))
  G.execute(tail,G.Bind{5n,S.word(0n),env},p)

def dispatch(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,+v: Maybe<&2,D.Class>,+text: G.Expr,
             entry: {G.eval(text,C.inputs(xs,ys,id),p) == Bool.pick(S.Value,X.outside(S.bits64(id),ys),
                      E.rejected(xs,ys),E.source(xs,ys,id,p,text)) : S.Value},
             memo: {E.rest(G.prepare(text,C.inputs(xs,ys,id))) ==
                    frame(rest(E.rest(G.prepare(text,C.inputs(xs,ys,id))))) : G.Expr},
             valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             ok: {get(ys,S.bits64(id),Nat.is_lt(S.bits64(id),S.rows(ys)),S.cast32(p,S.word64(id))) == encode(v) : S.Value}) ->
  {G.eval(text,C.inputs(xs,ys,id),p) == answer(xs,ys,v,miss(xs,ys,id,p,text)) : S.Value}:
  +guard = X.outside(S.bits64(id),ys)
  +done = E.rejected(xs,ys)
  +test = E.source(xs,ys,id,p,text)
  +goal = answer(xs,ys,v,miss(xs,ys,id,p,text))
  +env = C.inputs(xs,ys,id)
  %Equal.sym(S.Value,G.eval(text,env,p),Bool.pick(S.Value,guard,done,test),entry) : {_ == goal : S.Value}
  %Equal.sym(Bool,guard,False{},valid) : {Bool.pick(S.Value,_,done,test) == goal : S.Value}
  +body = E.rest(G.prepare(text,env))
  %Equal.sym(G.Expr,body,frame(rest(body)),memo) : {G.execute(_,env,p) == goal : S.Value}
  run(xs,ys,id,p,rest(body),v,ok)

def captured(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,+v: Maybe<&2,D.Class>,
             valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             fits: {D.valid_key(p,S.bits64(id)) == True{} : Bool},
             stored: {cache(ys,S.bits64(id)) == v : Maybe<&2,D.Class>}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) == answer(xs,ys,v,miss(xs,ys,id,p,C.tree())) : S.Value}:
  dispatch(xs,ys,id,p,v,C.tree(),E.source_entry(xs,ys,id,p),prepare(xs,ys,id),valid,
    getter(p,ys,S.bits64(id),v,inside,fits,stored))
