import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Token.bend as T
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./SizeSafety.bend as V
import ./SizeGraph.bend as A
import ./SizeSource.bend as L

def contract(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(A.allowed(xs,ys,S.bits64(i))) : S.Value}:
  {==}

def Allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: Allowed(xs,ys,id)) ->
  {A.allowed(xs,ys,S.bits64(id)) == True{} : Bool}:
  +b = A.allowed(xs,ys,S.bits64(id))
  T.enabled(True{},b,T.yes(S.bit(b),(%contract(xs,ys,id) : {_ == S.bit(True{}) : S.Value} ok)))

def Output(+xs: List<&2,List<&2,Nat>>,+v: S.Value) -> Type:
  (&c:D.Class -> (&zs:List<&2,List<&2,Nat>> ->
    {v == S.Good{S.Pair{S.Word{D.size(c)},D.record(xs,zs)}} : S.Value}))

def observe(+xs: List<&2,List<&2,Nat>>,+v: S.Value,+r: D.Reply,ok: U.Good(r),
            same: {v == D.value(xs,r) : S.Value}) -> Output(xs,v):
  match r:
    case D.Failed{}: match ok:
    case D.Sized{+c,+zs}: (c,zs,same)

def success(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: Allowed(xs,ys,id)) ->
  Output(xs,M.run(xs,ys,id)):
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +k : D.Cursor = D.At{S.bits64(id)}
  +r = U.answer(s,xs,ys,k,D.Class0{})
  observe(xs,M.run(xs,ys,id),r,V.total(s,xs)(ys,k,D.Class0{},checked(xs,ys,id,ok)),L.exact(xs,ys,id))

def answer(+xs: List<&2,List<&2,Nat>>,+v: S.Value,proof: Output(xs,v)) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (+c,+zs,same) = proof
  (S.Pair{S.Word{D.size(c)},D.record(xs,zs)},same)

def reuse(+ys: List<&2,List<&2,Nat>>,+i: Nat,+c: D.Class,+miss: D.Reply,
          sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
          valid: {Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)) == True{} : Bool},
          hit: {D.lookup(ys,i) == Some{c} : Maybe<&2,D.Class>}) ->
  {Bool.pick(D.Reply,Cmp.is_lt(Z.compare(i,0n)),D.Sized{D.Class0{},ys},
    Bool.pick(D.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),
      D.select(D.lookup(ys,i),ys,i,miss),D.Failed{})) == D.Sized{c,ys} : D.Reply}:
  +r = D.select(D.lookup(ys,i),ys,i,miss)
  +ok = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),False{},sign) :
    {Bool.pick(D.Reply,_,D.Sized{D.Class0{},ys},Bool.pick(D.Reply,ok,r,D.Failed{})) == D.Sized{c,ys} : D.Reply}
  %Equal.sym(Bool,ok,True{},valid) :
    {Bool.pick(D.Reply,_,r,D.Failed{}) == D.Sized{c,ys} : D.Reply}
  %Equal.sym(Maybe<&2,D.Class>,D.lookup(ys,i),Some{c},hit) :
    {D.select(_,ys,i,miss) == D.Sized{c,ys} : D.Reply}
  {==}

def cached(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+c: D.Class,
           sign: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool},
           valid: {Bool.and(Nat.is_lt(S.bits64(id),S.rows(ys)),D.valid_key(S.Exact{},S.bits64(id))) == True{} : Bool},
           hit: {D.lookup(ys,S.bits64(id)) == Some{c} : Maybe<&2,D.Class>}) ->
  {M.run(xs,ys,id) == D.value(xs,D.Sized{c,ys}) : S.Value}:
  +i = S.bits64(id)
  +fields = S.passes(1n+S.rows(xs),S.schedule(S.rows(ys),1n+S.rows(xs)))
  +miss = D.decide(xs,ys,i,D.choose(xs,S.row_at(ys,i)),+j => +a => U.answer(fields,xs,ys,j,a))
  +target = D.value(xs,D.Sized{c,ys})
  %Equal.sym(S.Value,M.run(xs,ys,id),D.result(S.Exact{},xs,ys,i),L.exact(xs,ys,id)) :
    {_ == target : S.Value}
  %reuse(ys,i,c,miss,sign,valid,hit) :
    {D.result(S.Exact{},xs,ys,i) == D.value(xs,_) : S.Value}
  {==}
