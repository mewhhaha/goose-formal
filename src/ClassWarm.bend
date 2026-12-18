import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U
import ./ScheduleOrder.bend as O
import ./ClassWrite.bend as W
import ./ClassSound.bend as Y

# A successful nonnegative query leaves its answer in the cache.
# This property does not assume the initial cache was truthful.
def guard(ys: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))

def Kept(+i: Nat, +neg: Bool, +c: D.Class, +ys: List<&2,List<&2,Nat>>) -> Type:
  match neg:
    case True{}: {c == D.Class0{} : D.Class}
    case False{}: {guard(ys,i) == True{} : Bool} & {D.lookup(ys,i) == Some{c} : Maybe<&2,D.Class>}

def Posted(+i: Nat, +neg: Bool, r: D.Reply) -> Type:
  match r:
    case D.Failed{}: Unit
    case D.Sized{c,ys}: Kept(i,neg,c,ys)

def changed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +c: D.Class, +inside: Bool,
            +test: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}, key: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  Posted(i,False{},Bool.pick(D.Reply,inside,D.Sized{c,D.changed(ys,i,c)},D.Failed{})):
  match inside:
    case False{}: Unit{}
    case True{}:
      +zs = D.changed(ys,i,c)
      length = A.read(A.Write{i,c},xs,ys,zs,c,F.Count{},{==},{==})
      bound : {Nat.is_lt(i,S.rows(zs)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(zs),S.rows(ys),length) : {Nat.is_lt(i,_) == True{} : Bool} test
      (O.both(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},i),bound,key),W.read(ys,i,c,test))

def write(+xs: List<&2,List<&2,Nat>>, +i: Nat, r: D.Reply, key: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  Posted(i,False{},D.write(i,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}: changed(xs,ys,i,c,Nat.is_lt(i,S.rows(ys)),{==},key)

def select(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +hit: Maybe<&2,D.Class>, r: D.Reply,
           test: {D.lookup(ys,i) == hit : Maybe<&2,D.Class>}, ok: {guard(ys,i) == True{} : Bool}) ->
  Posted(i,False{},D.select(hit,ys,i,r)):
  match hit:
    case Some{c}: (ok,test)
    case None{}: write(xs,i,r,U.right(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i),ok))

def query(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +neg: Bool, +ok: Bool, r: D.Reply,
          test: {guard(ys,i) == ok : Bool}) ->
  Posted(i,neg,Bool.pick(D.Reply,neg,D.Sized{D.Class0{},ys},
    Bool.pick(D.Reply,ok,D.select(D.lookup(ys,i),ys,i,r),D.Failed{}))):
  match neg ok:
    case True{} _: {==}
    case False{} False{}: Unit{}
    case False{} True{}: select(xs,ys,i,D.lookup(ys,i),r,{==},test)

def miss(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> D.Reply:
  +fields = S.passes(1n+S.rows(xs),S.schedule(S.rows(ys),1n+S.rows(xs)))
  D.path(fields,S.Exact{},xs,ys,i,D.choose(xs,S.row_at(ys,i)))

def post(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  Posted(i,Cmp.is_lt(Z.compare(i,0n)),Y.call(xs,ys,i)):
  query(xs,ys,i,Cmp.is_lt(Z.compare(i,0n)),guard(ys,i),miss(xs,ys,i),{==})
