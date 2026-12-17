import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Chains.bend as Ch
import ./Contracts.bend as K
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LinearDecision.bend as D
import ./LinearSource.bend as P
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z

def Pass(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{True{}}}: Unit
    case _: Empty

def Total(storage: Bool,+v: S.Value) -> Type:
  match storage:
    case True{}: (&b:Bool -> {S.predicate(v) == Some{b} : Maybe<&2,Bool>})
    case False{}: (&a:S.Atom -> {v == S.Good{a} : S.Value})

def other(storage: Bool,+b: Bool) -> Total(storage,D.other(storage,b)):
  match storage:
    case True{}: (b,{==})
    case False{}: (S.Limit{True{},0n},{==})

def valid(negative: Bool,inside: Bool) -> S.Value:
  S.choose(S.bit(negative),S.bit(True{}),S.bit(inside))

def variable(+storage: Bool,neg: Bool,inside: Bool,+i: Nat,linear: Bool,
             ok: Pass(valid(neg,inside))) ->
    Total(storage,D.check(storage,neg,inside,i,linear)):
  match storage neg inside linear:
    case True{} True{} _ _: other(True{},True{})
    case False{} True{} _ _: other(False{},True{})
    case _ False{} False{} _: match ok:
    case True{} False{} True{} True{}: (False{},{==})
    case True{} False{} True{} False{}: (True{},{==})
    case False{} False{} True{} True{}: (S.Word{i},{==})
    case False{} False{} True{} False{}: other(False{},False{})

def check(+v: S.Value,size: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),
    S.binary(S.Lt{},S.Exact{},v,S.word(size)))

def lookup(negative: Bool,past: Bool,inside: Bool,v: Nat,size: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},valid(negative,past),check(S.within(inside,S.word(v)),size))

def found(+storage: Bool,negative: Bool,past: Bool,inside: Bool,+ys: List<&2,List<&2,Nat>>,+v: Nat,
          ok: Pass(lookup(negative,past,inside,v,S.rows(ys)))) ->
    Total(storage,D.lookup(storage,negative,past,inside,D.entry(storage,ys,v))):
  match negative past inside:
    case True{} _ _: other(storage,True{})
    case False{} True{} _: other(storage,True{})
    case False{} False{} False{}: match ok:
    case False{} False{} True{}:
      variable(storage,Cmp.is_lt(Z.compare(v,0n)),Nat.is_lt(v,S.rows(ys)),v,
        Bool.not(Nat.is_eq(S.cell(S.row_at(ys,v),14n),0n)),ok)

def symbol(+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+v: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),S.binary(S.SignedGe{},S.Exact{},v,S.word(S.rows(zs)))),
    check(P.column(zs,v,0n),S.rows(ys)))

def terminal(negative: Bool,+inside: Bool,kind: Nat,id: Nat,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.choose(S.bit(negative),S.bit(True{}),
    S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(17n))),
    symbol(ys,zs,S.widen32(S.within(inside,S.word(id)))))

def resolve(+storage: Bool,active: Bool,place: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+id: Nat,
            ok: Pass(S.choose(S.bit(Bool.not(active)),S.bit(True{}),symbol(ys,zs,S.word(id))))) ->
    Total(storage,Bool.pick(S.Value,active,D.name(storage,ys,zs,id),D.other(storage,place))):
  match active:
    case False{}: other(storage,place)
    case True{}:
      found(storage,Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(zs))),
        Nat.is_lt(id,S.rows(zs)),ys,S.cell(S.row_at(zs,id),0n),ok)

def node(+storage: Bool,negative: Bool,inside: Bool,+kind: Nat,+id: Nat,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         ok: Pass(terminal(negative,inside,kind,id,ys,zs))) ->
    Total(storage,D.classify(storage,negative,inside,S.link(True{},kind),D.name(storage,ys,zs,S.link(True{},id)))):
  match negative inside:
    case True{} _: other(storage,False{})
    case False{} False{}: match ok:
    case False{} True{}:
      +k = S.link(True{},kind)
      resolve(storage,Nat.is_eq(k,17n),Bool.or(Nat.is_eq(k,21n),Nat.is_eq(k,22n)),ys,zs,S.link(True{},id),ok)

def entry(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,+v: S.Value) -> S.Value:
  +xs = xs
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),
    S.binary(S.Ne{},S.Exact{},S.widen32(P.column(xs,v,2n)),S.word(17n))),
    symbol(ys,zs,S.widen32(P.column(xs,v,11n))))

def split(+b: Bool,+rest: S.Value,
          ok: Pass(S.choose(S.bit(b),rest,S.bit(False{})))) ->
    {S.bit(b) == S.bit(True{}) : S.Value} & Pass(rest):
  match b:
    case True{}: ({==},ok)
    case False{}: match ok:

def guard(+xs: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  Ch.condition(xs,7n,True{},D.gate(),i)

def Allowed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) -> Type:
  {G.eval(Q.entry(),C.inputs(xs,ys,zs,i),S.Exact{}) == S.bit(True{}) : S.Value}

def conditions(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,ok: Allowed(xs,ys,zs,i)) ->
    {guard(xs,i) == S.bit(True{}) : S.Value} & Pass(entry(xs,ys,zs,D.endpoint(xs,i))):
  split(S.acyclic(1n+S.rows(xs),xs,7n,True{},D.gate(),Nil{},i),entry(xs,ys,zs,D.endpoint(xs,i)),
    %Equal.sym(S.Value,G.eval(Q.entry(),C.inputs(xs,ys,zs,i),S.Exact{}),S.bit(True{}),ok) : Pass(_)
    Unit{})

def path(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+v: S.Value,
         result: Ch.Answer(1n+S.rows(xs),xs,7n,True{},D.gate(),Nil{},i,v)) ->
    Pass(entry(xs,ys,zs,v)) -> Total(L.storage(),D.finish(L.storage(),xs,ys,zs,v)):
  (ids,j,path,len,end) = result
  +j = j
  %Equal.sym(S.Value,v,S.word(j),end) :
    Pass(entry(xs,ys,zs,_)) -> Total(L.storage(),D.finish(L.storage(),xs,ys,zs,_))
  ok => node(L.storage(),Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),
             S.cell(S.row_at(xs,j),2n),S.cell(S.row_at(xs,j),11n),ys,zs,ok)

def valid_path(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,
  ok: {guard(xs,i) == S.bit(True{}) : S.Value} & Pass(entry(xs,ys,zs,D.endpoint(xs,i)))) ->
    Total(L.storage(),D.result(L.storage(),xs,ys,zs,i)):
  (acyclic,rest) = ok
  path(xs,ys,zs,i,D.endpoint(xs,i),Ch.finite(xs,7n,True{},D.gate(),i,acyclic),rest)

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,ok: Allowed(xs,ys,zs,i)) -> Total(L.storage(),L.run(xs,ys,zs,i)):
  %Equal.sym(S.Value,L.run(xs,ys,zs,i),D.result(L.storage(),xs,ys,zs,i),P.decision(xs,ys,zs,i)) :
    Total(L.storage(),_)
  valid_path(xs,ys,zs,i,conditions(xs,ys,zs,i,ok))

def calls(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,ok: {guard(xs,i) == S.bit(True{}) : S.Value} &
                                 Pass(entry(xs,ys,zs,D.endpoint(xs,i)))) ->
    {G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,zs,i),S.Exact{}) ==
     G.eval(C.tree(),C.inputs(xs,ys,zs,i),S.Exact{}) : S.Value}:
  (p,rest) = ok
  +v = P.unrolled(xs,ys,zs,i,S.Exact{})
  %Equal.sym(S.Value,guard(xs,i),S.bit(True{}),p) :
    {P.after(xs,ys,zs,i,S.choose(_,v,S.Fault{}),S.Exact{}) ==
     G.eval(C.tree(),C.inputs(xs,ys,zs,i),S.Exact{}) : S.Value}
  {==}
