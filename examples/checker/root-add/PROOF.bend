import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Model.bend as M
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./RootNumber.bend as N
import ./RootLists.bend as Lists
import ./RootKeys.bend as K
import ./RootStore.bend as R
import ./RootTables.bend as T
import ./LAWS.bend as L

def shape(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) ->
  {M.run(rows,xs,ys,value,root,kind) ==
   R.model(rows,xs,ys,B.low(64n,value),R.reads(xs,ys,B.low(64n,value)),S.cast32(S.Exact{},S.word(B.low(64n,value))),
     S.cast32(S.Exact{},S.word(B.low(64n,root))),S.cast32(S.Exact{},S.word(B.low(64n,kind)))) : S.Value}:
  {==}

def condition(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) ->
  {G.eval(Req.entry(),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}) ==
   R.entry(rows,xs,ys,B.low(64n,value),B.low(64n,root),B.low(64n,kind)) : S.Value}:
  {==}

def linked(+run: S.Value, +model: S.Value, +answer: S.Value, start: {run == model : S.Value}, rest: {model == answer : S.Value}) ->
  {run == answer : S.Value}:
  %Equal.sym(S.Value,run,model,start) : {_ == answer : S.Value}
    rest

def result(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat,
           allowed: L.Allowed(rows,xs,ys,value,root,kind)) ->
  {M.run(rows,xs,ys,value,root,kind) ==
   R.after(Z.high(63n,B.low(64n,value)),rows,xs,ys,B.low(64n,value),N.index(63n,value),
     B.low(32n,B.low(64n,value)),B.low(32n,B.low(64n,root)),B.low(32n,B.low(64n,kind))) : S.Value}:
  linked(M.run(rows,xs,ys,value,root,kind),
    R.model(rows,xs,ys,B.low(64n,value),R.reads(xs,ys,B.low(64n,value)),S.cast32(S.Exact{},S.word(B.low(64n,value))),
      S.cast32(S.Exact{},S.word(B.low(64n,root))),S.cast32(S.Exact{},S.word(B.low(64n,kind)))),
    R.after(Z.high(63n,B.low(64n,value)),rows,xs,ys,B.low(64n,value),N.index(63n,value),
      B.low(32n,B.low(64n,value)),B.low(32n,B.low(64n,root)),B.low(32n,B.low(64n,kind))),
    shape(rows,xs,ys,value,root,kind),
    R.result(rows,xs,ys,B.low(64n,value),N.index(63n,value),B.low(64n,root),B.low(64n,kind),
      test => N.first(63n,value,test),test => N.second(63n,value,test),
      %condition(rows,xs,ys,value,root,kind) : {_ == S.bit(True{}) : S.Value} allowed))

def L.added(rows,xs,ys,value,root,kind,allowed):
  result(rows,xs,ys,value,root,kind,allowed)

def final(+hit: Bool, +neg: Bool, +rows: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +as: List<&2,List<&2,Nat>>, +bs: List<&2,List<&2,Nat>>) ->
  (&answer:S.Atom -> {Bool.pick(S.Value,hit,Lists.receiver(rows,xs,ys),
     Bool.pick(S.Value,neg,Lists.receiver(zs,xs,bs),Lists.receiver(zs,as,ys))) == S.Good{answer} : S.Value}):
  match hit neg:
    case True{} _: (S.Field{10n,S.Table{rows},S.Field{11n,S.Table{xs},S.Field{12n,S.Table{ys},S.EmptyRecord{}}}},{==})
    case False{} True{}: (S.Field{10n,S.Table{zs},S.Field{11n,S.Table{xs},S.Field{12n,S.Table{bs},S.EmptyRecord{}}}},{==})
    case False{} False{}: (S.Field{10n,S.Table{zs},S.Field{11n,S.Table{as},S.Field{12n,S.Table{ys},S.EmptyRecord{}}}},{==})

def successful(+run: S.Value, +answer: S.Value, same: {run == answer : S.Value}, good: (&atom:S.Atom -> {answer == S.Good{atom} : S.Value})) ->
  (&atom:S.Atom -> {run == S.Good{atom} : S.Value}):
  %Equal.sym(S.Value,run,answer,same) : (&atom:S.Atom -> {_ == S.Good{atom} : S.Value})
    good

def finished(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +b: Nat, +c: Nat) ->
  (&atom:S.Atom -> {R.after(neg,rows,xs,ys,i,j,a,b,c) == S.Good{atom} : S.Value}):
  +old = R.head(neg,xs,ys,i,j)
  +id = B.low(32n,S.rows(rows))
  final(R.listed(rows,old,b,c),neg,rows,S.extend_cells(rows,R.row(a,b,c,R.link(old))),xs,ys,
    T.written(T.minus(),xs,i,id),T.written(T.minus(),ys,j,id))

def Safety.total(rows,xs,ys,value,root,kind,allowed):
  +rows = rows
  +xs = xs
  +ys = ys
  +value = value
  +root = root
  +kind = kind
  successful(M.run(rows,xs,ys,value,root,kind),
    R.after(Z.high(63n,B.low(64n,value)),rows,xs,ys,B.low(64n,value),N.index(63n,value),
      B.low(32n,B.low(64n,value)),B.low(32n,B.low(64n,root)),B.low(32n,B.low(64n,kind))),
    result(rows,xs,ys,value,root,kind,allowed),
    finished(Z.high(63n,B.low(64n,value)),rows,xs,ys,B.low(64n,value),N.index(63n,value),
      B.low(32n,B.low(64n,value)),B.low(32n,B.low(64n,root)),B.low(32n,B.low(64n,kind))))

# Key 0 has no list in empty tables.
def Safety.satisfiable():
  ([],[],[],0n,0n,0n,{==})
