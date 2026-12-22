import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardEntry.bend as J
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

def Allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}

# The inserted check runs after binding both arguments. Its key is the
# actual element column, preserved unchanged from the caller's row.
def first(rules: K.Rules) -> G.Expr:
  match rules:
    case K.CheckCall{1n,e,_}: e
    case _: G.Abort{}

def gate() -> G.Expr:
  first(Q.rules())

def enforced(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+i: Nat) ->
  {G.execute(gate(),G.Bind{3n,S.word(i),G.Bind{2n,S.Good{D.record(xs,ys)},C.inputs(xs,ys,id)}},S.Exact{}) ==
   J.require(xs,ys,i) : S.Value}:
  {==}

def rest(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{S.Or{},_,G.Binary{S.And{},_,x}}: x
    case _: G.Abort{}

def extra(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,id: Nat) -> S.Value:
  G.execute(rest(Q.entry()),C.inputs(xs,ys,id),S.Exact{})

def required(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
             ok: Allowed(xs,ys,id),nonnegative: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool}) ->
  {J.both(S.bit(Nat.is_lt(S.bits64(id),S.rows(ys))),extra(xs,ys,id)) == S.bit(True{}) : S.Value}:
  +v = J.both(S.bit(Nat.is_lt(S.bits64(id),S.rows(ys))),extra(xs,ys,id))
  %nonnegative : {J.either(S.bit(_),v) == S.bit(True{}) : S.Value}
  ok

def inside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
           ok: Allowed(xs,ys,id),nonnegative: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool}) ->
  {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}:
  J.first(Nat.is_lt(S.bits64(id),S.rows(ys)),extra(xs,ys,id),required(xs,ys,id,ok,nonnegative))

def nested(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{S.Or{},_,G.Binary{S.Or{},_,G.Let{1n,_,body}}}: body
    case _: G.Abort{}

# Track all three guarded loads with the same bound. Only the final
# disjunct rebinds the key; the caller's row still selects both tags.
def columns(+env: G.Env,+live: Bool,+row: List<&2,Nat>) -> S.Value:
  +k = S.within(live,S.word(S.cell(row,0n)))
  +m = S.within(live,S.word(S.cell(row,9n)))
  +v = S.within(live,S.word(S.cell(row,1n)))
  +body = G.execute(nested(rest(Q.entry())),G.Bind{1n,v,env},S.Exact{})
  J.either(S.binary(S.Ne{},S.Exact{},k,S.word(5n)),
    J.either(S.binary(S.Ne{},S.Exact{},m,S.word(3n)),S.seq(v,body)))

def child(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
          ok: Allowed(xs,ys,id),nonnegative: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool},
          +live: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
          array: {Nat.is_ne(S.cell(S.row_at(ys,S.bits64(id)),0n),5n) == False{} : Bool},
          grow: {Nat.is_ne(S.cell(S.row_at(ys,S.bits64(id)),9n),3n) == False{} : Bool}) ->
  J.Raw(xs,ys,S.cell(S.row_at(ys,S.bits64(id)),1n)):
  +row = S.row_at(ys,S.bits64(id))
  +m = Nat.is_ne(S.cell(row,9n),3n)
  +v = J.require(xs,ys,S.cell(row,1n))
  %grow : {J.either(S.bit(_),v) == S.bit(True{}) : S.Value}
  %array : {J.either(S.bit(_),J.either(S.bit(m),v)) == S.bit(True{}) : S.Value}
  %live : {columns(C.inputs(xs,ys,id),_,row) == S.bit(True{}) : S.Value}
  %live : {J.both(S.bit(_),extra(xs,ys,id)) == S.bit(True{}) : S.Value}
  required(xs,ys,id,ok,nonnegative)
