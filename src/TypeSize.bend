import Base
import ./Owner.bend as O
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./TypeRow.bend as R

# The first thirteen IDs are reserved by the compiler.
def small(id: Nat) -> Bool:
  Cmp.is_lt(Z.compare(id,13n))

def aggregate() -> K.Rule:
  K.Bound{K.EitherOf{K.EitherOf{K.KindIs{5n},K.KindIs{8n}},K.KindIs{9n}}}

def stored(tag: Nat, storage: Nat) -> Q.Test:
  Q.Both{Q.EqualTo{tag,3n},Q.EqualTo{storage,1n}}

def layout(+owner: Bool, +wide: Bool, integer: Bool, function: Bool, compound: Bool, +size: Nat) -> Nat:
  Bool.pick(Nat,owner,Bool.pick(Nat,wide,48n,24n),
    Bool.pick(Nat,integer,8n,Bool.pick(Nat,function,8n,
      Bool.pick(Nat,Bool.and(compound,Nat.is_eq(size,0n)),1n,size))))

def bytes(+reserved: Bool, +row: List<&2,Nat>, wide: Bool) -> Nat:
  +tag = S.cell(row,0n)
  +user = Bool.not(reserved)
  owner = Bool.and(user,Bool.and(Nat.is_eq(tag,5n),Q.matches(O.cases(True{},S.cell(row,9n),S.cell(row,2n)))))
  group = Bool.and(user,K.test(aggregate(),tag))
  layout(owner,wide,Q.matches(stored(tag,S.cell(row,10n))),Nat.is_eq(tag,10n),group,S.cell(row,7n))

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat, wide: Bool) -> Nat:
  Bool.pick(Nat,R.available(xs,id),bytes(small(id),S.row_at(xs,id),wide),0n)

def header(wide: Bool) -> S.Value:
  S.choose(S.bit(wide),S.word(48n),S.word(24n))

def group(reserved: Bool, neg: Bool, past: Bool, +hit: Bool, tag: Nat, p: S.Policy) -> S.Value:
  S.choose(S.bit(reserved),S.bit(False{}),K.eval(aggregate(),K.lookup(neg,past,hit,tag),hit,p))

def raw(compound: S.Value, +hit: Bool, +size: Nat, +p: S.Policy) -> S.Value:
  S.choose(S.binary(S.And{},p,compound,Q.source(Q.EqualTo{size,0n},hit,p)),
    S.word(1n),S.within(hit,S.word(size)))

def scalar(+hit: Bool, +tag: Nat, storage: Nat, rest: S.Value, +p: S.Policy) -> S.Value:
  S.choose(Q.source(stored(tag,storage),hit,p),S.word(8n),
    S.choose(Q.source(Q.EqualTo{tag,10n},hit,p),S.word(8n),rest))

def body(+reserved: Bool, +neg: Bool, +past: Bool, +hit: Bool,
         +row: List<&2,Nat>, wide: Bool, +p: S.Policy) -> S.Value:
  +tag = S.cell(row,0n)
  compound = group(reserved,neg,past,hit,tag,p)
  other = raw(compound,hit,S.cell(row,7n),p)
  owner = O.source(True{},reserved,neg,past,hit,tag,S.cell(row,9n),S.cell(row,2n),p)
  S.choose(owner,header(wide),scalar(hit,tag,S.cell(row,10n),other,p))

def source(reserved: Bool, +neg: Bool, +past: Bool, hit: Bool,
           row: List<&2,Nat>, wide: Bool, p: S.Policy) -> S.Value:
  S.choose(S.choose(S.bit(neg),S.bit(True{}),S.bit(past)),S.word(0n),
    body(reserved,neg,past,hit,row,wide,p))

def compound(+reserved: Bool, +tag: Nat) ->
  {group(reserved,False{},False{},True{},tag,S.Exact{}) ==
   S.bit(Bool.and(Bool.not(reserved),K.test(aggregate(),tag))) : S.Value}:
  match reserved:
    case True{}:
      {==}
    case False{}:
      Q.present(K.fill(aggregate(),tag))

def ownership(+reserved: Bool, +tag: Nat, +array: Nat, +count: Nat) ->
  {O.source(True{},reserved,False{},False{},True{},tag,array,count,S.Exact{}) ==
   S.bit(Bool.and(Bool.not(reserved),Bool.and(Nat.is_eq(tag,5n),Q.matches(O.cases(True{},array,count))))) : S.Value}:
  match reserved:
    case True{}:
      {==}
    case False{}:
      O.known(Nat.is_eq(tag,5n),True{},array,count)

def zero(+empty: Bool, +size: Nat) ->
  {S.choose(S.bit(empty),S.word(1n),S.word(size)) ==
   S.word(Bool.pick(Nat,empty,1n,size)) : S.Value}:
  match empty:
    case True{}:
      {==}
    case False{}:
      {==}

def result(+owner: Bool, +wide: Bool, +integer: Bool, +function: Bool, +compound: Bool, +size: Nat) ->
  {S.choose(S.bit(owner),header(wide),
     S.choose(S.bit(integer),S.word(8n),
       S.choose(S.bit(function),S.word(8n),raw(S.bit(compound),True{},size,S.Exact{})))) ==
   S.word(layout(owner,wide,integer,function,compound,size)) : S.Value}:
  match owner wide integer function compound:
    case True{} True{} _ _ _:
      {==}
    case True{} False{} _ _ _:
      {==}
    case False{} _ True{} _ _:
      {==}
    case False{} _ False{} True{} _:
      {==}
    case False{} _ False{} False{} False{}:
      {==}
    case False{} _ False{} False{} True{}:
      zero(Nat.is_eq(size,0n),size)

def present(+reserved: Bool, +row: List<&2,Nat>, +wide: Bool) ->
  {body(reserved,False{},False{},True{},row,wide,S.Exact{}) ==
   S.word(bytes(reserved,row,wide)) : S.Value}:
  +tag = S.cell(row,0n)
  +arr = S.cell(row,9n)
  +count = S.cell(row,2n)
  +storage = S.cell(row,10n)
  +size = S.cell(row,7n)
  +owner = Bool.and(Bool.not(reserved),Bool.and(Nat.is_eq(tag,5n),Q.matches(O.cases(True{},arr,count))))
  +grouped = Bool.and(Bool.not(reserved),K.test(aggregate(),tag))
  +goal = S.word(bytes(reserved,row,wide))
  +g = group(reserved,False{},False{},True{},tag,S.Exact{})
  %Equal.sym(S.Value,O.source(True{},reserved,False{},False{},True{},tag,arr,count,S.Exact{}),
      S.bit(owner),ownership(reserved,tag,arr,count)) :
    {S.choose(_,header(wide),scalar(True{},tag,storage,raw(g,True{},size,S.Exact{}),S.Exact{})) == goal : S.Value}
  %Equal.sym(S.Value,g,S.bit(grouped),compound(reserved,tag)) :
    {S.choose(S.bit(owner),header(wide),scalar(True{},tag,storage,raw(_,True{},size,S.Exact{}),S.Exact{})) == goal : S.Value}
  +test = stored(tag,storage)
  +other = raw(S.bit(grouped),True{},size,S.Exact{})
  +fn_type = Nat.is_eq(tag,10n)
  %Equal.sym(S.Value,Q.source(test,True{},S.Exact{}),S.bit(Q.matches(test)),Q.present(test)) :
    {S.choose(S.bit(owner),header(wide),S.choose(_,S.word(8n),
      S.choose(S.bit(fn_type),S.word(8n),other))) == goal : S.Value}
  result(owner,wide,Q.matches(test),fn_type,grouped,size)

def select(+reserved: Bool, +neg: Bool, +past: Bool, +hit: Bool, +row: List<&2,Nat>, +wide: Bool,
           ok: R.Legal(neg,past,hit)) ->
  {source(reserved,neg,past,hit,row,wide,S.Exact{}) ==
   S.word(Bool.pick(Nat,R.present(neg,past),bytes(reserved,row,wide),0n)) : S.Value}:
  match neg past hit:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} False{}:
      match ok:
    case False{} False{} True{}:
      present(reserved,row,wide)

def measured(+xs: List<&2,List<&2,Nat>>, +id: Nat, +wide: Bool) ->
  {source(small(id),R.negative(id),R.past(id,S.rows(xs)),Nat.is_lt(id,S.rows(xs)),S.row_at(xs,id),wide,S.Exact{}) ==
   S.word(answer(xs,id,wide)) : S.Value}:
  +size = S.rows(xs)
  select(small(id),R.negative(id),R.past(id,size),Nat.is_lt(id,size),S.row_at(xs,id),wide,R.legal(id,size))
