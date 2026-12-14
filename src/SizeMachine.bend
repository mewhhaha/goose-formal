import Base
import ./Lookup.bend as D
import ./Owner.bend as O
import ./PathSearch.bend as P
import ./Query.bend as Q
import ./QueryBranch.bend as B
import ./Semantics.bend as S
import ./TypeQuery.bend as K
import ./TypeSize.bend as Y

def group(cut: Cmp, neg: Bool, past: Bool, checks: Nat, order: Cmp, tag: Nat,
          yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(cut)),
    K.flow(neg,past,checks,order,0n,tag,Y.aggregate(),Q.ContinueWith{yes,no}),no)

def dispatch(+cut: Cmp, +neg: Bool, +past: Bool, +checks: Nat, +order: Cmp, +tag: Nat,
             +yes: S.Value, +no: S.Value, +p: S.Policy) ->
  {group(cut,neg,past,checks,order,tag,yes,no) ==
   S.choose(Y.group(Cmp.is_lt(cut),neg,past,Cmp.is_lt(order),tag,p),yes,no) : S.Value}:
  match cut:
    case LT{}:
      {==}
    case EQ{}:
      K.followed(neg,past,checks,order,0n,tag,Y.aggregate(),Q.ContinueWith{yes,no},p,{==})
    case GT{}:
      K.followed(neg,past,checks,order,0n,tag,Y.aggregate(),Q.ContinueWith{yes,no},p,{==})

def end(cut: Cmp, neg: Bool, past: Bool, +checks: Nat, +order: Cmp, tag: Nat, +size: Nat) -> S.Value:
  +last = Q.load(checks,order,S.word(size))
  group(cut,neg,past,checks,order,tag,B.run(Q.EqualTo{size,0n},order,checks,S.word(1n),last),last)

def trailing(+cut: Cmp, +neg: Bool, +past: Bool, +checks: Nat, +order: Cmp, +tag: Nat,
             +size: Nat, +p: S.Policy) ->
  {end(cut,neg,past,checks,order,tag,size) ==
   Y.raw(Y.group(Cmp.is_lt(cut),neg,past,Cmp.is_lt(order),tag,p),Cmp.is_lt(order),size,p) : S.Value}:
  +last = Q.load(checks,order,S.word(size))
  +test = Y.group(Cmp.is_lt(cut),neg,past,Cmp.is_lt(order),tag,p)
  +one = S.word(1n)
  +replace = B.run(Q.EqualTo{size,0n},order,checks,one,last)
  Equal.trans(S.Value,end(cut,neg,past,checks,order,tag,size),B.zero(test,order,checks,size,one,last),
    Y.raw(test,Cmp.is_lt(order),size,p),
    dispatch(cut,neg,past,checks,order,tag,replace,last,p),
    B.guarded(test,order,checks,size,one,last,S.within(Cmp.is_lt(order),S.word(size)),p,
      D.checked(checks,order,S.word(size))))

def scalar(+checks: Nat, +order: Cmp, +tag: Nat, storage: Nat, rest: S.Value) -> S.Value:
  B.run(Y.stored(tag,storage),order,checks,S.word(8n),
    B.run(Q.EqualTo{tag,10n},order,checks,S.word(8n),rest))

def typed(+checks: Nat, +order: Cmp, +tag: Nat, +storage: Nat, +rest: S.Value,
          +tail: S.Value, +p: S.Policy, done: {rest == tail : S.Value}) ->
  {scalar(checks,order,tag,storage,rest) ==
   Y.scalar(Cmp.is_lt(order),tag,storage,tail,p) : S.Value}:
  +byte = S.word(8n)
  +fn_type : Q.Test = Q.EqualTo{tag,10n}
  +code = B.run(fn_type,order,checks,byte,rest)
  +src = S.choose(Q.source(fn_type,Cmp.is_lt(order),p),byte,tail)
  B.row(Y.stored(tag,storage),order,checks,byte,code,byte,src,p,{==},
    B.row(fn_type,order,checks,byte,rest,byte,tail,p,{==},done))

def width(wide: Bool) -> S.Value:
  S.choose(S.bit(Bool.not(wide)),S.word(24n),S.word(48n))

def header(+wide: Bool) -> {width(wide) == Y.header(wide) : S.Value}:
  match wide:
    case True{}:
      {==}
    case False{}:
      {==}

def body(+cut: Cmp, +neg: Bool, +past: Bool, +checks: Nat, +order: Cmp,
         +row: List<&2,Nat>, wide: Bool) -> S.Value:
  +tag = S.cell(row,0n)
  tail = end(cut,neg,past,checks,order,tag,S.cell(row,7n))
  other = scalar(checks,order,tag,S.cell(row,10n),tail)
  O.run(True{},Cmp.is_lt(cut),neg,past,checks,order,checks,tag,S.cell(row,9n),S.cell(row,2n),
    Q.Inverted{other,width(wide)})

def choose(+cut: Cmp, +neg: Bool, +past: Bool, +checks: Nat, +order: Cmp,
           +row: List<&2,Nat>, +wide: Bool, +p: S.Policy) ->
  {body(cut,neg,past,checks,order,row,wide) ==
   Y.body(Cmp.is_lt(cut),neg,past,Cmp.is_lt(order),row,wide,p) : S.Value}:
  +tag = S.cell(row,0n)
  +size = S.cell(row,7n)
  +arr = S.cell(row,9n)
  +count = S.cell(row,2n)
  +storage = S.cell(row,10n)
  +small = Cmp.is_lt(cut)
  +hit = Cmp.is_lt(order)
  +owner = O.source(True{},small,neg,past,hit,tag,arr,count,p)
  +tail = end(cut,neg,past,checks,order,tag,size)
  +last = Y.raw(Y.group(small,neg,past,hit,tag,p),hit,size,p)
  +other = scalar(checks,order,tag,storage,tail)
  B.branch(body(cut,neg,past,checks,order,row,wide),owner,width(wide),other,
    Y.header(wide),Y.scalar(hit,tag,storage,last,p),
    O.compiled(small,neg,past,checks,order,checks,True{},tag,arr,count,Q.Inverted{other,width(wide)},p),
    header(wide),typed(checks,order,tag,storage,tail,last,p,trailing(cut,neg,past,checks,order,tag,size,p)))

def run(cut: Cmp, +neg: Bool, +past: Bool, checks: Nat, order: Cmp,
        row: List<&2,Nat>, wide: Bool) -> S.Value:
  K.branches(neg,past,S.word(0n),body(cut,neg,past,checks,order,row,wide))

def compiled(+cut: Cmp, +neg: Bool, +past: Bool, +checks: Nat, +order: Cmp,
             +row: List<&2,Nat>, +wide: Bool, +p: S.Policy) ->
  {run(cut,neg,past,checks,order,row,wide) ==
   Y.source(Cmp.is_lt(cut),neg,past,Cmp.is_lt(order),row,wide,p) : S.Value}:
  P.fallback(neg,past,S.word(0n),body(cut,neg,past,checks,order,row,wide),
    Y.body(Cmp.is_lt(cut),neg,past,Cmp.is_lt(order),row,wide,p),
    choose(cut,neg,past,checks,order,row,wide,p))
