import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./LAWS.bend as L
import ./ListLinks.bend as Links
import ./Model.bend as M
import ./RootKeys.bend as K
import ./RootTables.bend as T
import ./RowPush.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def cast(n: Nat) -> S.Value: S.cast32(S.Exact{},S.word(n))

def item(op: Nat, lf: Nat, rf: Nat, rt: Nat) -> S.Value:
  R.cons(cast(op),R.cons(cast(lf),R.cons(cast(rf),R.cons(cast(rt),R.empty()))))

def again(v: S.Value) -> S.Value: S.chain(v,+w => w)

def grow(+v: S.Value, +i: Nat) -> S.Value:
  +old = S.member(v,163n)
  +request = S.apply(~S.pair,K.next(S.word(i)),R.cons(R.minus_one32(),R.empty()))
  S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(old),S.word(i)),
    again(S.update(S.apply(~S.fit,old,request),v,163n)),v)

def save(+v: S.Value, i: Nat, index: S.Value, row: S.Value) -> S.Value:
  +place = S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),index))
  S.chain(S.update(S.apply(~S.revise,S.member(v,163n),place),v,163n),
    +w => again(S.update(S.apply(~S.push_row,S.member(w,164n),row),w,164n)))

def inspect(+v: S.Value, +i: Nat, row: S.Value) -> S.Value:
  +old = S.apply(~S.column,S.member(v,163n),S.apply(~S.pair,S.word(i),S.word(0n)))
  S.choose(S.binary(S.SignedGe32{},S.Exact{},old,S.word(0n)),v,
    save(v,i,S.cast32(S.Exact{},S.length(S.member(v,164n))),row))

def check(ids: Rows(), ops: Rows(), +i: Nat, row: S.Value) -> S.Value:
  S.chain(grow(S.Good{L.record(True{},ids,ops)},i),+v => inspect(v,i,row))

# The symbol index gives the last required slot. Only the missing
# suffix gets -1. No old entries are replaced during this step.
def extend(+xs: Rows(), n: Nat) -> Rows():
  S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),n),T.minus()))

def filled(+xs: Rows(), +n: Nat, +small: {Z.high(32n,n) == False{} : Bool},
           more: {Nat.is_lt(S.rows(xs),n) == True{} : Bool}) ->
  {S.fit_rows(xs,n,T.minus()) == S.table(extend(xs,n)) : S.Value}:
  +out = S.table(extend(xs,n))
  +fit = B.low(32n,n)
  +end = S.choose(S.bit(Nat.is_gt(fit,S.rows(xs))),S.longer_rows(xs,S.shortfall(S.rows(xs),fit),T.minus()),S.table(S.kept_rows(fit,xs)))
  %Equal.sym(Bool,Z.high(63n,n),False{},E.above(31n,32n,n,small)) :
    {S.within(Bool.not(_),S.within(Bool.not(Z.high(32n,n)),end)) == out : S.Value}
  %Equal.sym(Bool,Z.high(32n,n),False{},small) : {S.within(Bool.not(_),end) == out : S.Value}
  %Equal.sym(Nat,fit,n,E.bits(32n,n,small)) :
    {S.choose(S.bit(Nat.is_gt(_,S.rows(xs))),S.longer_rows(xs,S.shortfall(S.rows(xs),_),T.minus()),S.table(S.kept_rows(_,xs))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_gt(n,S.rows(xs)),True{},
    Equal.trans(Bool,Nat.is_gt(n,S.rows(xs)),Nat.is_lt(S.rows(xs),n),True{},E.flipped(S.rows(xs),n),more)) :
    {S.choose(S.bit(_),out,S.table(S.kept_rows(n,xs))) == out : S.Value}
  {==}

def ensure(+old: S.Value, grown: S.Value, need: Bool) -> S.Value:
  S.choose(S.bit(need),again(S.update(grown,old,163n)),old)

def resized(+xs: Rows(), +ops: Rows(), +i: Nat, here: Bool,
            same: {Nat.is_lt(i,S.rows(xs)) == here : Bool},
            low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {ensure(S.Good{L.record(True{},xs,ops)},S.fit_rows(xs,1n+i,T.minus()),Bool.not(here)) ==
   S.Good{L.record(True{},Bool.pick(Rows(),here,xs,extend(xs,1n+i)),ops)} : S.Value}:
  match here:
    case True{}: {==}
    case False{}:
      +v : S.Value = S.Good{L.record(True{},xs,ops)}
      +zs = extend(xs,1n+i)
      +out : S.Value = S.Good{L.record(True{},zs,ops)}
      %Equal.sym(S.Value,S.fit_rows(xs,1n+i,T.minus()),S.table(zs),filled(xs,1n+i,low,E.beyond(S.rows(xs),i,same))) :
        {ensure(v,_,True{}) == out : S.Value}
      {==}

def enough(+xs: Rows(), +ops: Rows(), +i: Nat, +sign: {Z.high(63n,i) == False{} : Bool}, allowed: K.Facts(xs,i)) ->
  {grow(S.Good{L.record(True{},xs,ops)},i) == S.Good{L.record(True{},T.extended(T.minus(),xs,i),ops)} : S.Value}:
  (long,limits) = allowed
  (safe,low) = limits
  +v : S.Value = S.Good{L.record(True{},xs,ops)}
  +out : S.Value = S.Good{L.record(True{},T.extended(T.minus(),xs,i),ops)}
  +n = S.rows(xs)
  +need = Cmp.is_le(Z.compare(n,i))
  +next = S.sum(64n,i,1n)
  +same = E.successor(63n,i,sign)
  +request = S.fit_rows(xs,1n+i,T.minus())
  %Equal.sym(Bool,K.safe(i),True{},safe) :
    {ensure(v,S.apply(~S.fit,S.table(xs),S.apply(~S.pair,S.checked(_,next),R.cons(R.minus_one32(),R.empty()))),need) == out : S.Value}
  %Equal.sym(Nat,next,1n+i,same) : {ensure(v,S.fit_rows(xs,_,T.minus()),need) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,n),False{},long) : {ensure(v,request,Cmp.is_le(Z.order(_,Z.high(63n,i),n,i))) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) : {ensure(v,request,Cmp.is_le(Z.order(False{},_,n,i))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(n,i),Bool.not(Nat.is_lt(i,n)),E.reversed(n,i)) : {ensure(v,request,_) == out : S.Value}
  resized(xs,ops,i,Nat.is_lt(i,n),{==},%same : {Z.high(32n,_) == False{} : Bool} low)

def Fit(+n: Nat) -> Type: {K.fit(n) == True{} : Bool}

def Casts(op: Nat, lf: Nat, rf: Nat, rt: Nat) -> Type:
  Fit(op) & Fit(lf) & Fit(rf) & Fit(rt)

def converted(+op: Nat, +lf: Nat, +rf: Nat, +rt: Nat, allowed: Casts(op,lf,rf,rt)) ->
  {item(op,lf,rf,rt) == S.Good{S.PendingRow{L.row(op,lf,rf,rt)}} : S.Value}:
  (a,rest) = allowed
  (b,last) = rest
  (c,d) = last
  +out : S.Value = S.Good{S.PendingRow{L.row(op,lf,rf,rt)}}
  +code = S.word(B.low(32n,op))
  +left = S.word(B.low(32n,lf))
  +right = S.word(B.low(32n,rf))
  %Equal.sym(S.Value,cast(op),code,K.cast(op,a)) :
    {R.cons(_,R.cons(cast(lf),R.cons(cast(rf),R.cons(cast(rt),R.empty())))) == out : S.Value}
  %Equal.sym(S.Value,cast(lf),left,K.cast(lf,b)) :
    {R.cons(code,R.cons(_,R.cons(cast(rf),R.cons(cast(rt),R.empty())))) == out : S.Value}
  %Equal.sym(S.Value,cast(rf),right,K.cast(rf,c)) :
    {R.cons(code,R.cons(left,R.cons(_,R.cons(cast(rt),R.empty())))) == out : S.Value}
  %Equal.sym(S.Value,cast(rt),S.word(B.low(32n,rt)),K.cast(rt,d)) :
    {R.cons(code,R.cons(left,R.cons(right,R.cons(_,R.empty())))) == out : S.Value}
  {==}

def edit(+xs: Rows(), +i: Nat, +x: Nat, here: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {S.set_row(xs,i,0n,x) == S.table(S.replaced(xs,i,0n,x)) : S.Value}:
  +out = S.table(S.replaced(xs,i,0n,x))
  %Equal.sym(S.Value,S.set_row(xs,i,0n,x),S.within(Nat.is_lt(i,S.rows(xs)),out),Links.edit(xs,i,0n,x)) :
    {_ == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},here) : {S.within(_,out) == out : S.Value}
  {==}

def select(keep: Bool, +a: S.Atom, +b: S.Atom) ->
  {S.choose(S.bit(keep),S.Good{a},S.Good{b}) == S.Good{Bool.pick(S.Atom,keep,a,b)} : S.Value}:
  match keep:
    case True{}: {==}
    case False{}: {==}

def noted(+xs: Rows(), +ops: Rows(), +i: Nat, +op: Nat, +lf: Nat, +rf: Nat, +rt: Nat,
          +here: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, count: Fit(S.rows(ops)), casts: Casts(op,lf,rf,rt)) ->
  {inspect(S.Good{L.record(True{},xs,ops)},i,item(op,lf,rf,rt)) == S.Good{L.note(xs,ops,i,op,lf,rf,rt)} : S.Value}:
  +v : S.Value = S.Good{L.record(True{},xs,ops)}
  +out : S.Value = S.Good{L.note(xs,ops,i,op,lf,rf,rt)}
  +cell = S.word(S.cell(S.row_at(xs,i),0n))
  +keep = S.bit(L.recorded(xs,i))
  +n = S.rows(ops)
  +index = B.low(32n,n)
  +changed = S.replaced(xs,i,0n,index)
  +cells = L.row(op,lf,rf,rt)
  +row : S.Value = S.Good{S.PendingRow{cells}}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},here) :
    {S.choose(S.binary(S.SignedGe32{},S.Exact{},S.within(_,cell),S.word(0n)),v,save(v,i,cast(n),item(op,lf,rf,rt))) == out : S.Value}
  %Equal.sym(S.Value,item(op,lf,rf,rt),row,converted(op,lf,rf,rt,casts)) :
    {S.choose(keep,v,save(v,i,cast(n),_)) == out : S.Value}
  %Equal.sym(S.Value,cast(n),S.word(index),K.cast(n,count)) :
    {S.choose(keep,v,save(v,i,_,row)) == out : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,0n,index),S.table(changed),edit(xs,i,index,here)) :
    {S.choose(keep,v,S.chain(S.update(_,v,163n),+w => again(S.update(S.apply(~S.push_row,S.member(w,164n),row),w,164n)))) == out : S.Value}
  select(L.recorded(xs,i),L.record(True{},xs,ops),L.record(True{},changed,S.extend_cells(ops,cells)))

def both(a: Bool, b: S.Value) -> S.Value: S.choose(S.bit(a),b,S.bit(False{}))

def conditions(ids: Rows(), ops: Rows(), i: Nat, op: Nat, lf: Nat, rf: Nat, rt: Nat) -> S.Value:
  both(K.fit(op),both(K.fit(lf),both(K.fit(rf),both(K.fit(rt),both(K.fit(S.rows(ops)),K.pass(ids,S.word(i)))))))

def enabled(+b: Bool, +v: S.Value, p: {b == True{} : Bool} & {v == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  (a,rest) = p
  a

def passed(+b: Bool, +v: S.Value, p: {b == True{} : Bool} & {v == S.bit(True{}) : S.Value}) -> {v == S.bit(True{}) : S.Value}:
  (a,rest) = p
  rest

def success(+xs: Rows(), +ops: Rows(), +i: Nat, +op: Nat, +lf: Nat, +rf: Nat, +rt: Nat,
            sign: {Z.high(63n,i) == False{} : Bool},
            +ok: {conditions(xs,ops,i,op,lf,rf,rt) == S.bit(True{}) : S.Value}) ->
  {check(xs,ops,i,item(op,lf,rf,rt)) == S.Good{L.note(T.extended(T.minus(),xs,i),ops,i,op,lf,rf,rt)} : S.Value}:
  +f = K.pass(xs,S.word(i))
  +e = both(K.fit(S.rows(ops)),f)
  +d = both(K.fit(rt),e)
  +c = both(K.fit(rf),d)
  +b = both(K.fit(lf),c)
  code = enabled(K.fit(op),b,K.split(K.fit(op),b,ok))
  +rest = passed(K.fit(op),b,K.split(K.fit(op),b,ok))
  left = enabled(K.fit(lf),c,K.split(K.fit(lf),c,rest))
  +rest1 = passed(K.fit(lf),c,K.split(K.fit(lf),c,rest))
  right = enabled(K.fit(rf),d,K.split(K.fit(rf),d,rest1))
  +rest2 = passed(K.fit(rf),d,K.split(K.fit(rf),d,rest1))
  result = enabled(K.fit(rt),e,K.split(K.fit(rt),e,rest2))
  +rest3 = passed(K.fit(rt),e,K.split(K.fit(rt),e,rest2))
  count = enabled(K.fit(S.rows(ops)),f,K.split(K.fit(S.rows(ops)),f,rest3))
  limits = passed(K.fit(S.rows(ops)),f,K.split(K.fit(S.rows(ops)),f,rest3))
  +ys = T.extended(T.minus(),xs,i)
  %Equal.sym(S.Value,grow(S.Good{L.record(True{},xs,ops)},i),S.Good{L.record(True{},ys,ops)},
      enough(xs,ops,i,sign,K.facts(xs,i,limits))) :
    {S.chain(_,+v => inspect(v,i,item(op,lf,rf,rt))) == S.Good{L.note(ys,ops,i,op,lf,rf,rt)} : S.Value}
  noted(ys,ops,i,op,lf,rf,rt,T.bounded(T.minus(),xs,i),count,(code,(left,(right,result))))

def sign(+high: Bool, +i: Nat, ok: {Cmp.is_lt(Z.order(high,False{},i,0n)) == False{} : Bool}) ->
  {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},ok)))

def skip(active: Bool, negative: Bool) -> S.Value:
  S.choose(S.bit(Bool.not(active)),S.bit(True{}),S.bit(negative))

def decide(active: Bool, +ids: Rows(), +ops: Rows(), +i: Nat, +op: Nat, +lf: Nat, +rf: Nat, +rt: Nat, negative: Bool,
           same: {Cmp.is_lt(Z.compare(i,0n)) == negative : Bool},
           ok: {S.binary(S.Or{},S.Exact{},skip(active,negative),conditions(ids,ops,i,op,lf,rf,rt)) == S.bit(True{}) : S.Value}) ->
  {S.choose(skip(active,negative),S.Good{L.record(active,ids,ops)},
      S.chain(grow(S.Good{L.record(active,ids,ops)},i),+v => inspect(v,i,item(op,lf,rf,rt)))) ==
   S.Good{Bool.pick(S.Atom,Bool.or(Bool.not(active),negative),L.record(active,ids,ops),
     L.note(T.extended(T.minus(),ids,i),ops,i,op,lf,rf,rt))} : S.Value}:
  match active negative:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: success(ids,ops,i,op,lf,rf,rt,sign(Z.high(63n,i),i,same),ok)

def L.operation(active,ids,ops,i,op,lf,rf,rt,ok):
  +j = S.bits64(i)
  decide(active,ids,ops,j,S.bits64(op),S.bits64(lf),S.bits64(rf),S.bits64(rt),Cmp.is_lt(Z.compare(j,0n)),{==},ok)

def Safety.total(active,ids,ops,i,op,lf,rf,rt,ok):
  +active = active
  +ids = ids
  +ops = ops
  +i = i
  +op = op
  +lf = lf
  +rf = rf
  +rt = rt
  (L.final(active,ids,ops,S.bits64(i),S.bits64(op),S.bits64(lf),S.bits64(rf),S.bits64(rt)),
    L.operation(active,ids,ops,i,op,lf,rf,rt,ok))

def Safety.satisfiable():
  (True{},([],([],(1n,(2n,(3n,(4n,(5n,{==}))))))))
