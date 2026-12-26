import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as Checks
import ./DirtyList.bend as I
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./ListLinks.bend as Links
import ./Model.bend as M
import ./Requires.bend as Entry
import ./Revision.bend as V
import ./RootKeys.bend as K
import ./RootTables.bend as T
import ./RowPush.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def again(value: S.Value) -> S.Value:
  S.chain(value,+v => v)

def both(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def first(+v: S.Value, +i: Nat, x: Nat) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},
    S.widen32(S.apply(~S.column,S.member(v,1n),S.apply(~S.pair,S.word(i),S.word(4n)))),S.word(x)),
    S.chain(S.update(K.next(S.member(v,181n)),v,181n),+w =>
      again(S.choose(both(both(both(S.member(w,143n),S.binary(S.SignedGt32{},S.Exact{},S.member(w,257n),S.word(0n))),
            S.binary(S.SignedLt{},S.Exact{},S.word(i),S.length(S.member(w,255n)))),
            S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.member(w,255n),S.apply(~S.pair,S.word(i),S.word(0n))),S.member(w,257n))),
          again(S.update(S.bit(True{}),w,258n)),w))),v)

def assign(+v: S.Value, i: Nat, x: Nat) -> S.Value:
  S.update(S.apply(~S.revise,S.member(v,1n),S.apply(~S.pair,S.word(i),
    S.apply(~S.pair,S.word(4n),S.cast32(S.Exact{},S.word(x))))),v,1n)

def field(xs: S.Value, i: Nat, k: Nat) -> S.Value:
  S.apply(~S.column,xs,S.apply(~S.pair,S.word(i),S.word(k)))

# The callee guard runs after its arguments have been evaluated. The
# receiver is shared between the ordinary and checked executions.
def notify(check: Bool, +v: S.Value, +i: Nat) -> S.Value:
  +roots = S.member(v,1n)
  +flags = field(roots,i,16n)
  +mask = S.word(2n)
  +global = both(S.invert(S.member(v,143n)),S.binary(S.Eq{},S.Exact{},field(roots,i,1n),S.word(0n)))
  +local = S.binary(S.SignedLt32{},S.Exact{},field(roots,i,13n),S.word(0n))
  +clear = S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},flags,mask),S.word(0n))
  +changed = S.binary(S.Ne{},S.Exact{},field(roots,i,5n),field(roots,i,4n))
  +raised = S.binary(S.BitOr{8n},S.Exact{},flags,mask)
  +marked = S.apply(~S.revise,roots,S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(16n),raised)))
  +item = R.cons(S.cast32(S.Exact{},S.word(i)),R.empty())
  +push = S.chain(S.update(marked,v,1n),+w => again(S.update(S.apply(~S.push_row,S.member(w,249n),item),w,249n)))
  +out = S.choose(both(both(both(global,local),clear),changed),push,v)
  S.seq(v,S.choose(S.bit(check),S.choose(both(S.binary(S.Lt{},S.Exact{},S.word(i),S.length(roots)),
    S.bit(K.fit(i))),out,S.Fault{}),out))

def grow(+v: S.Value, +i: Nat) -> S.Value:
  +old = S.member(v,67n)
  S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(old),S.word(i)),
    again(S.update(S.apply(~S.fit,old,S.apply(~S.pair,K.next(S.word(i)),R.cons(S.word(0n),R.empty()))),v,67n)),v)

def stamp(+v: S.Value, i: Nat) -> S.Value:
  S.chain(S.update(K.next(S.member(v,66n)),v,66n),+w =>
    again(S.update(S.apply(~S.revise,S.member(w,67n),
      S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),S.member(w,66n)))),w,67n)))

def last(value: S.Value, +i: Nat) -> S.Value:
  S.chain(value,+r => S.chain(grow(r,i),+s => stamp(s,i)))

def after(check: Bool, value: S.Value, +i: Nat, x: Nat) -> S.Value:
  S.chain(value,+v => S.chain(assign(v,i,x),+w => last(notify(check,w,i),i)))

def run(check: Bool, v: S.Value, +i: Nat, +x: Nat) -> S.Value:
  after(check,first(v,i,x),i,x)

def exact(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
          +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, +x: Nat) ->
  {M.run(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x) ==
   run(False{},S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},S.bits64(i),S.bits64(x)) : S.Value}:
  {==}

def enforced(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
             +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, +x: Nat) ->
  {G.eval(Checks.enforce(C.tree(),Entry.rules()),C.inputs(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),S.Exact{}) ==
   run(True{},S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},S.bits64(i),S.bits64(x)) : S.Value}:
  {==}

# The keys fit the two casts. The length test on the last sum also
# establishes that its exact computation succeeds.
def Facts(+xs: Rows(), +clock: Nat, +stamps: Rows(), +epoch: Nat, +reads: Rows(), +i: Nat, +x: Nat) -> Type:
  {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} & {K.fit(i) == True{} : Bool} & {K.fit(x) == True{} : Bool} &
  {Z.high(63n,i) == False{} : Bool} & {Z.high(63n,S.rows(reads)) == False{} : Bool} &
  {K.safe(epoch) == True{} : Bool} & {K.safe(clock) == True{} : Bool} & K.Facts(stamps,i)

def enabled(+b: Bool, +v: S.Value, p: {b == True{} : Bool} & {v == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  (a,rest) = p
  a

def passed(+b: Bool, +v: S.Value, p: {b == True{} : Bool} & {v == S.bit(True{}) : S.Value}) -> {v == S.bit(True{}) : S.Value}:
  (a,rest) = p
  rest

def facts(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
          +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, +x: Nat,
          +ok: {G.eval(Entry.entry(),C.inputs(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Facts(xs,clock,stamps,epoch,reads,S.bits64(i),S.bits64(x)):
  +j = S.bits64(i)
  +y = S.bits64(x)
  +n = S.rows(reads)
  +positive = Cmp.is_ge(Z.compare(j,0n))
  +short = Cmp.is_ge(Z.compare(n,0n))
  +a = K.pass(stamps,S.word(j))
  +b = both(S.bit(K.safe(clock)),a)
  +c = both(S.bit(K.safe(epoch)),b)
  +d = both(S.bit(short),c)
  +e = both(S.bit(positive),d)
  +f = both(S.bit(K.fit(y)),e)
  +g = both(S.bit(K.fit(j)),f)
  inside = enabled(Nat.is_lt(j,S.rows(xs)),g,K.split(Nat.is_lt(j,S.rows(xs)),g,ok))
  +ok1 = passed(Nat.is_lt(j,S.rows(xs)),g,K.split(Nat.is_lt(j,S.rows(xs)),g,ok))
  small = enabled(K.fit(j),f,K.split(K.fit(j),f,ok1))
  +ok2 = passed(K.fit(j),f,K.split(K.fit(j),f,ok1))
  value = enabled(K.fit(y),e,K.split(K.fit(y),e,ok2))
  +ok3 = passed(K.fit(y),e,K.split(K.fit(y),e,ok2))
  sign = enabled(positive,d,K.split(positive,d,ok3))
  +ok4 = passed(positive,d,K.split(positive,d,ok3))
  size = enabled(short,c,K.split(short,c,ok4))
  +ok5 = passed(short,c,K.split(short,c,ok4))
  inc = enabled(K.safe(epoch),b,K.split(K.safe(epoch),b,ok5))
  +ok6 = passed(K.safe(epoch),b,K.split(K.safe(epoch),b,ok5))
  more = enabled(K.safe(clock),a,K.split(K.safe(clock),a,ok6))
  +ok7 = passed(K.safe(clock),a,K.split(K.safe(clock),a,ok6))
  (inside,(small,(value,(K.positive(Z.high(63n,j),j,sign),(K.positive(Z.high(63n,n),n,size),(inc,(more,K.facts(stamps,j,ok7))))))))

def increment(+n: Nat, safe: {K.safe(n) == True{} : Bool}) ->
  {K.next(S.word(n)) == S.word(L.next(n)) : S.Value}:
  %Equal.sym(Bool,K.safe(n),True{},safe) : {S.checked(_,L.next(n)) == S.word(L.next(n)) : S.Value}
  {==}

def edit(+xs: Rows(), +i: Nat, +k: Nat, +x: Nat, here: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {S.set_row(xs,i,k,x) == S.table(S.replaced(xs,i,k,x)) : S.Value}:
  +out = S.table(S.replaced(xs,i,k,x))
  %Equal.sym(S.Value,S.set_row(xs,i,k,x),S.within(Nat.is_lt(i,S.rows(xs)),out),Links.edit(xs,i,k,x)) :
    {_ == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},here) : {S.within(_,out) == out : S.Value}
  {==}

def assigned(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
             +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, +x: Nat,
             here: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, fitted: {K.fit(x) == True{} : Bool}) ->
  {assign(S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},i,x) ==
   S.Good{L.record(S.replaced(xs,i,4n,B.low(32n,x)),clock,stamps,discovery,epoch,list,reads,act,dirty)} : S.Value}:
  +v : S.Value = S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)}
  +y = B.low(32n,x)
  +out : S.Value = S.Good{L.record(S.replaced(xs,i,4n,y),clock,stamps,discovery,epoch,list,reads,act,dirty)}
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(x)),S.word(y),K.cast(x,fitted)) :
    {S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(4n),_))),v,1n) == out : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,4n,y),S.table(S.replaced(xs,i,4n,y)),edit(xs,i,4n,y,here)) :
    {S.update(_,v,1n) == out : S.Value}
  {==}

def zero() -> List<&2,S.Cell>:
  [S.Scalar{0n}]

def extend(+ys: List<&2,List<&2,Nat>>, n: Nat) -> List<&2,List<&2,Nat>>:
  S.join_rows(ys,S.repeated_cells(S.shortfall(S.rows(ys),n),zero()))

def filled(+ys: List<&2,List<&2,Nat>>, +n: Nat,
           +small: {Z.high(32n,n) == False{} : Bool}, more: {Nat.is_lt(S.rows(ys),n) == True{} : Bool}) ->
  {S.fit_rows(ys,n,zero()) == S.table(extend(ys,n)) : S.Value}:
  +out = S.table(extend(ys,n))
  +fit = B.low(32n,n)
  +end = S.choose(S.bit(Nat.is_gt(fit,S.rows(ys))),S.longer_rows(ys,S.shortfall(S.rows(ys),fit),zero()),S.table(S.kept_rows(fit,ys)))
  %Equal.sym(Bool,Z.high(63n,n),False{},E.above(31n,32n,n,small)) :
    {S.within(Bool.not(_),S.within(Bool.not(Z.high(32n,n)),end)) == out : S.Value}
  %Equal.sym(Bool,Z.high(32n,n),False{},small) : {S.within(Bool.not(_),end) == out : S.Value}
  %Equal.sym(Nat,fit,n,E.bits(32n,n,small)) :
    {S.choose(S.bit(Nat.is_gt(_,S.rows(ys))),S.longer_rows(ys,S.shortfall(S.rows(ys),_),zero()),S.table(S.kept_rows(_,ys))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_gt(n,S.rows(ys)),True{},
    Equal.trans(Bool,Nat.is_gt(n,S.rows(ys)),Nat.is_lt(S.rows(ys),n),True{},E.flipped(S.rows(ys),n),more)) :
    {S.choose(S.bit(_),out,S.table(S.kept_rows(n,ys))) == out : S.Value}
  {==}

def ensure(+old: S.Value, grown: S.Value, need: Bool) -> S.Value:
  S.choose(S.bit(need),again(S.update(grown,old,67n)),old)

def resized(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
            +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, here: Bool,
            same: {Nat.is_lt(i,S.rows(stamps)) == here : Bool},
            low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {ensure(S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},S.fit_rows(stamps,1n+i,zero()),Bool.not(here)) ==
   S.Good{L.record(xs,clock,Bool.pick(Rows(),here,stamps,extend(stamps,1n+i)),discovery,epoch,list,reads,act,dirty)} : S.Value}:
  match here:
    case True{}: {==}
    case False{}:
      +v : S.Value = S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)}
      +zs = extend(stamps,1n+i)
      +out : S.Value = S.Good{L.record(xs,clock,zs,discovery,epoch,list,reads,act,dirty)}
      %Equal.sym(S.Value,S.fit_rows(stamps,1n+i,zero()),S.table(zs),filled(stamps,1n+i,low,E.beyond(S.rows(stamps),i,same))) :
        {ensure(v,_,True{}) == out : S.Value}
      {==}

def enough(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
           +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, +sign: {Z.high(63n,i) == False{} : Bool}, allowed: K.Facts(stamps,i)) ->
  {grow(S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},i) ==
   S.Good{L.record(xs,clock,T.extended(zero(),stamps,i),discovery,epoch,list,reads,act,dirty)} : S.Value}:
  (long,limits) = allowed
  (safe,low) = limits
  +v : S.Value = S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)}
  +out : S.Value = S.Good{L.record(xs,clock,T.extended(zero(),stamps,i),discovery,epoch,list,reads,act,dirty)}
  +n = S.rows(stamps)
  +need = Cmp.is_le(Z.compare(n,i))
  +next = L.next(i)
  +same = E.successor(63n,i,sign)
  +request = S.fit_rows(stamps,1n+i,zero())
  %Equal.sym(S.Value,K.next(S.word(i)),S.word(next),increment(i,safe)) :
    {ensure(v,S.apply(~S.fit,S.table(stamps),S.apply(~S.pair,_,R.cons(S.word(0n),R.empty()))),need) == out : S.Value}
  %Equal.sym(Nat,next,1n+i,same) : {ensure(v,S.fit_rows(stamps,_,zero()),need) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,n),False{},long) : {ensure(v,request,Cmp.is_le(Z.order(_,Z.high(63n,i),n,i))) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) : {ensure(v,request,Cmp.is_le(Z.order(False{},_,n,i))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(n,i),Bool.not(Nat.is_lt(i,n)),E.reversed(n,i)) : {ensure(v,request,_) == out : S.Value}
  resized(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,Nat.is_lt(i,n),{==},%same : {Z.high(32n,_) == False{} : Bool} low)

def stamped(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
            +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, safe: {K.safe(clock) == True{} : Bool},
            here: {Nat.is_lt(i,S.rows(stamps)) == True{} : Bool}) ->
  {stamp(S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},i) ==
   S.Good{L.record(xs,L.next(clock),S.replaced(stamps,i,0n,L.next(clock)),discovery,epoch,list,reads,act,dirty)} : S.Value}:
  +plus = L.next(clock)
  +zs = S.replaced(stamps,i,0n,plus)
  +old : S.Value = S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)}
  +new : S.Value = S.Good{L.record(xs,plus,stamps,discovery,epoch,list,reads,act,dirty)}
  +out : S.Value = S.Good{L.record(xs,plus,zs,discovery,epoch,list,reads,act,dirty)}
  %Equal.sym(S.Value,K.next(S.word(clock)),S.word(plus),increment(clock,safe)) :
    {S.chain(S.update(_,old,66n),+w => again(S.update(S.apply(~S.revise,S.member(w,67n),
      S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),S.member(w,66n)))),w,67n))) == out : S.Value}
  %Equal.sym(S.Value,S.set_row(stamps,i,0n,plus),S.table(zs),edit(stamps,i,0n,plus,here)) :
    {again(S.update(_,new,67n)) == out : S.Value}
  {==}

def finished(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
             +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, sign: {Z.high(63n,i) == False{} : Bool},
             allowed: K.Facts(stamps,i), safe: {K.safe(clock) == True{} : Bool}) ->
  {last(S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},i) ==
   S.Good{L.record(xs,L.next(clock),T.written(zero(),stamps,i,L.next(clock)),discovery,epoch,list,reads,act,dirty)} : S.Value}:
  +zs = T.extended(zero(),stamps,i)
  +v : S.Value = S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)}
  +w : S.Value = S.Good{L.record(xs,clock,zs,discovery,epoch,list,reads,act,dirty)}
  +out : S.Value = S.Good{L.record(xs,L.next(clock),T.written(zero(),stamps,i,L.next(clock)),discovery,epoch,list,reads,act,dirty)}
  %Equal.sym(S.Value,grow(v,i),w,enough(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,sign,allowed)) :
    {S.chain(_,+r => stamp(r,i)) == out : S.Value}
  stamped(xs,clock,zs,discovery,epoch,list,reads,act,dirty,i,safe,T.bounded(zero(),stamps,i))

# The call receives the revised roots, but the edit cannot invalidate
# its index. Check the inserted guard as well as the ordinary call.
def gate(check: Bool, +here: Bool, +fits: Bool, +answer: S.Value,
         inside: {here == True{} : Bool}, small: {fits == True{} : Bool}) ->
  {S.choose(S.bit(check),S.choose(both(S.bit(here),S.bit(fits)),answer,S.Fault{}),answer) == answer : S.Value}:
  match check:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,here,True{},inside) : {S.choose(both(S.bit(_),S.bit(fits)),answer,S.Fault{}) == answer : S.Value}
      %Equal.sym(Bool,fits,True{},small) : {S.choose(S.bit(_),answer,S.Fault{}) == answer : S.Value}
      {==}

def push(v: S.Value, set: S.Value, item: S.Value) -> S.Value:
  S.chain(S.update(set,v,1n),+w => again(S.update(S.apply(~S.push_row,S.member(w,249n),R.cons(item,R.empty())),w,249n)))

def recorded(+xs: Rows(), +clock: Nat, +stamps: Rows(), +epoch: Nat, +list: Rows(),
             +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat,
             inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, small: {K.fit(i) == True{} : Bool}) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.Good{L.record(L.flagged(xs,i),clock,stamps,False{},epoch,I.appended(list,i),reads,act,dirty)}) ==
   push(S.Good{L.record(xs,clock,stamps,False{},epoch,list,reads,act,dirty)},
        I.raise(Nat.is_lt(i,S.rows(xs)),xs,i,16n,I.column(xs,i,16n)),S.cast32(S.Exact{},S.word(i))) : S.Value}:
  +old : S.Value = S.Good{L.record(xs,clock,stamps,False{},epoch,list,reads,act,dirty)}
  +next : S.Value = S.Good{L.record(L.flagged(xs,i),clock,stamps,False{},epoch,I.appended(list,i),reads,act,dirty)}
  +here = Nat.is_lt(i,S.rows(xs))
  +flags = I.column(xs,i,16n)
  +item = S.word(B.low(32n,i))
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(i)),item,K.cast(i,small)) :
    {S.within(here,next) == push(old,I.raise(here,xs,i,16n,flags),_) : S.Value}
  %I.raises(xs,i,16n,flags) : {S.within(here,next) == push(old,_,item) : S.Value}
  %Equal.sym(Bool,here,True{},inside) : {S.within(_,next) == push(old,S.within(_,S.table(L.flagged(xs,i))),item) : S.Value}
  {==}

def noticed(+xs: Rows(), +clock: Nat, +stamps: Rows(), discovery: Bool, +epoch: Nat, +list: Rows(),
            +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat,
            +inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, small: {K.fit(i) == True{} : Bool}) ->
  {M.callee0(S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},S.word(i)) ==
   S.Good{Bool.pick(S.Atom,L.publish(discovery,xs,i),
     L.record(L.flagged(xs,i),clock,stamps,discovery,epoch,I.appended(list,i),reads,act,dirty),
     L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty))} : S.Value}:
  match discovery:
    case True{}: {==}
    case False{}:
      +hit = Nat.is_lt(i,S.rows(xs))
      +flags = I.column(xs,i,16n)
      +frame = I.column(xs,i,13n)
      +old = L.record(xs,clock,stamps,False{},epoch,list,reads,act,dirty)
      +new = L.record(L.flagged(xs,i),clock,stamps,False{},epoch,I.appended(list,i),reads,act,dirty)
      I.result_in(hit,I.column(xs,i,1n),I.sign(frame),Nat.is_eq(B.masked(8n,flags,2n),0n),I.column(xs,i,4n),I.column(xs,i,5n),new,old,
        S.binary(S.SignedLt32{},S.Exact{},S.within(hit,S.word(frame)),S.word(0n)),
        S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},S.within(hit,S.word(flags)),S.word(2n)),S.word(0n)),
        push(S.Good{old},I.raise(hit,xs,i,16n,flags),S.cast32(S.Exact{},S.word(i))),
        I.negative(hit,frame),I.masked(hit,flags,2n),recorded(xs,clock,stamps,epoch,list,reads,act,dirty,i,inside,small),inside)

def chosen(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
           +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, add: Bool, sign: {Z.high(63n,i) == False{} : Bool},
           allowed: K.Facts(stamps,i), safe: {K.safe(clock) == True{} : Bool}) ->
  {last(S.Good{Bool.pick(S.Atom,add,
     L.record(L.flagged(xs,i),clock,stamps,discovery,epoch,I.appended(list,i),reads,act,dirty),
     L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty))},i) ==
   S.Good{L.record(Bool.pick(Rows(),add,L.flagged(xs,i),xs),L.next(clock),T.written(zero(),stamps,i,L.next(clock)),
     discovery,epoch,Bool.pick(Rows(),add,I.appended(list,i),list),reads,act,dirty)} : S.Value}:
  match add:
    case True{}: finished(L.flagged(xs,i),clock,stamps,discovery,epoch,I.appended(list,i),reads,act,dirty,i,sign,allowed,safe)
    case False{}: finished(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,sign,allowed,safe)

def published(check: Bool, +xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
              +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat,
              +inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, +small: {K.fit(i) == True{} : Bool},
              sign: {Z.high(63n,i) == False{} : Bool}, allowed: K.Facts(stamps,i), safe: {K.safe(clock) == True{} : Bool}) ->
  {last(notify(check,S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},i),i) ==
   S.Good{L.finish(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i)} : S.Value}:
  +old = L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)
  +new = L.record(L.flagged(xs,i),clock,stamps,discovery,epoch,I.appended(list,i),reads,act,dirty)
  +add = L.publish(discovery,xs,i)
  +ordinary = M.callee0(S.Good{old},S.word(i))
  +out : S.Value = S.Good{L.finish(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i)}
  %Equal.sym(S.Value,notify(check,S.Good{old},i),ordinary,gate(check,Nat.is_lt(i,S.rows(xs)),K.fit(i),ordinary,inside,small)) :
    {last(_,i) == out : S.Value}
  %Equal.sym(S.Value,ordinary,S.Good{Bool.pick(S.Atom,add,new,old)},noticed(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,inside,small)) :
    {last(_,i) == out : S.Value}
  chosen(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,add,sign,allowed,safe)

# A failed range check masks the read. Neither a missing row nor
# equality of two zeroes from an inactive observer can dirty the class.
def guard(go: Bool, positive: Bool, range: Bool, here: Bool, cell: Nat, +act: Nat) -> S.Value:
  both(both(both(S.bit(go),S.bit(positive)),S.bit(range)),
    S.binary(S.Eq{},S.Exact{},S.within(here,S.word(cell)),S.word(act)))

def seen(go: Bool, positive: Bool, here: Bool, +cell: Nat, +act: Nat) ->
  {guard(go,positive,here,here,cell,act) ==
   S.bit(Bool.and(Bool.and(Bool.and(go,positive),here),Nat.is_eq(cell,act))) : S.Value}:
  match go:
    case False{}: {==}
    case True{}:
      match positive:
        case False{}: {==}
        case True{}:
          match here:
            case False{}: {==}
            case True{}: {==}

def watching(+discovery: Bool, +reads: Rows(), +act: Nat, +i: Nat,
             sign: {Z.high(63n,i) == False{} : Bool}, size: {Z.high(63n,S.rows(reads)) == False{} : Bool}) ->
  {guard(discovery,Cmp.is_gt(Z.compare32(act,0n)),Cmp.is_lt(Z.compare(i,S.rows(reads))),Nat.is_lt(i,S.rows(reads)),I.column(reads,i,0n),act) ==
   S.bit(L.seen(discovery,reads,act,i)) : S.Value}:
  +n = S.rows(reads)
  +a = Cmp.is_gt(Z.compare32(act,0n))
  +cell = I.column(reads,i,0n)
  +out = S.bit(L.seen(discovery,reads,act,i))
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) :
    {guard(discovery,a,Cmp.is_lt(Z.order(_,Z.high(63n,n),i,n)),Nat.is_lt(i,n),cell,act) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,n),False{},size) :
    {guard(discovery,a,Cmp.is_lt(Z.order(False{},_,i,n)),Nat.is_lt(i,n),cell,act) == out : S.Value}
  seen(discovery,a,Nat.is_lt(i,n),cell,act)

def select(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
           +reads: Rows(), +act: Nat, +dirty: Bool, changed: Bool, read: Bool) ->
  {S.choose(S.bit(changed),again(S.choose(S.bit(read),
     again(S.Good{L.record(xs,clock,stamps,discovery,L.next(epoch),list,reads,act,True{})}),
     S.Good{L.record(xs,clock,stamps,discovery,L.next(epoch),list,reads,act,dirty)})),
     S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)}) ==
   S.Good{L.record(xs,clock,stamps,discovery,Bool.pick(Nat,changed,L.next(epoch),epoch),
     list,reads,act,Bool.or(Bool.and(changed,read),dirty))} : S.Value}:
  match changed:
    case False{}: {==}
    case True{}:
      match read:
        case True{}: {==}
        case False{}: {==}

def observed(+xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
             +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, +x: Nat,
             inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, sign: {Z.high(63n,i) == False{} : Bool},
             size: {Z.high(63n,S.rows(reads)) == False{} : Bool}, safe: {K.safe(epoch) == True{} : Bool}) ->
  {first(S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},i,x) ==
   S.Good{L.record(xs,clock,stamps,discovery,Bool.pick(Nat,L.changed(xs,i,x),L.next(epoch),epoch),
     list,reads,act,Bool.or(Bool.and(L.changed(xs,i,x),L.seen(discovery,reads,act,i)),dirty))} : S.Value}:
  +old : S.Value = S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)}
  +next : S.Value = S.Good{L.record(xs,clock,stamps,discovery,L.next(epoch),list,reads,act,dirty)}
  +marked : S.Value = S.Good{L.record(xs,clock,stamps,discovery,L.next(epoch),list,reads,act,True{})}
  +change = L.changed(xs,i,x)
  +read = L.seen(discovery,reads,act,i)
  +out : S.Value = S.Good{L.record(xs,clock,stamps,discovery,Bool.pick(Nat,change,L.next(epoch),epoch),
    list,reads,act,Bool.or(Bool.and(change,read),dirty))}
  +n = S.rows(reads)
  +a = Cmp.is_gt(Z.compare32(act,0n))
  +cell = I.column(reads,i,0n)
  +active = guard(discovery,a,Cmp.is_lt(Z.compare(i,n)),Nat.is_lt(i,n),cell,act)
  %Equal.sym(S.Value,K.next(S.word(epoch)),S.word(L.next(epoch)),increment(epoch,safe)) :
    {S.choose(S.binary(S.Ne{},S.Exact{},S.widen32(S.within(Nat.is_lt(i,S.rows(xs)),S.word(I.column(xs,i,4n)))),S.word(x)),
      S.chain(S.update(_,old,181n),+w => again(S.choose(both(both(both(S.member(w,143n),S.binary(S.SignedGt32{},S.Exact{},S.member(w,257n),S.word(0n))),
            S.binary(S.SignedLt{},S.Exact{},S.word(i),S.length(S.member(w,255n)))),
            S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.member(w,255n),S.apply(~S.pair,S.word(i),S.word(0n))),S.member(w,257n))),
          again(S.update(S.bit(True{}),w,258n)),w))),old) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
    {S.choose(S.binary(S.Ne{},S.Exact{},S.widen32(S.within(_,S.word(I.column(xs,i,4n)))),S.word(x)),
      again(S.choose(active,again(marked),next)),old) == out : S.Value}
  %Equal.sym(S.Value,active,S.bit(read),watching(discovery,reads,act,i,sign,size)) :
    {S.choose(S.bit(change),again(S.choose(_,again(marked),next)),old) == out : S.Value}
  select(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,change,read)

def success(+check: Bool, +xs: Rows(), +clock: Nat, +stamps: Rows(), +discovery: Bool, +epoch: Nat, +list: Rows(),
            +reads: Rows(), +act: Nat, +dirty: Bool, +i: Nat, +x: Nat, data: Facts(xs,clock,stamps,epoch,reads,i,x)) ->
  {run(check,S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},i,x) ==
   S.Good{L.final(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x)} : S.Value}:
  (inside,b) = data
  (small,c) = b
  (value,d) = c
  (sign,e) = d
  (size,f) = e
  (inc,g) = f
  (more,allowed) = g
  +inside = inside
  +sign = sign
  +changed = L.changed(xs,i,x)
  +later = Bool.pick(Nat,changed,L.next(epoch),epoch)
  +mark = Bool.or(Bool.and(changed,L.seen(discovery,reads,act,i)),dirty)
  +ys = S.replaced(xs,i,4n,B.low(32n,x))
  +old : S.Value = S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)}
  +next : S.Value = S.Good{L.record(xs,clock,stamps,discovery,later,list,reads,act,mark)}
  +saved : S.Value = S.Good{L.record(ys,clock,stamps,discovery,later,list,reads,act,mark)}
  +out : S.Value = S.Good{L.final(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x)}
  %Equal.sym(S.Value,first(old,i,x),next,observed(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x,inside,sign,size,inc)) :
    {after(check,_,i,x) == out : S.Value}
  %Equal.sym(S.Value,assign(next,i,x),saved,assigned(xs,clock,stamps,discovery,later,list,reads,act,mark,i,x,inside,value)) :
    {S.chain(_,+w => last(notify(check,w,i),i)) == out : S.Value}
  published(check,ys,clock,stamps,discovery,later,list,reads,act,mark,i,V.length(xs,i,4n,B.low(32n,x),inside),small,sign,allowed,more)

def L.contents(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x,ok):
  +xs = xs
  +clock = clock
  +stamps = stamps
  +discovery = discovery
  +epoch = epoch
  +list = list
  +reads = reads
  +act = act
  +dirty = dirty
  +i = i
  +x = x
  Equal.trans(S.Value,M.run(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),
    run(False{},S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},S.bits64(i),S.bits64(x)),
    S.Good{L.final(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,S.bits64(i),S.bits64(x))},
    exact(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),
    success(False{},xs,clock,stamps,discovery,epoch,list,reads,act,dirty,S.bits64(i),S.bits64(x),facts(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x,ok)))

def Safety.total(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x,ok):
  +xs = xs
  +clock = clock
  +stamps = stamps
  +discovery = discovery
  +epoch = epoch
  +list = list
  +reads = reads
  +act = act
  +dirty = dirty
  +i = i
  +x = x
  (L.final(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,S.bits64(i),S.bits64(x)),L.contents(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x,ok))

def Safety.calls(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x,ok):
  +xs = xs
  +clock = clock
  +stamps = stamps
  +discovery = discovery
  +epoch = epoch
  +list = list
  +reads = reads
  +act = act
  +dirty = dirty
  +i = i
  +x = x
  +ok = ok
  %Equal.sym(S.Value,M.run(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),
    S.Good{L.final(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,S.bits64(i),S.bits64(x))},
    L.contents(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x,ok)) :
    {G.eval(Checks.enforce(C.tree(),Entry.rules()),C.inputs(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),S.Exact{}) == _ : S.Value}
  Equal.trans(S.Value,G.eval(Checks.enforce(C.tree(),Entry.rules()),C.inputs(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),S.Exact{}),
    run(True{},S.Good{L.record(xs,clock,stamps,discovery,epoch,list,reads,act,dirty)},S.bits64(i),S.bits64(x)),
    S.Good{L.final(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,S.bits64(i),S.bits64(x))},
    enforced(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),
    success(True{},xs,clock,stamps,discovery,epoch,list,reads,act,dirty,S.bits64(i),S.bits64(x),facts(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x,ok)))

def Safety.satisfiable():
  ([[0n],[0n]],(0n,([],(False{},(0n,([],([],(1n,(False{},(1n,(0n,{==})))))))))))
