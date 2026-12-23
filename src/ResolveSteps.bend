import Base
import ./Bits.bend as Bit
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./NameExecution.bend as Names
import ./Names.bend as N
import ./Query.bend as Q
import ./ResolveMachine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

def settle(+t: R.Tables, sym: Nat, owner: Nat, i: Nat) -> S.Value:
  match t:
    case R.Of{data,xs,ys,ts,ss}: L.settle(data,xs,ys,ts,ss,sym,owner,i)

def resume(v: S.Value, t: R.Tables, sym: Nat, owner: Nat) -> S.Value:
  L.resume(v,i => settle(t,sym,owner,i))

def outcome(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, c: Bool) -> S.Value:
  L.pair(True{},data,xs,ys,ts,L.locked(c,ss,sym))

def ending(sign: Cmp, o: Cmp, bad: Bool, a: Bool, b: Bool, +no: S.Value,
           +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +clear: S.Value,
           same: {clear == outcome(data,xs,ys,ts,ss,sym,True{}) : S.Value}) ->
  {R.closing(sign,o,LT{},LT{},bad,a,b,no,L.pair(True{},data,xs,ys,ts,ss),clear) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(Cmp.is_lt(o),Bool.pick(S.Value,bad,no,
     outcome(data,xs,ys,ts,ss,sym,Bool.or(a,b))))) : S.Value}:
  match sign o bad a b:
    case LT{} _ _ _ _: {==}
    case EQ{} EQ{} _ _ _: {==}
    case EQ{} GT{} _ _ _: {==}
    case GT{} EQ{} _ _ _: {==}
    case GT{} GT{} _ _ _: {==}
    case EQ{} LT{} True{} _ _: {==}
    case GT{} LT{} True{} _ _: {==}
    case EQ{} LT{} False{} True{} _: same
    case GT{} LT{} False{} True{} _: same
    case EQ{} LT{} False{} False{} True{}: same
    case GT{} LT{} False{} False{} True{}: same
    case EQ{} LT{} False{} False{} False{}: {==}
    case GT{} LT{} False{} False{} False{}: {==}

def clearing(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat) ->
  {L.pair(True{},data,xs,ys,ts,R.cleared(ss,sym)) == outcome(data,xs,ys,ts,ss,sym,True{}) : S.Value}:
  %Bit.and_not_bits(64n,S.cell(S.row_at(ss,sym),5n),8n) :
    {L.pair(True{},data,xs,ys,ts,S.replaced(ss,sym,5n,_)) == outcome(data,xs,ys,ts,ss,sym,True{}) : S.Value}
  {==}

def settled(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
            +sym: Nat, +owner: Nat, +i: Nat,
            live: {Nat.cmp(sym,S.rows(ss)) == LT{} : Cmp}, owned: {Nat.cmp(owner,S.rows(ts)) == LT{} : Cmp}) ->
  {R.last(R.Of{data,xs,ys,ts,ss},sym,owner,i) == L.settle(data,xs,ys,ts,ss,sym,owner,i) : S.Value}:
  +j = D.wide(i)
  +node = S.row_at(ys,j)
  +kind = S.row_at(ts,owner)
  +after = L.bound(ss,sym,i,S.cell(node,10n))
  +o = Nat.cmp(j,S.rows(ys))
  +sign = Z.compare32(i,0n)
  +bad = Cmp.is_lt(Z.compare32(S.cell(node,10n),0n))
  +a = Nat.is_ne(Bit.masked(64n,S.cell(node,1n),2n),0n)
  +b = Nat.is_ne(Bit.masked(64n,S.cell(kind,5n),4n),0n)
  +no = L.pair(False{},data,xs,ys,ts,ss)
  +plain = L.pair(True{},data,xs,ys,ts,after)
  +clear = L.pair(True{},data,xs,ys,ts,R.cleared(after,sym))
  %Equal.sym(Cmp,Nat.cmp(sym,S.rows(ss)),LT{},live) :
    {R.closing(sign,o,_,Nat.cmp(owner,S.rows(ts)),bad,a,b,no,plain,clear) == L.settle(data,xs,ys,ts,ss,sym,owner,i) : S.Value}
  %Equal.sym(Cmp,Nat.cmp(owner,S.rows(ts)),LT{},owned) :
    {R.closing(sign,o,LT{},_,bad,a,b,no,plain,clear) == L.settle(data,xs,ys,ts,ss,sym,owner,i) : S.Value}
  ending(sign,o,bad,a,b,no,data,xs,ys,ts,after,sym,clear,clearing(data,xs,ys,ts,after,sym))

# The callee may be linked anywhere. Its table view omits the symbols.
def compared(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
             +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat,
             +token: Nat, +id: Nat, +ls: W.Locals, +m: Nat) ->
  {R.compare(R.program(R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4}),token,id,ls,m) ==
   L.spelling(data,xs,id,token) : S.Value}:
  +p = R.program(R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4})
  +extra = R.extra(R.fields(p))
  +ctx : Names.Context = Names.Input{data,xs,id,token,r,d0,h0,d1,h1,m,extra,W.shared(ls)}
  %N.reduced(Nat.is_eq(id,token),data,N.load(xs,id),N.load(xs,token),N.ready(xs,id),N.ready(xs,token)) :
    {R.compare(p,token,id,ls,m) == _ : S.Value}
    Names.correct(ctx)

def applied(v: S.Value, out: S.Value, more: S.Value) -> S.Value:
  S.choose(v,out,more)

def seen(+t: R.Tables, +a: R.Addresses, sym: Nat, owner: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  +r = R.program(t,a)
  R.visited(R.slot(r),i,R.visited(R.slot(r),i,R.ready(r,sym,owner,i,ls)))

def recheck(+t: R.Tables, i: Nat, more: S.Value) -> S.Value:
  +ys = R.nodes(t)
  Q.load(1n,Nat.cmp(D.wide(i),S.rows(ys)),more)

def returned0(+limit: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
              +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat,
              +sym: Nat, +owner: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +ok: Bool, +test: Bool) ->
  {R.after(limit,0n,seen(R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls),R.Of{data,xs,ys,ts,ss},m,S.within(ok,S.bit(test))) ==
   applied(S.within(ok,S.bit(test)),R.last(R.Of{data,xs,ys,ts,ss},sym,owner,i),recheck(R.Of{data,xs,ys,ts,ss},i,S.Fault{})) : S.Value}:
  match ok test:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def returned(+limit: Nat, +n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
             +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat,
             +sym: Nat, +owner: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +ok: Bool, +test: Bool) ->
  {R.after(limit,1n+n,seen(R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls),R.Of{data,xs,ys,ts,ss},m,S.within(ok,S.bit(test))) ==
   applied(S.within(ok,S.bit(test)),R.last(R.Of{data,xs,ys,ts,ss},sym,owner,i),recheck(R.Of{data,xs,ys,ts,ss},i,
     R.again(limit,n,R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,
       seen(R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls),m))) : S.Value}:
  match ok test:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def decide(sign: Cmp, o: Cmp, candidate: Bool, ok: Bool, test: Bool, +i: Nat, +out: S.Value, +a: S.Value, +b: S.Value, +rest: S.Value,
           +t: R.Tables, +sym: Nat, +owner: Nat,
           found: {out == settle(t,sym,owner,i) : S.Value},
           next: {a == resume(rest,t,sym,owner) : S.Value}, skip: {b == resume(rest,t,sym,owner) : S.Value}) ->
  {R.visit(sign,o,candidate,out,applied(S.within(ok,S.bit(test)),out,Q.load(1n,o,a)),b) ==
   resume(L.step(Cmp.is_lt(sign),Cmp.is_lt(o),i,L.visit(candidate,S.within(ok,S.bit(test)),i,rest)),t,sym,owner) : S.Value}:
  match sign o candidate ok test:
    case LT{} _ _ _ _: found
    case EQ{} EQ{} _ _ _: {==}
    case EQ{} GT{} _ _ _: {==}
    case EQ{} LT{} False{} _ _: skip
    case EQ{} LT{} True{} False{} _: {==}
    case EQ{} LT{} True{} True{} True{}: found
    case EQ{} LT{} True{} True{} False{}: next
    case GT{} EQ{} _ _ _: {==}
    case GT{} GT{} _ _ _: {==}
    case GT{} LT{} False{} _ _: skip
    case GT{} LT{} True{} False{} _: {==}
    case GT{} LT{} True{} True{} True{}: found
    case GT{} LT{} True{} True{} False{}: next

def supported(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +id: Nat, +token: Nat) -> Bool:
  N.safe(Nat.is_eq(id,token),S.count(data),N.load(xs,id),N.load(xs,token))

def answer(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +id: Nat, +token: Nat) -> Bool:
  N.answer(Nat.is_eq(id,token),data,N.load(xs,id),N.load(xs,token))

def follow(n: Nat, +t: R.Tables, sym: Nat, i: Nat) -> S.Value:
  match t:
    case R.Of{data,xs,ys,ts,ss}: L.find(n,data,xs,ys,S.cell(S.row_at(ss,sym),0n),i)

# One visit, given what the call returns and what the rest computes.
def visited(+limit: Nat, +n: Nat, +k: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
            +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat,
            +sym: Nat, +owner: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +a: S.Value, +b: S.Value,
            live: {Nat.cmp(sym,S.rows(ss)) == LT{} : Cmp}, owned: {Nat.cmp(owner,S.rows(ts)) == LT{} : Cmp},
            back: @+ok:Bool -> @+test:Bool ->
              {R.after(limit,n,seen(R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls),R.Of{data,xs,ys,ts,ss},m,S.within(ok,S.bit(test))) ==
               applied(S.within(ok,S.bit(test)),R.last(R.Of{data,xs,ys,ts,ss},sym,owner,i),recheck(R.Of{data,xs,ys,ts,ss},i,a)) : S.Value},
            next: {a == resume(follow(k,R.Of{data,xs,ys,ts,ss},sym,S.cell(S.row_at(ys,D.wide(i)),6n)),R.Of{data,xs,ys,ts,ss},sym,owner) : S.Value},
            skip: {b == resume(follow(k,R.Of{data,xs,ys,ts,ss},sym,S.cell(S.row_at(ys,D.wide(i)),6n)),R.Of{data,xs,ys,ts,ss},sym,owner) : S.Value}) ->
  {R.one(limit,n,R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls,m,b) == resume(follow(1n+k,R.Of{data,xs,ys,ts,ss},sym,i),R.Of{data,xs,ys,ts,ss},sym,owner) : S.Value}:
  +t : R.Tables = R.Of{data,xs,ys,ts,ss}
  +node = S.row_at(ys,D.wide(i))
  +token = S.cell(S.row_at(ss,sym),0n)
  +id = D.wide(S.cell(node,3n))
  +ok = supported(data,xs,id,token)
  +test = answer(data,xs,id,token)
  +sign = Z.compare32(i,0n)
  +o = Nat.cmp(D.wide(i),S.rows(ys))
  +out = R.last(t,sym,owner,i)
  +frame = seen(t,R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls)
  +goal = resume(follow(1n+k,t,sym,i),t,sym,owner)
  +call = R.compare(R.program(t,R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4}),token,id,ls,m)
  %Equal.sym(S.Value,call,S.within(ok,S.bit(test)),compared(data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,token,id,ls,m)) :
    {R.visit(sign,o,L.named(node),out,R.after(limit,n,frame,t,m,_),b) == goal : S.Value}
  %Equal.sym(S.Value,R.after(limit,n,frame,t,m,S.within(ok,S.bit(test))),applied(S.within(ok,S.bit(test)),out,Q.load(1n,o,a)),back(ok,test)) :
    {R.visit(sign,o,L.named(node),out,_,b) == goal : S.Value}
  decide(sign,o,L.named(node),ok,test,i,out,a,b,follow(k,t,sym,S.cell(node,6n)),t,sym,owner,
    settled(data,xs,ys,ts,ss,sym,owner,i,live,owned),next,skip)

def simulate(n: Nat, +limit: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
             +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat,
             +sym: Nat, +owner: Nat, +i: Nat, +ls: W.Locals, +m: Nat,
             +live: {Nat.cmp(sym,S.rows(ss)) == LT{} : Cmp}, +owned: {Nat.cmp(owner,S.rows(ts)) == LT{} : Cmp}) ->
  {R.cycle(limit,n,R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls,m) == resume(follow(1n+n,R.Of{data,xs,ys,ts,ss},sym,i),R.Of{data,xs,ys,ts,ss},sym,owner) : S.Value}:
  match n:
    case 0n:
      %visited(limit,0n,0n,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,i,ls,m,S.Fault{},S.Fault{},live,owned,
          +ok => +test => returned0(limit,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,i,ls,m,ok,test),{==},{==}) :
        {R.cycle(limit,0n,R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,owner,i,ls,m) == _ : S.Value}
      R.stop(limit,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,i,ls,m)
    case 1n+ +k:
      +t : R.Tables = R.Of{data,xs,ys,ts,ss}
      +a : R.Addresses = R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4}
      +r1 = R.program(t,a)
      +j = S.cell(S.row_at(ys,D.wide(i)),6n)
      +once = R.visited(R.slot(r1),i,R.ready(r1,sym,owner,i,ls))
      +twice = seen(t,a,sym,owner,i,ls)
      %visited(limit,1n+k,1n+k,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,i,ls,m,
          R.again(limit,k,t,a,sym,owner,i,twice,m),R.again(limit,k,t,a,sym,owner,i,once,m),live,owned,
          +ok => +test => returned(limit,k,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,i,ls,m,ok,test),
          simulate(k,limit,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,j,R.advanced(r1,i,j,twice),m,live,owned),
          simulate(k,limit,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,j,R.advanced(r1,i,j,once),m,live,owned)) :
        {R.cycle(limit,1n+k,t,a,sym,owner,i,ls,m) == _ : S.Value}
      R.step(limit,k,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,i,ls,m)

# The checks before the walk, once each.
def checks(os: Cmp, sp: Cmp, sc: Cmp, op: Cmp, so: Cmp, ot: Cmp, kind: Bool, sd: Cmp, od: Cmp, tag: Bool, public: Bool, small: Cmp,
           yes: S.Value, +no: S.Value, out: S.Value) -> S.Value:
  S.within(Cmp.is_lt(os),L.pending(Bool.or(Cmp.is_lt(sp),Cmp.is_ge(sc)),yes,Cmp.is_lt(op),
    L.owned(Cmp.is_lt(so),Cmp.is_lt(ot),no,L.member(Bool.and(kind,Cmp.is_ge(sd)),Cmp.is_lt(od),
      Bool.and(Bool.and(tag,public),Bool.not(Cmp.is_lt(small))),no,out))))

def opened_small(small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, EQ{}, LT{}, True{}, True{}, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, EQ{}, LT{}, True{}, True{}, small,yes,no,out) : S.Value}:
  match small:
    case LT{}: {==}
    case EQ{}: same
    case GT{}: same


def opened_public(public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, EQ{}, LT{}, True{}, public, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, EQ{}, LT{}, True{}, public, small,yes,no,out) : S.Value}:
  match public:
    case True{}: opened_small(small,yes,no,search,out,same)
    case False{}: {==}


def opened_tag(tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, EQ{}, LT{}, tag, public, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, EQ{}, LT{}, tag, public, small,yes,no,out) : S.Value}:
  match tag:
    case True{}: opened_public(public,small,yes,no,search,out,same)
    case False{}: {==}


def opened_od(od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, EQ{}, od, tag, public, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, EQ{}, od, tag, public, small,yes,no,out) : S.Value}:
  match od:
    case LT{}: opened_tag(tag,public,small,yes,no,search,out,same)
    case EQ{}: {==}
    case GT{}: {==}


def opened_sd(sd: Cmp, +od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, sd, od, tag, public, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, True{}, sd, od, tag, public, small,yes,no,out) : S.Value}:
  match sd:
    case LT{}: {==}
    case EQ{}: opened_od(od,tag,public,small,yes,no,search,out,same)
    case GT{}: opened_od(od,tag,public,small,yes,no,search,out,same)


def opened_kind(kind: Bool, +sd: Cmp, +od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, kind, sd, od, tag, public, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, LT{}, EQ{}, LT{}, kind, sd, od, tag, public, small,yes,no,out) : S.Value}:
  match kind:
    case True{}: opened_sd(sd,od,tag,public,small,yes,no,search,out,same)
    case False{}: {==}


def opened_ot(ot: Cmp, +kind: Bool, +sd: Cmp, +od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {ot == LT{} : Cmp} -> {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, LT{}, EQ{}, ot, kind, sd, od, tag, public, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, LT{}, EQ{}, ot, kind, sd, od, tag, public, small,yes,no,out) : S.Value}:
  match ot:
    case LT{}: opened_kind(kind,sd,od,tag,public,small,yes,no,search,out,same({==}))
    case EQ{}: {==}
    case GT{}: {==}


def opened_so(so: Cmp, +ot: Cmp, +kind: Bool, +sd: Cmp, +od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {ot == LT{} : Cmp} -> {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, LT{}, so, ot, kind, sd, od, tag, public, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, LT{}, so, ot, kind, sd, od, tag, public, small,yes,no,out) : S.Value}:
  match so:
    case LT{}: {==}
    case EQ{}: opened_ot(ot,kind,sd,od,tag,public,small,yes,no,search,out,same)
    case GT{}: opened_ot(ot,kind,sd,od,tag,public,small,yes,no,search,out,same)


def opened_op(op: Cmp, +so: Cmp, +ot: Cmp, +kind: Bool, +sd: Cmp, +od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {ot == LT{} : Cmp} -> {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, LT{}, op, so, ot, kind, sd, od, tag, public, small,yes,no,search) == checks(LT{}, EQ{}, LT{}, op, so, ot, kind, sd, od, tag, public, small,yes,no,out) : S.Value}:
  match op:
    case LT{}: opened_so(so,ot,kind,sd,od,tag,public,small,yes,no,search,out,same)
    case EQ{}: {==}
    case GT{}: {==}


def opened_sc(sc: Cmp, +op: Cmp, +so: Cmp, +ot: Cmp, +kind: Bool, +sd: Cmp, +od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {ot == LT{} : Cmp} -> {search == out : S.Value}) ->
  {R.opening(LT{}, EQ{}, sc, op, so, ot, kind, sd, od, tag, public, small,yes,no,search) == checks(LT{}, EQ{}, sc, op, so, ot, kind, sd, od, tag, public, small,yes,no,out) : S.Value}:
  match sc:
    case LT{}: opened_op(op,so,ot,kind,sd,od,tag,public,small,yes,no,search,out,same)
    case EQ{}: {==}
    case GT{}: {==}


def opened_sp(sp: Cmp, +sc: Cmp, +op: Cmp, +so: Cmp, +ot: Cmp, +kind: Bool, +sd: Cmp, +od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {ot == LT{} : Cmp} -> {search == out : S.Value}) ->
  {R.opening(LT{}, sp, sc, op, so, ot, kind, sd, od, tag, public, small,yes,no,search) == checks(LT{}, sp, sc, op, so, ot, kind, sd, od, tag, public, small,yes,no,out) : S.Value}:
  match sp:
    case LT{}: {==}
    case EQ{}: opened_sc(sc,op,so,ot,kind,sd,od,tag,public,small,yes,no,search,out,same)
    case GT{}: opened_sc(sc,op,so,ot,kind,sd,od,tag,public,small,yes,no,search,out,same)


def opened_os(os: Cmp, +sp: Cmp, +sc: Cmp, +op: Cmp, +so: Cmp, +ot: Cmp, +kind: Bool, +sd: Cmp, +od: Cmp, +tag: Bool, +public: Bool, +small: Cmp, +yes: S.Value, +no: S.Value, +search: S.Value, +out: S.Value, same: {os == LT{} : Cmp} -> {ot == LT{} : Cmp} -> {search == out : S.Value}) ->
  {R.opening(os, sp, sc, op, so, ot, kind, sd, od, tag, public, small,yes,no,search) == checks(os, sp, sc, op, so, ot, kind, sd, od, tag, public, small,yes,no,out) : S.Value}:
  match os:
    case LT{}: opened_sp(sp,sc,op,so,ot,kind,sd,od,tag,public,small,yes,no,search,out,same({==}))
    case EQ{}: {==}
    case GT{}: {==}

def compiled(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
             +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +h3: Nat, +d4: Nat, +h4: Nat, +sym: Nat, +m: Nat) ->
  {R.whole(R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,m) == L.result(data,xs,ys,ts,ss,sym) : S.Value}:
  +t : R.Tables = R.Of{data,xs,ys,ts,ss}
  +a : R.Addresses = R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4}
  +symbol = S.row_at(ss,sym)
  +parent = S.cell(symbol,12n)
  +owner = S.cell(S.row_at(ss,parent),1n)
  +kind = S.row_at(ts,owner)
  +declaration = S.cell(kind,3n)
  +node = S.row_at(ys,declaration)
  +n = S.rows(ys)
  +search = R.search(t,a,sym,m)
  +out = resume(follow(1n+n,t,sym,R.first(t,sym)),t,sym,owner)
  %opened_os(Nat.cmp(sym,S.rows(ss)),Z.compare(parent,0n),Z.compare(S.cell(symbol,13n),0n),Nat.cmp(parent,S.rows(ss)),
      Z.compare(owner,0n),Nat.cmp(owner,S.rows(ts)),L.structure(kind),Z.compare(declaration,0n),Nat.cmp(declaration,n),
      Nat.is_eq(D.wide(S.cell(node,2n)),5n),Nat.is_ne(Bit.single(43n,S.cell(node,1n)),0n),Z.compare(S.cell(kind,7n),0n),
      R.kept(True{},t),R.kept(False{},t),search,out,
      live => owned => simulate(n,1n+n,data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,owner,R.first(t,sym),R.initial(t,a,sym),m,live,owned)) :
    {R.whole(t,a,sym,m) == _ : S.Value}
  R.enter(data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,m)
