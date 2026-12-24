import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Token.bend as Tk
import ./ListLinks.bend as L
import ./RowSlot.bend as R
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Req
import ./FactRow.bend as Q
import ./FactRowSource.bend as V
import ./FactRowTree.bend as X

# The entry condition follows the same slots as the function. It holds
# only if the probe ends and every read, sum and store after it is fine.
def Total(v: S.Value) -> Type:
  &answer:S.Atom -> {v == S.Good{answer} : S.Value}

def Holds(v: S.Value) -> Data:
  {v == S.bit(True{}) : S.Value}

def lost(-v: S.Value, no: Holds(S.Fault{})) -> Total(v):
  Empty.absurd(Total(v),Tk.yes(S.Fault{},no))

def wrong(-v: S.Value, no: Holds(S.bit(False{}))) -> Total(v):
  Empty.absurd(Total(v),Tk.yes(S.bit(False{}),no))

# A checked sum equals itself unless it overflows.
def defined(+v: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,v)

def fine(+x: S.Value, +d: S.Value) -> S.Value:
  defined(S.calculate_at(31n,S.Plus{},False{},S.Exact{},x,d))

def room(+n: S.Value, +len: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},n,len),S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},n,len),
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),n)),n),S.calculate(S.Plus{},True{},S.Exact{},n,S.word(1n)))))

# One visit of the condition.
def check(+r: S.Value, +s: S.Value, +a: S.Value, +d: S.Value, more: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe32{},S.Exact{},s,S.word(0n)),
    S.choose(S.bind(S.widen32(s),+w => S.binary(S.Eq{},S.Exact{},V.cell(r,5n,w,0n),a)),
      S.bind(S.widen32(s),+w => fine(V.cell(r,5n,w,2n),d)),more),
    room(S.member(r,15n),S.length(S.member(r,5n))))

def walk(t: G.Expr) -> G.Expr:
  match t:
    case G.If{_,_,G.Let{_,_,w}}: w
    case _: G.Abort{}

def eval(n: Nat, +e: G.Env, +v: S.Value) -> S.Value:
  +w = walk(Req.entry())
  G.execute(G.walk(n,4n,X.part(w,0n),X.part(w,1n),X.part(w,2n),X.part(w,3n),X.part(w,4n)),G.Bind{4n,v,e},S.Exact{})

def step(+r: S.Value, +v: S.Value) -> S.Value:
  S.binary(S.BitAnd{64n},S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),
    S.calculate(S.Minus{},False{},S.Exact{},S.length(S.member(r,6n)),S.word(1n)))

def unfolded(+n: Nat, +e: G.Env, +v: S.Value) ->
  {eval(1n+n,e,v) == check(G.lookup(e,0n),V.cell(G.lookup(e,0n),6n,v,0n),G.lookup(e,1n),G.lookup(e,3n),
     S.bind(step(G.lookup(e,0n),v),+u => eval(n,G.Bind{4n,v,e},u))) : S.Value}:
  {==}

def direct(+t: Q.Facts, +k: Q.Sought) -> S.Value:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      S.binary(S.And{},S.Exact{},S.bit(Nat.is_lt(a,S.rows(xs))),fine(V.cell(Q.record(Q.Facts{xs,ys,zs,n,o}),3n,S.word(a),1n),S.word(d)))

def last(+t: Q.Facts) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},S.word(Q.slots(t)),S.word(1n))

# Writing one cell keeps the next cell of the row.
def neighbour(row: List<&2,Nat>, +c: Nat, +v: Nat) -> {S.cell(S.set_cell(row,c,v),1n+c) == S.cell(row,1n+c) : Nat}:
  match row c:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: neighbour(Nil{},n,v)
    case h <> t 0n: {==}
    case h <> t 1n+n: neighbour(t,n,v)

def beside(+xs: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +v: Nat) ->
  {S.cell(S.row_at(S.replaced(xs,i,c,v),i),1n+c) == S.cell(S.row_at(xs,i),1n+c) : Nat}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: neighbour(h,c,v)
    case h <> t 1n+n: beside(t,n,c,v)

def settled(ok: Bool, +s: Nat, sum: Holds(defined(S.checked(ok,s)))) -> {S.checked(ok,s) == S.word(s) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: Empty.absurd({S.Fault{} == S.word(s) : S.Value},Tk.yes(S.Fault{},sum))

def added(+x: Nat, +d: Nat, sum: Holds(fine(S.word(x),S.word(d)))) ->
  {S.calculate_at(31n,S.Plus{},False{},S.Exact{},S.word(x),S.word(d)) == S.word(S.sum(32n,x,d)) : S.Value}:
  settled(S.safe(S.Plus{},31n,x,d),S.sum(32n,x,d),sum)

# The table after both sums.
def after(+xs: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +f: Nat, +d: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(Q.flagged(xs,i,c,f),i,1n+c,S.sum(32n,S.cell(S.row_at(xs,i),1n+c),d))

def merged(+xs: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +f: Nat, +d: Nat, +inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
           sum: Holds(fine(S.word(S.cell(S.row_at(xs,i),1n+c)),S.word(d)))) ->
  {Q.merged(xs,i,c,f,d,S.Exact{}) == S.table(after(xs,i,c,f,d)) : S.Value}:
  +x = S.cell(S.row_at(xs,i),1n+c)
  +ts = Q.flagged(xs,i,c,f)
  +v = Q.either(S.cell(S.row_at(xs,i),c),f)
  +end = S.table(after(xs,i,c,f,d))
  +still : {Nat.is_lt(i,S.rows(ts)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(ts),S.rows(xs),R.size(xs,i,c,v)) : {Nat.is_lt(i,_) == True{} : Bool} inside
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.within(_,Q.stored(ts,i,1n+c,Q.added(ts,i,1n+c,d,S.Exact{}))) == end : S.Value}
  %Equal.sym(Nat,S.cell(S.row_at(ts,i),1n+c),x,beside(xs,i,c,v)) :
    {Q.stored(ts,i,1n+c,S.calculate_at(31n,S.Plus{},False{},S.Exact{},S.word(_),S.word(d))) == end : S.Value}
  %Equal.sym(S.Value,S.calculate_at(31n,S.Plus{},False{},S.Exact{},S.word(x),S.word(d)),S.word(S.sum(32n,x,d)),added(x,d,sum)) :
    {Q.stored(ts,i,1n+c,_) == end : S.Value}
  L.allowed(ts,i,1n+c,S.sum(32n,x,d),still)

def direct_total(b: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat,
                 +same: {Nat.is_lt(a,S.rows(xs)) == b : Bool},
                 ok: Holds(S.binary(S.And{},S.Exact{},S.bit(b),fine(S.within(b,S.word(S.cell(S.row_at(xs,a),1n))),S.word(d))))) ->
  Total(Q.direct(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},S.Exact{})):
  match b:
    case False{}: Empty.absurd(Total(Q.direct(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},S.Exact{})),Tk.yes(S.bit(False{}),ok))
    case True{}:
      +r = Q.record(Q.Facts{xs,ys,zs,n,o})
      %Equal.sym(S.Value,Q.merged(xs,a,0n,f,d,S.Exact{}),S.table(after(xs,a,0n,f,d)),merged(xs,a,0n,f,d,same,ok)) : Total(S.update(_,r,3n))
      (S.Field{3n,S.Table{after(xs,a,0n,f,d)},S.Field{5n,S.Table{ys},S.Field{6n,S.Table{zs},S.Field{15n,S.Word{n},S.Field{17n,S.Bit{o},S.EmptyRecord{}}}}}},{==})

def hit_total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat, +i: Nat,
              +inside: {Nat.is_lt(Q.link(zs,i),S.rows(ys)) == True{} : Bool},
              sum: Holds(fine(S.word(S.cell(S.row_at(ys,Q.link(zs,i)),2n)),S.word(d)))) ->
  Total(Q.hit(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{})):
  +j = Q.link(zs,i)
  +r = Q.record(Q.Facts{xs,ys,zs,n,o})
  %Equal.sym(S.Value,Q.merged(ys,j,1n,f,d,S.Exact{}),S.table(after(ys,j,1n,f,d)),merged(ys,j,1n,f,d,inside,sum)) : Total(S.update(_,r,5n))
  (S.Field{3n,S.Table{xs},S.Field{5n,S.Table{after(ys,j,1n,f,d)},S.Field{6n,S.Table{zs},S.Field{15n,S.Word{n},S.Field{17n,S.Bit{o},S.EmptyRecord{}}}}}},{==})

# A new entry. The four tests are those of room.
def lands(+in: Bool, +full: Bool, +low: Bool, +same: Bool, +next: Bool, +high: Bool, +xs: List<&2,List<&2,Nat>>, +us: List<&2,List<&2,Nat>>, +ws: List<&2,List<&2,Nat>>,
          +n: Nat, +e: Nat, +s: Nat, +o: Bool, +old: S.Atom, here: {in == True{} : Bool},
          ok: Holds(S.binary(S.Or{},S.Exact{},S.bit(full),S.binary(S.And{},S.Exact{},S.bit(low),S.binary(S.And{},S.Exact{},S.bit(same),S.bit(next)))))) ->
  Total(S.choose(S.bit(full),S.Good{old},S.seq(S.within(Bool.or(Bool.not(high),same),S.word(e)),S.within(in,S.within(low,
    S.update(S.checked(next,s),Q.record(Q.Facts{xs,us,ws,n,o}),15n)))))):
  match in full low same next high:
    case False{} _ _ _ _ _:
      -v = S.choose(S.bit(full),S.Good{old},S.seq(S.within(Bool.or(Bool.not(high),same),S.word(e)),S.Fault{}))
      Empty.absurd(Total(v),Tk.yes(S.bit(False{}),%here : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case True{} True{} _ _ _ _: (old,{==})
    case True{} False{} False{} _ _ _: wrong(S.seq(S.within(Bool.or(Bool.not(high),same),S.word(e)),S.Fault{}),ok)
    case True{} False{} True{} False{} _ _: wrong(S.seq(S.within(Bool.or(Bool.not(high),False{}),S.word(e)),S.update(S.checked(next,s),Q.record(Q.Facts{xs,us,ws,n,o}),15n)),ok)
    case True{} False{} True{} True{} False{} _: wrong(S.seq(S.within(Bool.or(Bool.not(high),True{}),S.word(e)),S.Fault{}),ok)
    case True{} False{} True{} True{} True{} True{}:
      (S.Field{3n,S.Table{xs},S.Field{5n,S.Table{us},S.Field{6n,S.Table{ws},S.Field{15n,S.Word{s},S.Field{17n,S.Bit{o},S.EmptyRecord{}}}}}},{==})
    case True{} False{} True{} True{} True{} False{}:
      (S.Field{3n,S.Table{xs},S.Field{5n,S.Table{us},S.Field{6n,S.Table{ws},S.Field{15n,S.Word{s},S.Field{17n,S.Bit{o},S.EmptyRecord{}}}}}},{==})

def insert_total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat, +i: Nat,
                 +inside: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}, ok: Holds(room(S.word(n),S.word(S.rows(ys))))) ->
  Total(Q.insert(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{})):
  lands(Nat.is_lt(i,S.rows(zs)),Nat.is_eq(n,S.rows(ys)),Nat.is_lt(n,S.rows(ys)),Nat.is_eq(B.extend(31n,32n,B.low(32n,n)),n),S.safe(S.Plus{},63n,n,1n),Z.high(31n,n),
    xs,R.put([a,f,d],ys,n,0n),S.replaced(zs,i,0n,B.low(32n,n)),n,B.low(32n,n),S.sum(64n,n,1n),o,
    S.Field{3n,S.Table{xs},S.Field{5n,S.Table{ys},S.Field{6n,S.Table{zs},S.Field{15n,S.Word{n},S.Field{17n,S.Bit{True{}},S.EmptyRecord{}}}}}},inside,ok)

# One visit. The condition reads the same cells as the function, so each
# outcome of its tests names the case in which the function is.
def chosen(+same: Bool, -hit: S.Value, -rest: S.Value, -sum: S.Value, -more: S.Value, ok: Holds(S.choose(S.bit(same),sum,more)),
           onhit: @one:Holds(sum) -> Total(hit), onward: @two:Holds(more) -> Total(rest)) -> Total(S.choose(S.bit(same),hit,rest)):
  match same:
    case True{}: onhit(ok)
    case False{}: onward(ok)

def matched(+low: Bool, +x: Nat, +y: Nat, +a: Nat, +d: Nat, -hit: S.Value, -rest: S.Value, -more: S.Value,
            ok: Holds(S.choose(S.binary(S.Eq{},S.Exact{},S.within(low,S.word(x)),S.word(a)),fine(S.within(low,S.word(y)),S.word(d)),more)),
            onhit: @in:{low == True{} : Bool} -> @one:Holds(fine(S.word(y),S.word(d))) -> Total(hit), onward: @two:Holds(more) -> Total(rest)) ->
  Total(S.within(low,S.choose(S.bit(Nat.is_eq(x,a)),hit,rest))):
  match low:
    case False{}: lost(S.Fault{},ok)
    case True{}: chosen(Nat.is_eq(x,a),hit,rest,fine(S.word(y),S.word(d)),more,ok,onhit({==}),onward)

def sorted(+used: Bool, -go: S.Value, -stop: S.Value, -yes: S.Value, -no: S.Value, ok: Holds(S.choose(S.bit(used),yes,no)),
           ongo: @one:Holds(yes) -> Total(go), onstop: @two:Holds(no) -> Total(stop)) -> Total(S.choose(S.bit(used),go,stop)):
  match used:
    case True{}: ongo(ok)
    case False{}: onstop(ok)

def visited(b: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat, +i: Nat,
            -rest: S.Value, -more: S.Value, +inside: {Nat.is_lt(i,S.rows(zs)) == b : Bool},
            ok: Holds(check(Q.record(Q.Facts{xs,ys,zs,n,o}),S.within(b,S.word(Q.entry(zs,i))),S.word(a),S.word(d),more)), onward: @two:Holds(more) -> Total(rest)) ->
  Total(S.within(b,S.choose(S.bit(Q.used(Q.entry(zs,i))),Q.checked(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{},rest),Q.insert(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{})))):
  match b:
    case False{}: lost(S.Fault{},ok)
    case True{}:
      +j = Q.link(zs,i)
      +low = Nat.is_lt(j,S.rows(ys))
      +x = S.cell(S.row_at(ys,j),0n)
      +y = S.cell(S.row_at(ys,j),2n)
      -hit = Q.hit(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{})
      sorted(Q.used(Q.entry(zs,i)),S.within(low,S.choose(S.bit(Nat.is_eq(x,a)),hit,rest)),Q.insert(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{}),
        S.choose(S.binary(S.Eq{},S.Exact{},S.within(low,S.word(x)),S.word(a)),fine(S.within(low,S.word(y)),S.word(d)),more),room(S.word(n),S.word(S.rows(ys))),ok,
        one => matched(low,x,y,a,d,hit,rest,more,one,in => sum => hit_total(xs,ys,zs,n,o,a,f,d,i,in,sum),onward),
        two => insert_total(xs,ys,zs,n,o,a,f,d,i,inside,two))

def visit(+t: Q.Facts, +k: Q.Sought, +i: Nat, -rest: S.Value, -more: S.Value,
          ok: Holds(check(Q.record(t),V.cell(Q.record(t),6n,S.word(i),0n),S.word(Q.key(k)),S.word(Q.calls(k)),more)), onward: @two:Holds(more) -> Total(rest)) ->
  Total(Q.visit(t,k,k,i,S.Exact{},rest)):
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}: visited(Nat.is_lt(i,S.rows(zs)),xs,ys,zs,n,o,a,f,d,i,rest,more,{==},ok,onward)

def continued(ok: Bool, +s: Nat, +m: Nat, -rest: S.Value, -more: S.Value,
              sure: Holds(S.seq(S.binary(S.BitAnd{64n},S.Exact{},S.checked(ok,s),S.word(m)),more)), next: @two:Holds(more) -> Total(rest)) ->
  Total(S.seq(S.binary(S.BitAnd{64n},S.Exact{},S.checked(ok,s),S.word(m)),rest)):
  match ok:
    case True{}: next(sure)
    case False{}: lost(S.Fault{},sure)

def stepped(+t: Q.Facts, +e: G.Env, +n: Nat, +m: Nat, +i: Nat, fit: {last(t) == S.word(m) : S.Value},
            ok: Holds(S.bind(step(Q.record(t),S.word(i)),+u => eval(n,e,u)))) ->
  Holds(S.seq(Q.step(i,m,S.Exact{}),eval(n,e,S.word(Q.next(i,m))))):
  match t:
    case Q.Facts{+xs,+ys,+zs,+c,+o}:
      %X.stepped(S.Exact{},i,m,+u => eval(n,e,u)) : {_ == S.bit(True{}) : S.Value}
      %fit : {S.bind(S.binary(S.BitAnd{64n},S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(1n)),_),+u => eval(n,e,u)) == S.bit(True{}) : S.Value}
      ok

def opened(+n: Nat, +t: Q.Facts, +k: Q.Sought, +i: Nat, +e: G.Env, e0: {G.lookup(e,0n) == Q.record(t) : S.Value},
           e1: {G.lookup(e,1n) == S.word(Q.key(k)) : S.Value}, e3: {G.lookup(e,3n) == S.word(Q.calls(k)) : S.Value}, ok: Holds(eval(1n+n,e,S.word(i)))) ->
  Holds(check(Q.record(t),V.cell(Q.record(t),6n,S.word(i),0n),S.word(Q.key(k)),S.word(Q.calls(k)),
    S.bind(step(Q.record(t),S.word(i)),+u => eval(n,G.Bind{4n,S.word(i),e},u)))):
  +g : G.Env = G.Bind{4n,S.word(i),e}
  %e3 : {check(Q.record(t),V.cell(Q.record(t),6n,S.word(i),0n),S.word(Q.key(k)),_,S.bind(step(Q.record(t),S.word(i)),+u => eval(n,g,u))) == S.bit(True{}) : S.Value}
  %e1 : {check(Q.record(t),V.cell(Q.record(t),6n,S.word(i),0n),_,G.lookup(e,3n),S.bind(step(Q.record(t),S.word(i)),+u => eval(n,g,u))) == S.bit(True{}) : S.Value}
  %e0 : {check(_,V.cell(_,6n,S.word(i),0n),G.lookup(e,1n),G.lookup(e,3n),S.bind(step(_,S.word(i)),+u => eval(n,g,u))) == S.bit(True{}) : S.Value}
  %unfolded(n,e,S.word(i)) : {_ == S.bit(True{}) : S.Value}
  ok

def probed(n: Nat, +t: Q.Facts, +k: Q.Sought, +m: Nat, +i: Nat, +e: G.Env, +fit: {last(t) == S.word(m) : S.Value},
           +e0: {G.lookup(e,0n) == Q.record(t) : S.Value}, +e1: {G.lookup(e,1n) == S.word(Q.key(k)) : S.Value},
           +e3: {G.lookup(e,3n) == S.word(Q.calls(k)) : S.Value}, ok: Holds(eval(n,e,S.word(i)))) ->
  Total(Q.find(n,t,k,k,m,i,S.Exact{})):
  match n:
    case 0n: lost(S.Fault{},ok)
    case 1n+ +j:
      +g : G.Env = G.Bind{4n,S.word(i),e}
      visit(t,k,i,S.seq(Q.step(i,m,S.Exact{}),Q.find(j,t,k,k,m,Q.next(i,m),S.Exact{})),
        S.bind(step(Q.record(t),S.word(i)),+u => eval(j,g,u)),opened(j,t,k,i,e,e0,e1,e3,ok),
        two => continued(S.safe(S.Plus{},63n,i,1n),S.sum(64n,i,1n),m,Q.find(j,t,k,k,m,Q.next(i,m),S.Exact{}),eval(j,g,S.word(Q.next(i,m))),
          stepped(t,g,j,m,i,fit,two),three => probed(j,t,k,m,Q.next(i,m),g,fit,e0,e1,e3,three)))

# With slots, the first slot of the probe needs a slot count that can be
# reduced by one.
def entered(ok: Bool, +zero: Bool, +s: Nat, +a: Nat, -low: S.Value, -direct: S.Value, -more: @+v:S.Value -> S.Value, -found: S.Value,
            sure: Holds(S.choose(S.bit(zero),low,S.bind(X.hashed(S.word(a),S.checked(ok,s)),more))),
            small: @one:Holds(low) -> Total(direct),
            large: @fit:{S.checked(ok,s) == S.word(s) : S.Value} -> @two:Holds(more(S.word(Q.home(a,s)))) -> Total(found)) ->
  Total(S.choose(S.bit(zero),direct,S.seq(S.checked(ok,s),found))):
  match ok zero:
    case _ True{}: small(sure)
    case True{} False{}: large({==},sure)
    case False{} False{}: lost(S.Fault{},sure)

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat,
          ok: Holds(G.eval(Req.entry(),C.inputs(xs,ys,zs,n,o,a,f,d),S.Exact{}))) ->
  Total(Q.result(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),S.Exact{})):
  +t : Q.Facts = Q.Facts{xs,ys,zs,n,o}
  +k = X.words(a,f,d)
  +m = Q.last(S.rows(zs))
  +e = C.inputs(xs,ys,zs,n,o,a,f,d)
  entered(S.safe(S.Minus{},63n,S.rows(zs),1n),Nat.is_eq(S.rows(zs),0n),m,S.bits64(a),direct(t,k),Q.direct(t,k,S.Exact{}),+v => eval(1n+S.rows(zs),e,v),
    Q.find(1n+S.rows(zs),t,k,k,m,Q.home(S.bits64(a),m),S.Exact{}),ok,
    one => direct_total(Nat.is_lt(S.bits64(a),S.rows(xs)),xs,ys,zs,n,o,S.bits64(a),S.bits32(f),S.bits32(d),{==},one),
    fit => two => probed(1n+S.rows(zs),t,k,m,Q.home(S.bits64(a),m),e,fit,{==},{==},{==},two))
