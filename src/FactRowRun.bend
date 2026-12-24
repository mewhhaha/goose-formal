import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Wasm.bend as W
import ./Target.bend as T
import ./FactRow.bend as Q
import ./FactRowCells.bend as E
import ./FactRowProbe.bend as P
import ./FactRowVisit.bend as V

# Arguments are stored as 32-bit words.
def cut(k: Q.Sought) -> Q.Sought:
  match k:
    case Q.Sought{a,f,d}: Q.Sought{a,B.low(32n,f),B.low(32n,d)}

def branches(past: Cmp, sign: Cmp, inside: Cmp, eq: Bool, +miss: S.Value, +more: S.Value, +hit: S.Value) ->
  {V.go(past,S.choose(S.bit(Cmp.is_lt(sign)),miss,E.checked(Cmp.is_lt(past),V.go(inside,S.choose(S.bit(Bool.not(eq)),more,hit))))) ==
   S.within(Cmp.is_lt(past),S.choose(S.bit(Cmp.is_ge(sign)),S.within(Cmp.is_lt(inside),S.choose(S.bit(eq),hit,more)),miss)) : S.Value}:
  match past sign inside eq:
    case EQ{} _ _ _: {==}
    case GT{} _ _ _: {==}
    case LT{} LT{} _ _: {==}
    case LT{} EQ{} LT{} True{}: {==}
    case LT{} EQ{} LT{} False{}: {==}
    case LT{} EQ{} EQ{} _: {==}
    case LT{} EQ{} GT{} _: {==}
    case LT{} GT{} LT{} True{}: {==}
    case LT{} GT{} LT{} False{}: {==}
    case LT{} GT{} EQ{} _: {==}
    case LT{} GT{} GT{} _: {==}

def hit(+t: Q.Facts, +k: Q.Sought, +i: Nat, +m: Nat) -> {V.matched(t,k,i) == Q.hit(t,k,i,S.Modulo{m}) : S.Value}:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      +j = Q.link(zs,i)
      +ts = E.marked(ys,j,1n,f)
      +r = Q.record(Q.Facts{xs,ys,zs,n,o})
      +now = V.matched(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i)
      %E.merged(ys,j,1n,f,d,m) : {now == S.update(_,r,5n) : S.Value}
      E.lifted(Nat.is_lt(j,S.rows(ys)),Nat.is_lt(j,S.rows(ts)),S.table(E.counted(ts,j,1n,d)),r,5n)

def turned(+t: Q.Facts, +k: Q.Sought, +q: Q.Sought, +i: Nat, +m: Nat, +more: S.Value) ->
  {V.turn(t,k,i,Q.insert(t,q,i,S.Modulo{m}),more) == Q.visit(t,k,q,i,S.Modulo{m},more) : S.Value}:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      +tt : Q.Facts = Q.Facts{xs,ys,zs,n,o}
      +kk : Q.Sought = Q.Sought{a,f,d}
      +e = Q.entry(zs,i)
      +j = Q.link(zs,i)
      +miss = Q.insert(tt,q,i,S.Modulo{m})
      +now = V.turn(tt,kk,i,miss,more)
      +eq = Nat.is_eq(S.cell(S.row_at(ys,j),0n),a)
      +past = Nat.cmp(i,S.rows(zs))
      +sign = Z.order(Z.high(31n,e),False{},e,0n)
      %hit(tt,kk,i,m) : {now == S.within(Cmp.is_lt(past),S.choose(S.bit(Cmp.is_ge(sign)),S.within(Cmp.is_lt(Nat.cmp(j,S.rows(ys))),S.choose(S.bit(eq),_,more)),miss)) : S.Value}
      branches(past,sign,Nat.cmp(j,S.rows(ys)),eq,miss,more,V.matched(tt,kk,i))

# The compiled insertion tests both indices once more.
def fresh(eq: Bool, past: Cmp, room: Cmp, +over: S.Value, +new: S.Value) ->
  {S.choose(S.bit(Bool.not(eq)),V.go(past,V.go(room,new)),over) ==
   S.choose(S.bit(eq),over,S.within(Cmp.is_lt(past),S.within(Cmp.is_lt(room),new))) : S.Value}:
  match eq past room:
    case True{} _ _: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} _: {==}
    case False{} LT{} LT{}: {==}
    case False{} LT{} EQ{}: {==}
    case False{} LT{} GT{}: {==}

def raw(+t: Q.Facts, +k: Q.Sought, +i: Nat) -> S.Value:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      S.choose(S.bit(Bool.not(Nat.is_eq(n,S.rows(ys)))),V.go(Nat.cmp(i,S.rows(zs)),V.go(Nat.cmp(n,S.rows(ys)),
        Q.record(Q.Facts{xs,S.replaced(S.replaced(S.replaced(ys,n,0n,a),n,1n,f),n,2n,d),S.replaced(zs,i,0n,B.low(32n,n)),S.sum(64n,n,1n),o}))),
        Q.record(Q.Facts{xs,ys,zs,n,True{}}))

def stop(+t: Q.Facts, +mem: P.Memory, +k: Q.Sought, +mask: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +v: Nat) ->
  {V.fallen(t,mem,k,mask,i,ls,m,v) == raw(t,cut(k),i) : S.Value}:
  match t mem k:
    case Q.Facts{xs,ys,zs,n,o} P.At{r,d0,d1,d2} Q.Sought{a,f,d}: {==}

def inserted(+t: Q.Facts, +q: Q.Sought, +i: Nat, +m: Nat) -> {raw(t,q,i) == Q.insert(t,q,i,S.Modulo{m}) : S.Value}:
  match t q:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      fresh(Nat.is_eq(n,S.rows(ys)),Nat.cmp(i,S.rows(zs)),Nat.cmp(n,S.rows(ys)),Q.record(Q.Facts{xs,ys,zs,n,True{}}),
        Q.record(Q.Facts{xs,S.replaced(S.replaced(S.replaced(ys,n,0n,a),n,1n,f),n,2n,d),S.replaced(zs,i,0n,B.low(32n,n)),S.sum(64n,n,1n),o}))

# The compiled loop finds the same slot as the specification, for any
# table and any budget.
def run(n: Nat, +t: Q.Facts, +mem: P.Memory, +k: Q.Sought, +mask: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +v: Nat) ->
  {P.rounds(n,t,mem,k,mask,i,ls,m,v) == Q.find(n,t,k,cut(k),mask,i,S.Modulo{m}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +start = P.ready(P.owner(t,mem),k,mask,i,ls)
      +next = V.passed(t,mem,mask,i,start)
      +now = P.rounds(1n+j,t,mem,k,mask,i,ls,m,v)
      +more = Q.find(j,t,k,cut(k),mask,Q.next(i,mask),S.Modulo{m})
      %turned(t,k,cut(k),i,m,more) : {now == _ : S.Value}
      %inserted(t,cut(k),i,m) : {now == V.turn(t,k,i,_,more) : S.Value}
      %stop(t,mem,k,mask,i,ls,m,v) : {now == V.turn(t,k,i,_,more) : S.Value}
      %run(j,t,mem,k,mask,Q.next(i,mask),next,m,v) : {now == V.turn(t,k,i,V.fallen(t,mem,k,mask,i,ls,m,v),_) : S.Value}
      %V.advance(j,t,mem,k,mask,i,ls,m,v) : {now == _ : S.Value}
      P.left(P.visited(start,P.state(t,mem),m),j,m,v)
