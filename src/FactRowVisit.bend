import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Wasm.bend as W
import ./FactRow.bend as Q
import ./FactRowCells.bend as E
import ./FactRowProbe.bend as P

# The record after a match, with the checks of each store.
def matched(+t: Q.Facts, +k: Q.Sought, +i: Nat) -> S.Value:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      +j = Q.link(zs,i)
      +ts = Q.flagged(ys,j,1n,f)
      E.checked(Nat.is_lt(j,S.rows(ys)),E.checked(Nat.is_lt(j,S.rows(ts)),
        S.update(S.table(E.counted(ts,j,1n,d)),Q.record(Q.Facts{xs,ys,zs,n,o}),5n)))

# The locals of a visit that found a free slot.
def stopped(+t: Q.Facts, +mem: P.Memory, +ls: W.Locals) -> W.Locals:
  match t mem:
    case Q.Facts{xs,ys,+zs,n,o} P.At{r,d0,d1,+d2}:
      W.SetAt{11n,W.Owned{0n,W.Rows{d2,4n,W.SliceAt{27n,W.Column{0n,0n,W.Dword{},W.Unknown{}}},zs}},ls}

# The answer of a probe that stops at slot i.
def fallen(+t: Q.Facts, +mem: P.Memory, +k: Q.Sought, +mask: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +v: Nat) -> S.Value:
  P.after(W.Jump{0n,stopped(t,mem,P.ready(P.owner(t,mem),k,mask,i,ls)),P.state(t,mem)},m,v)

# The locals after a visit that goes on to the next slot.
def passed(+t: Q.Facts, +mem: P.Memory, +mask: Nat, +i: Nat, +ls: W.Locals) -> W.Locals:
  match t mem:
    case Q.Facts{+xs,+ys,+zs,n,o} P.At{r,d0,+d1,+d2}:
      W.SetAt{10n,W.Long{Q.next(i,mask)},W.SetAt{12n,W.Long{Q.link(zs,i)},
        W.SetAt{11n,W.Owned{0n,W.Rows{d1,16n,W.SliceAt{19n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}}}},ys}},
        W.SetAt{5n,W.Full32{Q.entry(zs,i)},
        W.SetAt{11n,W.Owned{0n,W.Rows{d2,4n,W.SliceAt{27n,W.Column{0n,0n,W.Dword{},W.Unknown{}}},zs}},ls}}}}}

def go(past: Cmp, body: S.Value) -> S.Value:
  +past = past
  S.choose(S.bit(Cmp.is_ge(past)),S.Fault{},S.choose(S.bit(Cmp.is_lt(past)),body,S.Fault{}))

def free(+e: Nat) -> Bool:
  Cmp.is_lt(Z.order(Z.high(31n,e),False{},e,0n))

def turn(+t: Q.Facts, +k: Q.Sought, +i: Nat, miss: S.Value, more: S.Value) -> S.Value:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      go(Nat.cmp(i,S.rows(zs)),S.choose(S.bit(free(Q.entry(zs,i))),miss,
        E.checked(Cmp.is_lt(Nat.cmp(i,S.rows(zs))),go(Nat.cmp(Q.link(zs,i),S.rows(ys)),
          S.choose(S.bit(Nat.is_ne(S.cell(S.row_at(ys,Q.link(zs,i)),0n),a)),more,matched(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i))))))

def advance(+n: Nat, +t: Q.Facts, +mem: P.Memory, +k: Q.Sought, +mask: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +v: Nat) ->
  {P.exits(P.visited(P.ready(P.owner(t,mem),k,mask,i,ls),P.state(t,mem),m),n,m,v) ==
   turn(t,k,i,fallen(t,mem,k,mask,i,ls,m,v),
     P.rounds(n,t,mem,k,mask,Q.next(i,mask),passed(t,mem,mask,i,P.ready(P.owner(t,mem),k,mask,i,ls)),m,v)) : S.Value}:
  match t mem k:
    case Q.Facts{xs,ys,zs,o,q} P.At{r,d0,d1,d2} Q.Sought{a,f,d}: {==}
