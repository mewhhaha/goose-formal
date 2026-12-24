import Base
import ./ArraySearch.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as M
import ./Requires.bend as Req
import ./RowBound.bend as H
import ./RowMatch.bend as F
import ./RowRange.bend as D
import ./Safety.bend as Safety
import ./SearchCounter.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Positive.bend as Pos

def searched(n: Nat, +xs: List<&2,List<&2,Nat>>, +s: S.Value, +v: Nat, +i: Nat) ->
  {M.search(n,A.owner(xs),s,S.word(v),S.word(i)) == D.run(n,S.Exact{},True{},i,S.rows(xs),xs,A.unique(v)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +j = D.next(i)
      +inc = D.increment(p,i)
      +more = M.search(k,A.owner(xs),s,S.word(v),S.word(j))
      +tail = D.run(k,p,True{},j,S.rows(xs),xs,A.unique(v))
      +out = D.enter(True{},i,S.rows(xs),xs,A.unique(v),S.seq(inc,tail))
      %Equal.sym(S.Value,S.bind(inc,+a => M.search(k,A.owner(xs),s,S.word(v),a)),S.seq(inc,more),
        Q.advance(i,p,+a => M.search(k,A.owner(xs),s,S.word(v),a))) : {A.turn(True{},A.owner(xs),S.word(v),i,_) == out : S.Value}
      %Equal.sym(S.Value,more,tail,searched(k,xs,s,v,j)) : {A.turn(True{},A.owner(xs),S.word(v),i,S.seq(inc,_)) == out : S.Value}
      A.visited(True{},xs,v,i,S.seq(inc,tail))

def signs(high: Bool, +s: Nat, ok: {S.bit(Cmp.is_ge(Z.order(high,False{},s,0n))) == S.bit(True{}) : S.Value}) ->
  {S.bit(Bool.not(high)) == S.bit(True{}) : S.Value}:
  match high:
    case True{}: ok
    case False{}: {==}

# The start index is not negative, so it is below 2^63.
def begins(+s: Nat, ok: {S.bit(Cmp.is_ge(Z.compare(s,0n))) == S.bit(True{}) : S.Value}) -> Z.Below(s,Z.weight(63n)):
  Pos.below(63n,s,signs(Z.high(63n,s),s,ok))

def finds(+res: List<&2,List<&2,Nat>>, +s: Nat, +v: Nat,
          +ok: {S.choose(S.bit(Bool.not(Z.high(63n,S.rows(res)))),S.bit(Cmp.is_ge(Z.compare(s,0n))),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {D.run(1n+S.rows(res),S.Exact{},True{},s,S.rows(res),res,A.unique(v)) == S.Good{F.first(S.rows(res),s,S.rows(res),res,A.unique(v))} : S.Value}:
  +small = Bool.not(Z.high(63n,S.rows(res)))
  +low = S.bit(Cmp.is_ge(Z.compare(s,0n)))
  H.bounded(True{},s,S.rows(res),res,A.unique(v),begins(s,H.right(small,low,ok)),A.fits(res,H.left(small,low,ok)))

# Both inputs are 64-bit patterns here.
def unique(+res: List<&2,List<&2,Nat>>, +s: Nat, +v: Nat,
           +ok: {S.choose(S.bit(Bool.not(Z.high(63n,S.rows(res)))),S.bit(Cmp.is_ge(Z.compare(s,0n))),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {S.choose(M.search(1n+S.rows(res),A.owner(res),S.word(s),S.word(v),S.word(s)),A.owner(res),A.owner(S.extend_cells(res,[S.Scalar{v}]))) ==
   A.owner(L.pushed(res,s,v)) : S.Value}:
  +n = S.rows(res)
  +got = F.first(n,s,n,res,A.unique(v))
  +keep = A.owner(res)
  +push = A.owner(S.extend_cells(res,[S.Scalar{v}]))
  +ran = D.run(1n+n,S.Exact{},True{},s,n,res,A.unique(v))
  %Equal.sym(S.Value,M.search(1n+n,A.owner(res),S.word(s),S.word(v),S.word(s)),ran,searched(1n+n,res,S.word(s),v,s)) :
    {S.choose(_,keep,push) == A.owner(L.pushed(res,s,v)) : S.Value}
  %Equal.sym(S.Value,ran,S.Good{got},finds(res,s,v,ok)) : {S.choose(_,keep,push) == A.owner(L.pushed(res,s,v)) : S.Value}
  A.decided(got,res,S.extend_cells(res,[S.Scalar{v}]),A.answered(n,s,n,res,v))

def L.push_unique(res,start,packed,ok):
  unique(res,S.bits64(start),S.bits64(packed),ok)

def Safety.total(res,start,packed,ok):
  +res = res
  +start = start
  +packed = packed
  (S.Field{0n,S.Table{L.pushed(res,S.bits64(start),S.bits64(packed))},S.EmptyRecord{}},L.push_unique(res,start,packed,ok))

def Safety.satisfiable():
  ([],0n,0n,{==})

def patterns(+s: Nat, +v: Nat, +res: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{2n,S.word(v),G.Bind{1n,S.word(s),G.Bind{0n,A.owner(res),G.EmptyEnv{}}}}

def same(+res: List<&2,List<&2,Nat>>, +s: Nat, +v: Nat) ->
  {M.search(1n+S.rows(res),A.owner(res),S.word(s),S.word(v),S.word(s)) ==
   A.walk(1n+S.rows(res),True{},patterns(s,v,res),S.word(s),S.Exact{}) : S.Value}:
  +n = S.rows(res)
  +got = D.run(1n+n,S.Exact{},True{},s,n,res,A.unique(v))
  Equal.trans(S.Value,M.search(1n+n,A.owner(res),S.word(s),S.word(v),S.word(s)),got,A.walk(1n+n,True{},patterns(s,v,res),S.word(s),S.Exact{}),
    searched(1n+n,res,S.word(s),v,s),
    Equal.sym(S.Value,A.walk(1n+n,True{},patterns(s,v,res),S.word(s),S.Exact{}),got,
      A.walked(1n+n,True{},S.Exact{},res,v,s,patterns(s,v,res),{==},{==})))

def translation(+res: List<&2,List<&2,Nat>>, +start: Nat, +packed: Nat) ->
  {M.run(res,start,packed) == G.eval(C.tree(),C.inputs(res,start,packed),S.Exact{}) : S.Value}:
  +n = S.rows(res)
  +s = S.bits64(start)
  +v = S.bits64(packed)
  +keep = A.owner(res)
  +push = A.owner(S.extend_cells(res,[S.Scalar{v}]))
  +read = A.walk(1n+n,True{},patterns(s,v,res),S.word(s),S.Exact{})
  %Equal.sym(S.Value,M.search(1n+n,A.owner(res),S.word(s),S.word(v),S.word(s)),read,same(res,s,v)) :
    {S.choose(_,keep,push) == S.choose(read,keep,push) : S.Value}
  {==}
