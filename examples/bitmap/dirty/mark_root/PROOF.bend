import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./LAWS.bend as L
import ./ListLinks.bend as K
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{1n,S.Table{xs},S.Field{3n,S.Table{ys},S.Field{4n,S.Bit{False{}},S.EmptyRecord{}}}}

def update(set: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +item: S.Value) -> S.Value:
  S.chain(S.update(set,S.Good{record(xs,ys)},1n),+r => S.update(S.apply(~S.push_row,S.member(r,3n),item),r,3n))

def written(+ok: Bool, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {S.within(ok,S.Good{record(zs,I.appended(ys,i))}) == update(S.within(ok,S.table(zs)),xs,ys,I.item(i)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def raised(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.Good{record(S.replaced(xs,i,3n,I.raised(x)),I.appended(ys,i))}) ==
   update(I.raise(Nat.is_lt(i,S.rows(xs)),xs,i,3n,x),xs,ys,I.item(i)) : S.Value}:
  +ok = Nat.is_lt(i,S.rows(xs))
  +zs = S.replaced(xs,i,3n,I.raised(x))
  %I.raises(xs,i,3n,x) : {S.within(ok,S.Good{record(zs,I.appended(ys,i))}) == update(_,xs,ys,I.item(i)) : S.Value}
  written(ok,zs,xs,ys,i)

def writes(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.Good{record(S.replaced(xs,i,3n,I.stored(x)),I.appended(ys,i))}) ==
   update(I.raise(Nat.is_lt(i,S.rows(xs)),xs,i,3n,x),xs,ys,I.item(i)) : S.Value}:
  +ok = Nat.is_lt(i,S.rows(xs))
  %Equal.sym(Nat,I.stored(x),I.raised(x),I.raising(x)) :
    {S.within(ok,S.Good{record(S.replaced(xs,i,3n,_),I.appended(ys,i))}) == update(I.raise(ok,xs,i,3n,x),xs,ys,I.item(i)) : S.Value}
  raised(xs,ys,i,x)

def listing(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +fits: Bool,
            entered: I.Entered(Nat.is_lt(i,S.rows(xs)),fits)) ->
  {S.choose(I.test(Nat.is_lt(i,S.rows(xs)),I.column(xs,i,0n),S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},S.within(Nat.is_lt(i,S.rows(xs)),S.word(x)),S.word(2n)),S.word(0n)),I.column(xs,i,1n),I.column(xs,i,2n)),
     update(I.raise(Nat.is_lt(i,S.rows(xs)),xs,i,3n,x),xs,ys,I.pending(fits,i)),S.Good{record(xs,ys)}) ==
   S.Good{Bool.pick(S.Atom,I.listed(Nat.is_eq(I.column(xs,i,0n),0n),Nat.is_eq(B.masked(8n,x,2n),0n),Nat.is_eq(I.column(xs,i,2n),I.column(xs,i,1n))),
     record(S.replaced(xs,i,3n,I.raised(x)),I.appended(ys,i)),record(xs,ys))} : S.Value}:
  (inside,fitted) = entered
  +ok = Nat.is_lt(i,S.rows(xs))
  +out : S.Value = S.Good{Bool.pick(S.Atom,I.listed(Nat.is_eq(I.column(xs,i,0n),0n),Nat.is_eq(B.masked(8n,x,2n),0n),Nat.is_eq(I.column(xs,i,2n),I.column(xs,i,1n))),
    record(S.replaced(xs,i,3n,I.raised(x)),I.appended(ys,i)),record(xs,ys))}
  %fitted : {S.choose(I.test(ok,I.column(xs,i,0n),S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},S.within(ok,S.word(x)),S.word(2n)),S.word(0n)),I.column(xs,i,1n),I.column(xs,i,2n)),update(I.raise(ok,xs,i,3n,x),xs,ys,I.pending(_,i)),S.Good{record(xs,ys)}) == out : S.Value}
  I.result(ok,I.column(xs,i,0n),Nat.is_eq(B.masked(8n,x,2n),0n),I.column(xs,i,1n),I.column(xs,i,2n),record(S.replaced(xs,i,3n,I.raised(x)),I.appended(ys,i)),record(xs,ys),
    S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},S.within(ok,S.word(x)),S.word(2n)),S.word(0n)),update(I.raise(ok,xs,i,3n,x),xs,ys,I.item(i)),I.masked(ok,x,2n),raised(xs,ys,i,x),inside)

def L.mark_root(xs,ys,off,i,ok):
  match off:
    case True{}: {==}
    case False{}:
      +xs = xs
      +ys = ys
      +i = i
      +inside = Nat.is_lt(i,S.rows(xs))
      +exact = Nat.is_eq(B.extend(31n,32n,B.low(32n,i)),i)
      +small = Bool.not(Z.high(31n,i))
      listing(xs,ys,i,I.column(xs,i,3n),Bool.or(small,exact),I.entered(inside,exact,small,ok))

def Safety.total(xs,ys,off,i,ok):
  +xs = xs
  +ys = ys
  +off = off
  +i = i
  (L.final(xs,ys,off,i),L.mark_root(xs,ys,off,i,ok))

def Safety.satisfiable():
  ([[0n,0n,0n,0n]],([],(False{},(0n,{==}))))
