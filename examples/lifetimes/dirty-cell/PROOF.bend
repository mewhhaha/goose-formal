import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./LAWS.bend as L
import ./ListLinks.bend as K
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{7n,S.Table{xs},S.Field{143n,S.Bit{False{}},S.Field{248n,S.Table{ys},S.EmptyRecord{}}}}

def update(set: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +item: S.Value) -> S.Value:
  S.chain(S.update(set,S.Good{record(xs,ys)},7n),+r => S.update(S.apply(~S.push_row,S.member(r,248n),item),r,248n))

def written(+ok: Bool, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {S.within(ok,S.Good{record(zs,I.appended(ys,i))}) == update(S.within(ok,S.table(zs)),xs,ys,I.item(i)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def writes(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.Good{record(S.replaced(xs,i,14n,1n),I.appended(ys,i))}) ==
   update(S.set_row(xs,i,14n,1n),xs,ys,I.item(i)) : S.Value}:
  +ok = Nat.is_lt(i,S.rows(xs))
  +zs = S.replaced(xs,i,14n,1n)
  %Equal.sym(S.Value,S.set_row(xs,i,14n,1n),S.within(ok,S.table(zs)),K.edit(xs,i,14n,1n)) :
    {S.within(ok,S.Good{record(zs,I.appended(ys,i))}) == update(_,xs,ys,I.item(i)) : S.Value}
  written(ok,zs,xs,ys,i)

def listing(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +fits: Bool,
            entered: I.Entered(Nat.is_lt(i,S.rows(xs)),fits)) ->
  {S.choose(I.test(Nat.is_lt(i,S.rows(xs)),I.column(xs,i,1n),S.invert(S.binary(S.Ne{},S.Exact{},S.within(Nat.is_lt(i,S.rows(xs)),S.word(x)),S.word(0n))),I.column(xs,i,4n),I.column(xs,i,5n)),
     update(S.set_row(xs,i,14n,1n),xs,ys,I.pending(fits,i)),S.Good{record(xs,ys)}) ==
   S.Good{Bool.pick(S.Atom,I.listed(Nat.is_eq(I.column(xs,i,1n),0n),Nat.is_eq(x,0n),Nat.is_eq(I.column(xs,i,5n),I.column(xs,i,4n))),
     record(S.replaced(xs,i,14n,1n),I.appended(ys,i)),record(xs,ys))} : S.Value}:
  (inside,fitted) = entered
  +ok = Nat.is_lt(i,S.rows(xs))
  +out : S.Value = S.Good{Bool.pick(S.Atom,I.listed(Nat.is_eq(I.column(xs,i,1n),0n),Nat.is_eq(x,0n),Nat.is_eq(I.column(xs,i,5n),I.column(xs,i,4n))),
    record(S.replaced(xs,i,14n,1n),I.appended(ys,i)),record(xs,ys))}
  %fitted : {S.choose(I.test(ok,I.column(xs,i,1n),S.invert(S.binary(S.Ne{},S.Exact{},S.within(ok,S.word(x)),S.word(0n))),I.column(xs,i,4n),I.column(xs,i,5n)),update(S.set_row(xs,i,14n,1n),xs,ys,I.pending(_,i)),S.Good{record(xs,ys)}) == out : S.Value}
  I.result(ok,I.column(xs,i,1n),Nat.is_eq(x,0n),I.column(xs,i,4n),I.column(xs,i,5n),record(S.replaced(xs,i,14n,1n),I.appended(ys,i)),record(xs,ys),
    S.invert(S.binary(S.Ne{},S.Exact{},S.within(ok,S.word(x)),S.word(0n))),update(S.set_row(xs,i,14n,1n),xs,ys,I.item(i)),I.boolean(ok,x),writes(xs,ys,i),inside)

def L.life_mark_dirty_gcell(xs,off,ys,i,ok):
  match off:
    case True{}: {==}
    case False{}:
      +xs = xs
      +ys = ys
      +i = i
      +inside = Nat.is_lt(i,S.rows(xs))
      +exact = Nat.is_eq(B.extend(31n,32n,B.low(32n,i)),i)
      +small = Bool.not(Z.high(31n,i))
      listing(xs,ys,i,I.column(xs,i,14n),Bool.or(small,exact),I.entered(inside,exact,small,ok))

def Safety.total(xs,off,ys,i,ok):
  +xs = xs
  +ys = ys
  +off = off
  +i = i
  (L.final(xs,ys,off,i),L.life_mark_dirty_gcell(xs,off,ys,i,ok))

def Safety.satisfiable():
  ([[0n]],(False{},([],(0n,{==}))))
