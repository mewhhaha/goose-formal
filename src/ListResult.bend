import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./ListCapacity.bend as C
import ./ListCopy.bend as Copy
import ./ListProbe.bend as P
import ./ListSpare.bend as Spare
import ./ListVacancy.bend as V
import ./ListWindow.bend as W
import ./ListWrites.bend as D
import ./Model.bend as M
import ./ProbeExact.bend as X
import ./RehashBounds.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z

# Resizing the cleared table makes a nonempty power-of-two array
# of the delayed LifeListSlot cells. The model checks both widths.
def fit(+m: Nat, +head: S.Cell, +tail: List<&2,S.Cell>, +clear: Q.Small(1n+m)) ->
  {S.fit_rows([],1n+m,head <> tail) == S.table(S.repeated_cells(1n+m,head <> tail)) : S.Value}:
  +size : Nat = 1n+m
  +fill : List<&2,S.Cell> = head <> tail
  +out = S.table(S.repeated_cells(size,fill))
  +fit = B.low(32n,size)
  +end = S.choose(S.bit(Nat.is_gt(fit,0n)),S.longer_rows([],S.shortfall(0n,fit),fill),S.table(S.kept_rows(fit,[])))
  %Equal.sym(Bool,Z.high(63n,size),False{},E.above(31n,32n,size,clear)) :
    {S.within(Bool.not(_),S.within(Bool.not(Z.high(32n,size)),end)) == out : S.Value}
  %Equal.sym(Bool,Z.high(32n,size),False{},clear) : {S.within(Bool.not(_),end) == out : S.Value}
  %Equal.sym(Nat,fit,size,E.bits(32n,size,clear)) :
    {S.choose(S.bit(Nat.is_gt(_,0n)),S.longer_rows([],S.shortfall(0n,_),fill),S.table(S.kept_rows(_,[]))) == out : S.Value}
  {==}

def post(v: S.Value, old: S.Value) -> S.Value:
  S.bind(S.bind(v,+p => S.bind(p,+r => S.member(r,57n))),+t => S.bind(S.update(t,old,57n),+out => out))

def begin(+old: W.Rows(), +c: Nat, +v: S.Value, +size: S.Value, mask: S.Value) -> S.Value:
  S.chain(mask,+m =>
    post(M.loop0_1(1n+S.rows(old),v,P.record(old,c),size,size,S.table(old),m,S.word(0n)),v))

def before(+old: W.Rows(), +c: Nat, +size: S.Value, grown: S.Value) -> S.Value:
  S.chain(S.update(grown,P.record([],c),57n),+v =>
    begin(old,c,v,size,S.calculate(S.Minus{},False{},S.Exact{},size,S.word(1n))))

def allocated(+old: W.Rows(), +c: Nat, fill: List<&2,S.Cell>, +size: S.Value) -> S.Value:
  before(old,c,size,S.apply(~S.fit,S.table([]),S.apply(~S.pair,size,S.Good{S.PendingRow{fill}})))

def dispatch(+old: W.Rows(), +c: Nat, fill: List<&2,S.Cell>, result: S.Value) -> S.Value:
  S.chain(S.bind(result,+r => S.bind(r,+v => v)),+r => S.bind(r,+size => allocated(old,c,fill,size)))

def shrink(+w: Nat, +n: Nat, +m: Nat, +p: S.Policy, +eq: {n == 1n+m : Nat},
           clear: {Z.high(2n+w,n) == False{} : Bool}) ->
  {S.calculate_at(2n+w,S.Minus{},False{},p,S.word(n),S.word(1n)) == S.word(m) : S.Value}:
  %Equal.sym(Nat,n,1n+m,eq) :
    {S.calculate_at(2n+w,S.Minus{},False{},p,S.word(_),S.word(1n)) == S.word(m) : S.Value}
  X.previous(w,m,p,%eq : {Z.high(2n+w,_) == False{} : Bool} clear)

def previous(+n: Nat, +m: Nat, +p: S.Policy, eq: {n == 1n+m : Nat}, clear: Q.Small(n)) ->
  {S.calculate(S.Minus{},False{},p,S.word(n),S.word(1n)) == S.word(m) : S.Value}:
  shrink(61n,n,m,p,eq,E.above(31n,32n,n,clear))

def executed(+n: Nat, +m: Nat, +old: W.Rows(), +c: Nat, +xs: W.Rows(), +ys: W.Rows(), +mask: S.Value,
             same: {n == 1n+m : Nat}, found: {mask == S.word(m) : S.Value},
             done: {D.scan(1n+S.rows(old),m,P.record(xs,c),old,c,S.word(0n)) == P.record(ys,c) : S.Value}) ->
  {begin(old,c,P.record(xs,c),S.word(n),mask) == P.record(ys,c) : S.Value}:
  +v = P.record(xs,c)
  +out = P.record(ys,c)
  %Equal.sym(S.Value,mask,S.word(m),found) : {begin(old,c,v,S.word(n),_) == out : S.Value}
  %Equal.sym(Nat,n,1n+m,same) : {begin(old,c,v,S.word(_),S.word(m)) == out : S.Value}
  %Equal.sym(S.Value,D.scan(1n+S.rows(old),m,v,old,c,S.word(0n)),out,done) : {post(_,v) == out : S.Value}
  {==}

def finished(+n: Nat, +m: Nat, +old: W.Rows(), +c: Nat, +xs: W.Rows(), +ys: W.Rows(),
             +same: {n == 1n+m : Nat}, clear: Q.Small(n),
             done: {D.scan(1n+S.rows(old),m,P.record(xs,c),old,c,S.word(0n)) == P.record(ys,c) : S.Value}) ->
  {before(old,c,S.word(n),S.table(xs)) == P.record(ys,c) : S.Value}:
  executed(n,m,old,c,xs,ys,S.calculate(S.Minus{},False{},S.Exact{},S.word(n),S.word(1n)),same,
           previous(n,m,S.Exact{},same,clear),done)

def completed(+old: W.Rows(), +c: Nat, +k: Nat, +fill: List<&2,S.Cell>,
              off: {W.present(S.materialize(fill)) == False{} : Bool}, +clear: Q.Small(Z.weight(k)),
              short: W.Less(Spare.live(old),1n+Z.weight(k)), old_size: Q.Small(S.rows(old))) ->
  {before(old,c,S.word(Z.weight(k)),S.table(S.repeated_cells(Z.weight(k),fill))) ==
   P.record(Copy.rebuilt(k,old,fill),c) : S.Value}:
  finished(Z.weight(k),Z.mask(k),old,c,S.repeated_cells(Z.weight(k),fill),Copy.rebuilt(k,old,fill),{==},clear,
    Copy.fresh(k,old,c,fill,off,C.exponent(k,clear),short,old_size))

def resize(+n: Nat, +m: Nat, +head: S.Cell, +tail: List<&2,S.Cell>, +same: {n == 1n+m : Nat},
           clear: Q.Small(n)) ->
  {S.fit_rows([],n,head <> tail) == S.table(S.repeated_cells(n,head <> tail)) : S.Value}:
  %Equal.sym(Nat,n,1n+m,same) : {S.fit_rows([],_,head <> tail) == S.table(S.repeated_cells(_,head <> tail)) : S.Value}
  fit(m,head,tail,%same : Q.Small(_) clear)

def resized(+old: W.Rows(), +c: Nat, +n: Nat, +fill: List<&2,S.Cell>, +result: S.Value,
            resized: {S.fit_rows([],n,fill) == S.table(S.repeated_cells(n,fill)) : S.Value},
            done: {before(old,c,S.word(n),S.table(S.repeated_cells(n,fill))) == result : S.Value}) ->
  {allocated(old,c,fill,S.word(n)) == result : S.Value}:
  %Equal.sym(S.Value,S.fit_rows([],n,fill),S.table(S.repeated_cells(n,fill)),resized) :
    {before(old,c,S.word(n),_) == result : S.Value}
  done

def installed(+old: W.Rows(), +c: Nat, +k: Nat, +head: S.Cell, +tail: List<&2,S.Cell>,
              off: {W.present(S.materialize(head <> tail)) == False{} : Bool}, +clear: Q.Small(Z.weight(k)),
              short: W.Less(Spare.live(old),1n+Z.weight(k)), old_size: Q.Small(S.rows(old))) ->
  {allocated(old,c,head <> tail,S.word(Z.weight(k))) == P.record(Copy.rebuilt(k,old,head <> tail),c) : S.Value}:
  +fill : List<&2,S.Cell> = head <> tail
  resized(old,c,Z.weight(k),fill,P.record(Copy.rebuilt(k,old,fill),c),
    resize(Z.weight(k),Z.mask(k),head,tail,{==},clear),completed(old,c,k,fill,off,clear,short,old_size))

def specialized(+old: W.Rows(), +c: Nat, +k: Nat, +w: Nat, end: {w == 31n : Nat},
                +clear: Q.Small(Z.weight(k)), short: W.Less(Spare.live(old),1n+Z.weight(k)), old_size: Q.Small(S.rows(old))) ->
  {allocated(old,c,[S.Ones{64n},S.Ones{1n+w},S.Scalar{0n}],S.word(Z.weight(k))) ==
   P.record(Copy.rebuilt(k,old,[S.Ones{64n},S.Ones{1n+w},S.Scalar{0n}]),c) : S.Value}:
  installed(old,c,k,S.Ones{64n},[S.Ones{1n+w},S.Scalar{0n}],V.sentinel(1n+w,V.signed(w,end)),clear,short,old_size)
