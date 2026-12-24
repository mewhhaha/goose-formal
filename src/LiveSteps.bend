import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./LiveCell.bend as V
import ./LiveFields.bend as A
import ./LiveSource.bend as L
import ./LiveState.bend as D
import ./MemoRows.bend as M
import ./PairWrites.bend as P
import ./RowPush.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeFrame.bend as N
import ./Token.bend as T

def On(b: Bool) -> Data: {b == True{} : Bool}
def In(i: Nat, xs: List<&2,List<&2,Nat>>) -> Data: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}
def Next(x: Nat) -> Data: {S.safe(S.Plus{},63n,x,1n) == True{} : Bool}
def state(c: D.Fixed, l: D.Life) -> S.Value: S.Good{D.record(c,l)}

# The number is its own low half with the sign extended. This is the entry
# condition of the two functions that mark a row.
def small(+i: Nat) -> Bool: Nat.is_eq(B.extend(31n,32n,B.low(32n,i)),i)

def at_least(+a: Bool, +b: Bool, +ok: On(b)) -> On(Bool.or(a,b)):
  match a:
    case True{}: {==}
    case False{}: ok

def small_fits(+i: Nat, +ok: On(small(i))) -> On(S.fits32(S.word(i))): at_least(Bool.not(Z.high(31n,i)),small(i),ok)

# Both lists take the low half of the index.
def pushed(+ys: List<&2,List<&2,Nat>>, +i: Nat, +ok: On(small(i))) ->
  {S.table(I.appended(ys,i)) == S.apply(~S.push_row,S.table(ys),R.cons(S.cast32(S.Exact{},S.word(i)),R.empty())) : S.Value}:
  %Equal.sym(Bool,S.fits32(S.word(i)),True{},small_fits(i,ok)) : {S.table(I.appended(ys,i)) ==
    S.apply(~S.push_row,S.table(ys),R.cons(S.within(_,S.apply(~S.narrow,S.word(32n),S.word(i))),R.empty())) : S.Value}
  {==}

def root_test(d: S.Value, a: S.Value, b: S.Value, e: S.Value, f: S.Value, g: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.invert(d),S.binary(S.Eq{},S.Exact{},a,S.word(0n))),
    S.binary(S.SignedLt32{},S.Exact{},b,S.word(0n))),S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},e,S.word(2n)),S.word(0n))),S.binary(S.Ne{},S.Exact{},f,g))

def four(+a: Bool, +b: Bool, +e: Bool, +f: Bool) ->
  {S.bit(Bool.and(Bool.and(Bool.and(a,b),e),Bool.not(f))) ==
   S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(True{}),S.bit(a)),S.bit(b)),S.bit(e)),S.bit(Bool.not(f))) : S.Value}:
  match a b e:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} e: {==}
    case False{} b e: {==}

def root_bit(+a: Nat, +b: Nat, +e: Nat, +f: Nat, +g: Nat) ->
  {S.bit(Bool.and(Bool.and(Bool.and(Nat.is_eq(a,0n),I.sign(b)),Nat.is_eq(B.masked(8n,e,2n),0n)),Bool.not(Nat.is_eq(f,g)))) ==
   root_test(S.bit(False{}),S.word(a),S.word(b),S.word(e),S.word(f),S.word(g)) : S.Value}:
  four(Nat.is_eq(a,0n),I.sign(b),Nat.is_eq(B.masked(8n,e,2n),0n),Nat.is_eq(f,g))

def root_asked(+c: D.Fixed, +l: D.Life, +i: Nat, +quiet: {S.bit(False{}) == S.member(state(c,l),143n) : S.Value}, +ok: In(i,D.roots(l))) ->
  {S.bit(D.dirty_root(l,i)) == root_test(S.member(state(c,l),143n),L.read(state(c,l),1n,S.word(i),1n),L.read(state(c,l),1n,S.word(i),13n),
     L.read(state(c,l),1n,S.word(i),16n),L.read(state(c,l),1n,S.word(i),5n),L.read(state(c,l),1n,S.word(i),4n)) : S.Value}:
  %quiet : {S.bit(D.dirty_root(l,i)) == root_test(_,L.read(state(c,l),1n,S.word(i),1n),L.read(state(c,l),1n,S.word(i),13n),
     L.read(state(c,l),1n,S.word(i),16n),L.read(state(c,l),1n,S.word(i),5n),L.read(state(c,l),1n,S.word(i),4n)) : S.Value}
  %A.read_roots(c,l,i,1n,ok) : {S.bit(D.dirty_root(l,i)) == root_test(S.bit(False{}),_,L.read(state(c,l),1n,S.word(i),13n),
     L.read(state(c,l),1n,S.word(i),16n),L.read(state(c,l),1n,S.word(i),5n),L.read(state(c,l),1n,S.word(i),4n)) : S.Value}
  %A.read_roots(c,l,i,13n,ok) : {S.bit(D.dirty_root(l,i)) == root_test(S.bit(False{}),S.word(D.at(D.roots(l),i,1n)),_,
     L.read(state(c,l),1n,S.word(i),16n),L.read(state(c,l),1n,S.word(i),5n),L.read(state(c,l),1n,S.word(i),4n)) : S.Value}
  %A.read_roots(c,l,i,16n,ok) : {S.bit(D.dirty_root(l,i)) == root_test(S.bit(False{}),S.word(D.at(D.roots(l),i,1n)),S.word(D.at(D.roots(l),i,13n)),
     _,L.read(state(c,l),1n,S.word(i),5n),L.read(state(c,l),1n,S.word(i),4n)) : S.Value}
  %A.read_roots(c,l,i,5n,ok) : {S.bit(D.dirty_root(l,i)) == root_test(S.bit(False{}),S.word(D.at(D.roots(l),i,1n)),S.word(D.at(D.roots(l),i,13n)),
     S.word(D.at(D.roots(l),i,16n)),_,L.read(state(c,l),1n,S.word(i),4n)) : S.Value}
  %A.read_roots(c,l,i,4n,ok) : {S.bit(D.dirty_root(l,i)) == root_test(S.bit(False{}),S.word(D.at(D.roots(l),i,1n)),S.word(D.at(D.roots(l),i,13n)),
     S.word(D.at(D.roots(l),i,16n)),S.word(D.at(D.roots(l),i,5n)),_) : S.Value}
  root_bit(D.at(D.roots(l),i,1n),D.at(D.roots(l),i,13n),D.at(D.roots(l),i,16n),D.at(D.roots(l),i,5n),D.at(D.roots(l),i,4n))

# The code after a stored field reads it from the new state.
def after_rooted(v: S.Value, i: Nat) -> S.Value:
  S.chain(v,+v => S.update(S.apply(~S.push_row,S.member(v,249n),R.cons(S.cast32(S.Exact{},S.word(i)),R.empty())),v,249n))

def listed_root(+c: D.Fixed, +l: D.Life, +i: Nat, +fit: On(small(i))) ->
  {state(c,D.with_marked(l,I.appended(D.marked(l),i))) == after_rooted(state(c,l),i) : S.Value}:
  %A.get_marked(c,l) : {state(c,D.with_marked(l,I.appended(D.marked(l),i))) ==
    S.update(S.apply(~S.push_row,_,R.cons(S.cast32(S.Exact{},S.word(i)),R.empty())),state(c,l),249n) : S.Value}
  %pushed(D.marked(l),i,fit) : {state(c,D.with_marked(l,I.appended(D.marked(l),i))) == S.update(_,state(c,l),249n) : S.Value}
  A.set_marked(c,l,I.appended(D.marked(l),i))

def rooted(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +i: Nat, +ok: In(i,D.roots(l)), +fit: On(small(i))) ->
  {state(c,D.root_marked(l,i)) == L.rooted_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(i),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +v = I.raised(D.at(D.roots(l),i,16n))
  +t : D.Life = D.with_roots(l,S.replaced(D.roots(l),i,16n,v))
  %A.get_roots(c,l) : {state(c,D.root_marked(l,i)) == after_rooted(S.update(L.put(_,S.word(i),16n,S.binary(S.BitOr{8n},S.Exact{},L.read(state(c,l),1n,S.word(i),16n),S.word(2n))),state(c,l),1n),i) : S.Value}
  %A.read_roots(c,l,i,16n,ok) : {state(c,D.root_marked(l,i)) == after_rooted(S.update(L.put(S.table(D.roots(l)),S.word(i),16n,S.binary(S.BitOr{8n},S.Exact{},_,S.word(2n))),state(c,l),1n),i) : S.Value}
  %A.put_in(D.roots(l),i,16n,v,ok) : {state(c,D.root_marked(l,i)) == after_rooted(S.update(_,state(c,l),1n),i) : S.Value}
  %A.set_roots(c,l,S.replaced(D.roots(l),i,16n,v)) : {state(c,D.root_marked(l,i)) == after_rooted(_,i) : S.Value}
  listed_root(c,t,i,fit)

def rooted_or_not(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +i: Nat, +quiet: {S.bit(False{}) == S.member(state(c,l),143n) : S.Value},
                  +ok: In(i,D.roots(l)), +fit: On(small(i))) ->
  {state(c,D.pick(D.dirty_root(l,i),D.root_marked(l,i),l)) == L.root_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(i),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +b = D.dirty_root(l,i)
  %root_asked(c,l,i,quiet,ok) : {state(c,D.pick(b,D.root_marked(l,i),l)) == S.choose(_,L.rooted_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(i),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),state(c,l)) : S.Value}
  %rooted(c,l,x,on,i,ok,fit) : {state(c,D.pick(b,D.root_marked(l,i),l)) == S.choose(S.bit(b),_,state(c,l)) : S.Value}
  A.settle(c,b,D.root_marked(l,i),l)

def parent(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +quiet: {S.bit(False{}) == S.member(state(c,l),143n) : S.Value}, +inside: In(x,D.cells(l)),
           +ok: In(D.wide(D.at(D.cells(l),x,2n)),D.roots(l)), +fit: On(small(D.wide(D.at(D.cells(l),x,2n))))) ->
  {state(c,D.pick(D.dirty_root(l,D.wide(D.at(D.cells(l),x,2n))),D.root_marked(l,D.wide(D.at(D.cells(l),x,2n))),l)) == L.leave_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +i = D.wide(D.at(D.cells(l),x,2n))
  %A.read_cells(c,l,x,2n,inside) : {state(c,D.pick(D.dirty_root(l,i),D.root_marked(l,i),l)) ==
    S.seq(S.widen32(_),L.root_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.widen32(_),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
  rooted_or_not(c,l,x,on,i,quiet,ok,fit)

def cell_test(d: S.Value, z: S.Value, a: S.Value, f: S.Value, g: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.invert(d),S.binary(S.Eq{},S.Exact{},z,S.word(0n))),
    S.invert(S.binary(S.Ne{},S.Exact{},a,S.word(0n)))),S.binary(S.Ne{},S.Exact{},f,g))

def three(+a: Bool, +f: Bool) ->
  {S.bit(Bool.and(a,Bool.not(f))) == S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(True{}),S.invert(S.bit(Bool.not(a)))),S.bit(Bool.not(f))) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def outside(+z: Bool, +ok: On(z)) -> {S.bit(True{}) == S.bit(z) : S.Value}:
  %Equal.sym(Bool,z,True{},ok) : {S.bit(True{}) == S.bit(_) : S.Value}
  {==}

def cell_bit(+z: Nat, +a: Nat, +f: Nat, +g: Nat, +zero: On(Nat.is_eq(z,0n))) ->
  {S.bit(Bool.and(Nat.is_eq(a,0n),Bool.not(Nat.is_eq(f,g)))) == cell_test(S.bit(False{}),S.word(z),S.word(a),S.word(f),S.word(g)) : S.Value}:
  +test = S.bit(Bool.and(Nat.is_eq(a,0n),Bool.not(Nat.is_eq(f,g))))
  %outside(Nat.is_eq(z,0n),zero) : {test == S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},_,S.invert(S.bit(Bool.not(Nat.is_eq(a,0n))))),S.bit(Bool.not(Nat.is_eq(f,g)))) : S.Value}
  three(Nat.is_eq(a,0n),Nat.is_eq(f,g))

def cell_asked(+c: D.Fixed, +l: D.Life, +x: Nat, +quiet: {S.bit(False{}) == S.member(state(c,l),143n) : S.Value}, +inside: In(x,D.cells(l)), +zero: On(D.outermost(l,x))) ->
  {S.bit(D.dirty_cell(l,x)) == cell_test(S.member(state(c,l),143n),L.read(state(c,l),7n,S.word(x),1n),L.read(state(c,l),7n,S.word(x),14n),L.read(state(c,l),7n,S.word(x),5n),L.read(state(c,l),7n,S.word(x),4n)) : S.Value}:
  +test = S.bit(D.dirty_cell(l,x))
  %quiet : {test == cell_test(_,L.read(state(c,l),7n,S.word(x),1n),L.read(state(c,l),7n,S.word(x),14n),L.read(state(c,l),7n,S.word(x),5n),L.read(state(c,l),7n,S.word(x),4n)) : S.Value}
  %A.read_cells(c,l,x,1n,inside) : {test == cell_test(S.bit(False{}),_,L.read(state(c,l),7n,S.word(x),14n),L.read(state(c,l),7n,S.word(x),5n),L.read(state(c,l),7n,S.word(x),4n)) : S.Value}
  %A.read_cells(c,l,x,14n,inside) : {test == cell_test(S.bit(False{}),S.word(D.at(D.cells(l),x,1n)),_,L.read(state(c,l),7n,S.word(x),5n),L.read(state(c,l),7n,S.word(x),4n)) : S.Value}
  %A.read_cells(c,l,x,5n,inside) : {test == cell_test(S.bit(False{}),S.word(D.at(D.cells(l),x,1n)),S.word(D.at(D.cells(l),x,14n)),_,L.read(state(c,l),7n,S.word(x),4n)) : S.Value}
  %A.read_cells(c,l,x,4n,inside) : {test == cell_test(S.bit(False{}),S.word(D.at(D.cells(l),x,1n)),S.word(D.at(D.cells(l),x,14n)),S.word(D.at(D.cells(l),x,5n)),_) : S.Value}
  cell_bit(D.at(D.cells(l),x,1n),D.at(D.cells(l),x,14n),D.at(D.cells(l),x,5n),D.at(D.cells(l),x,4n),zero)

def after_flagged(v: S.Value, i: Nat) -> S.Value:
  S.chain(v,+v => S.update(S.apply(~S.push_row,S.member(v,248n),R.cons(S.cast32(S.Exact{},S.word(i)),R.empty())),v,248n))

def listed_cell(+c: D.Fixed, +l: D.Life, +i: Nat, +fit: On(small(i))) ->
  {state(c,D.with_dirty(l,I.appended(D.dirty(l),i))) == after_flagged(state(c,l),i) : S.Value}:
  %A.get_dirty(c,l) : {state(c,D.with_dirty(l,I.appended(D.dirty(l),i))) ==
    S.update(S.apply(~S.push_row,_,R.cons(S.cast32(S.Exact{},S.word(i)),R.empty())),state(c,l),248n) : S.Value}
  %pushed(D.dirty(l),i,fit) : {state(c,D.with_dirty(l,I.appended(D.dirty(l),i))) == S.update(_,state(c,l),248n) : S.Value}
  A.set_dirty(c,l,I.appended(D.dirty(l),i))

def flagged(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: In(x,D.cells(l)), +fit: On(small(x))) ->
  {state(c,D.cell_marked(l,x)) == L.flagged_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +t : D.Life = D.with_cells(l,S.replaced(D.cells(l),x,14n,1n))
  %A.get_cells(c,l) : {state(c,D.cell_marked(l,x)) == after_flagged(S.update(L.put(_,S.word(x),14n,S.word(1n)),state(c,l),7n),x) : S.Value}
  %A.put_in(D.cells(l),x,14n,1n,inside) : {state(c,D.cell_marked(l,x)) == after_flagged(S.update(_,state(c,l),7n),x) : S.Value}
  %A.set_cells(c,l,S.replaced(D.cells(l),x,14n,1n)) : {state(c,D.cell_marked(l,x)) == after_flagged(_,x) : S.Value}
  listed_cell(c,t,x,fit)

def then_leave(v: S.Value, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value:
  S.chain(v,+v => L.leave_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))))

def flagged_or_not(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +quiet: {S.bit(False{}) == S.member(state(c,l),143n) : S.Value}, +inside: In(x,D.cells(l)), +zero: On(D.outermost(l,x)), +fit: On(small(x))) ->
  {then_leave(state(c,D.pick(D.dirty_cell(l,x),D.cell_marked(l,x),l)),c,l,x,on) == L.cell_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +b = D.dirty_cell(l,x)
  +new : S.Value = then_leave(state(c,D.pick(b,D.cell_marked(l,x),l)),c,l,x,on)
  %cell_asked(c,l,x,quiet,inside,zero) : {new == then_leave(S.choose(_,L.flagged_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),state(c,l)),c,l,x,on) : S.Value}
  %flagged(c,l,x,on,inside,fit) : {new == then_leave(S.choose(S.bit(b),_,state(c,l)),c,l,x,on) : S.Value}
  %A.settle(c,b,D.cell_marked(l,x),l) : {new == then_leave(_,c,l,x,on) : S.Value}
  {==}

def Quiet(c: D.Fixed) -> Data: {D.discovery(c) == False{} : Bool}
def silent(+c: D.Fixed, +l: D.Life, +q: Quiet(c)) -> {S.bit(False{}) == S.member(state(c,l),143n) : S.Value}:
  %q : {S.bit(_) == S.member(state(c,l),143n) : S.Value}
  A.get_discovery(c,l)

# The row number that a cell keeps for its root, and a root in range.
def root_of(l: D.Life, x: Nat) -> Nat: D.wide(D.at(D.cells(l),x,2n))
def Root(+l: D.Life, +x: Nat) -> Data: {Bool.and(Nat.is_lt(root_of(l,x),S.rows(D.roots(l))),small(root_of(l,x))) == True{} : Bool}

def first_of(+a: Bool, +b: Bool, +ok: On(Bool.and(a,b))) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def second_of(+a: Bool, +b: Bool, +ok: On(Bool.and(a,b))) -> {b == True{} : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: ok
    case False{} True{}: {==}
    case False{} False{}: ok

def root_kept(+l: D.Life, +x: Nat, +ok: Root(l,x)) -> Root(D.cell_marked(l,x),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      %Equal.sym(Nat,D.at(S.replaced(cells,x,14n,1n),x,2n),D.at(cells,x,2n),N.field(cells,x,x,2n,14n,1n,Unit{})) :
        {Bool.and(Nat.is_lt(D.wide(_),S.rows(roots)),small(D.wide(_))) == True{} : Bool}
      ok

def rows_kept(+l: D.Life, +x: Nat, +inside: In(x,D.cells(l))) -> In(x,D.cells(D.cell_marked(l,x))):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      %Equal.sym(Nat,S.rows(S.replaced(cells,x,14n,1n)),S.rows(cells),M.length(cells,x,14n,1n)) : {Nat.is_lt(x,_) == True{} : Bool}
      inside

def marked_root(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +q: Quiet(c), +inside: In(x,D.cells(l)), +ok: Root(l,x)) ->
  {state(c,D.pick(D.dirty_root(l,root_of(l,x)),D.root_marked(l,root_of(l,x)),l)) == L.leave_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +a = Nat.is_lt(root_of(l,x),S.rows(D.roots(l)))
  +b = small(root_of(l,x))
  parent(c,l,x,on,silent(c,l,q),inside,first_of(a,b,ok),second_of(a,b,ok))

def after_cell(l: D.Life, +x: Nat) -> D.Life:
  +l = l
  D.pick(D.dirty_root(l,root_of(l,x)),D.root_marked(l,root_of(l,x)),l)

def either_cell(+c: D.Fixed, +b: Bool, +new: D.Life, +old: D.Life, +x: Nat, +on: Bool,
                yes: {state(c,after_cell(new,x)) == L.leave_src(S.Exact{},state(c,new),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value},
                no: {state(c,after_cell(old,x)) == L.leave_src(S.Exact{},state(c,old),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}) ->
  {state(c,after_cell(D.pick(b,new,old),x)) == then_leave(state(c,D.pick(b,new,old)),c,old,x,on) : S.Value}:
  match b:
    case True{}: yes
    case False{}: no

def both_marked(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +q: Quiet(c), +inside: In(x,D.cells(l)), +zero: On(D.outermost(l,x)), +fit: On(small(x)), +ok: Root(l,x)) ->
  {state(c,D.marked_both(l,x)) == L.cell_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +t = D.cell_marked(l,x)
  %flagged_or_not(c,l,x,on,silent(c,l,q),inside,zero,fit) : {state(c,D.marked_both(l,x)) == _ : S.Value}
  either_cell(c,D.dirty_cell(l,x),t,l,x,on,
    marked_root(c,t,x,on,q,rows_kept(l,x,inside),root_kept(l,x,ok)),marked_root(c,l,x,on,q,inside,ok))

def when(+c: D.Fixed, +b: Bool, +new: D.Life, +old: D.Life, +y: S.Value, yes: @e:On(b) -> {state(c,new) == y : S.Value}) ->
  {state(c,D.pick(b,new,old)) == S.choose(S.bit(b),y,state(c,old)) : S.Value}:
  match b:
    case True{}: yes({==})
    case False{}: {==}

def in_frame_zero(+c: D.Fixed, +l: D.Life, +x: Nat, +inside: In(x,D.cells(l))) ->
  {S.bit(D.outermost(l,x)) == L.at_root(S.Exact{},state(c,l),S.word(x)) : S.Value}:
  %A.read_cells(c,l,x,1n,inside) : {S.bit(D.outermost(l,x)) == S.binary(S.Eq{},S.Exact{},_,S.word(0n)) : S.Value}
  {==}

def publish(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +q: Quiet(c), +inside: In(x,D.cells(l)), +fit: On(small(x)), +ok: Root(l,x), +next: Next(D.epoch(l))) ->
  {state(c,D.pick(D.outermost(l,x),D.marked_both(D.with_epoch(l,D.more(D.epoch(l))),x),l)) == L.publish_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_epoch(l,D.more(epoch))
      +z = D.outermost(l,x)
      %in_frame_zero(c,l,x,inside) : {state(c,D.pick(z,D.marked_both(t,x),l)) == S.choose(_,S.bind(L.more(S.Exact{},state(c,l),130n),+v => L.cell_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),state(c,l)) : S.Value}
      %A.more_epoch(c,l,next) : {state(c,D.pick(z,D.marked_both(t,x),l)) == S.choose(S.bit(z),S.bind(_,+v => L.cell_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),state(c,l)) : S.Value}
      when(c,z,D.marked_both(t,x),l,L.cell_src(S.Exact{},state(c,t),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),e => both_marked(c,t,x,on,q,inside,e,fit,ok))

# The counter of the class frame that the code runs in, if there is one.
def ruled(c: D.Fixed) -> Bool: Cmp.is_gt(D.signed(D.island(c),0n))
def Ruled(+c: D.Fixed, +l: D.Life) -> Data:
  {Bool.or(Bool.not(ruled(c)),Bool.and(Nat.is_lt(D.island(c),S.rows(D.frames(l))),S.safe(S.Plus{},63n,D.at(D.frames(l),D.island(c),95n),1n))) == True{} : Bool}

def meant(+a: Bool, +b: Bool, +yes: On(a), +ok: On(Bool.or(Bool.not(a),b))) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({b == True{} : Bool},T.yes(S.bit(False{}),%yes : {S.bit(False{}) == S.bit(_) : S.Value} {==}))

def ruling(+c: D.Fixed, +l: D.Life, i: S.Value) -> S.Value:
  +i = i
  S.update(L.put(S.member(state(c,l),9n),i,95n,S.calculate(S.Plus{},False{},S.Exact{},S.apply(~S.column,S.member(state(c,l),9n),S.apply(~S.pair,i,S.word(95n))),S.word(1n))),state(c,l),9n)

def ruled_frames(c: D.Fixed, l: D.Life) -> List<&2,List<&2,Nat>>:
  +c = c
  +l = l
  S.replaced(D.frames(l),D.island(c),95n,D.more(D.at(D.frames(l),D.island(c),95n)))

def ruled_in(+c: D.Fixed, +l: D.Life, +a: In(D.island(c),D.frames(l)), +b: Next(D.at(D.frames(l),D.island(c),95n))) ->
  {state(c,D.with_frames(l,ruled_frames(c,l))) == ruling(c,l,S.word(D.island(c))) : S.Value}:
  +i = D.island(c)
  +new = state(c,D.with_frames(l,ruled_frames(c,l)))
  +x = D.at(D.frames(l),i,95n)
  %A.read_frames(c,l,i,95n,a) : {new == S.update(L.put(S.member(state(c,l),9n),S.word(i),95n,S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n))),state(c,l),9n) : S.Value}
  %A.get_frames(c,l) : {new == S.update(L.put(_,S.word(i),95n,S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(1n))),state(c,l),9n) : S.Value}
  %A.next_in(x,b) : {new == S.update(L.put(S.table(D.frames(l)),S.word(i),95n,_),state(c,l),9n) : S.Value}
  %A.put_in(D.frames(l),i,95n,D.more(x),a) : {new == S.update(_,state(c,l),9n) : S.Value}
  A.set_frames(c,l,ruled_frames(c,l))

def ruled_by(+c: D.Fixed, +l: D.Life, +ok: On(Bool.and(Nat.is_lt(D.island(c),S.rows(D.frames(l))),S.safe(S.Plus{},63n,D.at(D.frames(l),D.island(c),95n),1n)))) ->
  {state(c,D.with_frames(l,ruled_frames(c,l))) == ruling(c,l,S.word(D.island(c))) : S.Value}:
  +a = Nat.is_lt(D.island(c),S.rows(D.frames(l)))
  +b = S.safe(S.Plus{},63n,D.at(D.frames(l),D.island(c),95n),1n)
  ruled_in(c,l,first_of(a,b,ok),second_of(a,b,ok))

def ruled_when(+c: D.Fixed, +l: D.Life, +b: Bool, +y: S.Value, yes: @e:On(b) -> {state(c,D.with_frames(l,ruled_frames(c,l))) == y : S.Value}) ->
  {state(c,D.with_frames(l,D.stored(b,ruled_frames(c,l),D.frames(l)))) == S.choose(S.bit(b),y,state(c,l)) : S.Value}:
  match b:
    case True{}: yes({==})
    case False{}: A.pick_frames(c,l,False{},ruled_frames(c,l))

def island(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Ruled(c,l)) ->
  {S.bind(state(c,D.with_frames(l,D.stored(ruled(c),ruled_frames(c,l),D.frames(l)))),+v => L.publish_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) == L.island_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +i = D.island(c)
  +new = D.with_frames(l,D.stored(ruled(c),ruled_frames(c,l),D.frames(l)))
  +left = S.bind(state(c,new),+v => L.publish_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))))
  +in = Nat.is_lt(i,S.rows(D.frames(l)))
  +up = S.safe(S.Plus{},63n,D.at(D.frames(l),i,95n),1n)
  %A.get_island(c,l) : {left == S.bind(S.choose(S.binary(S.SignedGt{},S.Exact{},_,S.word(0n)),ruling(c,l,_),state(c,l)),+v => L.publish_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
  %ruled_when(c,l,ruled(c),ruling(c,l,S.word(i)),e => ruled_by(c,l,meant(ruled(c),Bool.and(in,up),e,ok))) :
    {left == S.bind(_,+v => L.publish_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
  {==}

def quiet_of(+b: Bool, +e: On(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Equal.sym(Bool,False{},True{},e)

def Both(A: Data, B: Data) -> Data: +Sigma<A, _ => B>

# What the update of a live holder outside a discovery pass needs.
def Growing(+c: D.Fixed, +l: D.Life, +x: Nat) -> Data:
  Both(In(x,D.cells(l)),Both(On(small(x)),Both(Root(l,x),Both(Next(D.epoch(l)),Both(Next(D.grown(l)),Ruled(c,l))))))

def grown(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +q: Quiet(c), +ok: Growing(c,l,x)) ->
  {state(c,D.published(c,l,x)) == L.island_src(S.Exact{},state(c,D.with_grown(l,D.more(D.grown(l)))),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = ok
      (fit,rest) = rest
      (rooted,rest) = rest
      (seen,rest) = rest
      (more,near) = rest
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_grown(l,D.more(grown))
      +u : D.Life = D.with_frames(t,D.stored(ruled(c),ruled_frames(c,t),D.frames(t)))
      %island(c,t,x,on,near) : {state(c,D.published(c,l,x)) == _ : S.Value}
      publish(c,u,x,on,q,inside,fit,rooted,seen)

def grow(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Growing(c,l,x)) ->
  {state(c,D.pick(Bool.not(D.discovery(c)),D.published(c,l,x),l)) == L.grow_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  (inside,rest) = ok
  (fit,rest) = rest
  (rooted,rest) = rest
  (seen,rest) = rest
  (more,near) = rest
  +left = state(c,D.pick(Bool.not(D.discovery(c)),D.published(c,l,x),l))
  %A.get_discovery(c,l) : {left == S.choose(S.invert(_),S.bind(L.more(S.Exact{},state(c,l),129n),+v => L.island_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),state(c,l)) : S.Value}
  %A.more_grown(c,l,more) : {left == S.choose(S.bit(Bool.not(D.discovery(c))),S.bind(_,+v => L.island_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),state(c,l)) : S.Value}
  when(c,Bool.not(D.discovery(c)),D.published(c,l,x),l,L.island_src(S.Exact{},state(c,D.with_grown(l,D.more(D.grown(l)))),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),
    e => grown(c,l,x,on,quiet_of(D.discovery(c),e),ok))

# The words that hold the bit of a cell exist in every table.
def Placed(+x: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> Data: Both(In(P.group(x),xs),In(P.group(P.group(x)),ys))
def Listed(+l: D.Life, +x: Nat) -> Data:
  Both(Placed(x,D.bits(l),D.words(l)),Both(Placed(x,D.holding(l),D.groups(l)),Placed(x,D.local(l),D.nearby(l))))

def unless(+c: D.Fixed, +b: Bool, +new: D.Life, +old: D.Life, +y: S.Value, yes: {state(c,new) == y : S.Value}) ->
  {state(c,D.pick(b,old,new)) == S.choose(S.bit(Bool.not(b)),y,state(c,old)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: yes

def emptied_bits(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Placed(x,D.bits(l),D.words(l))) ->
  {state(c,D.with_words(l,D.summed(False{},D.bits(l),D.words(l),P.group(x)))) ==
   S.choose(L.empty(S.Exact{},state(c,l),85n,S.word(P.group(x))),L.edit(S.Exact{},S.AndNot64{},state(c,l),86n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),state(c,l)) : S.Value}:
  (first,second) = ok
  +left = state(c,D.with_words(l,D.summed(False{},D.bits(l),D.words(l),P.group(x))))
  %A.read_bits(c,l,P.group(x),0n,first) : {left == S.choose(S.binary(S.Eq{},S.Exact{},_,S.word(0n)),L.edit(S.Exact{},S.AndNot64{},state(c,l),86n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),state(c,l)) : S.Value}
  %A.edit_words(c,l,False{},P.group(P.group(x)),V.mask(P.group(x)),second) : {left == S.choose(S.bit(Nat.is_eq(D.at(D.bits(l),P.group(x),0n),0n)),_,state(c,l)) : S.Value}
  A.pick_words(c,l,Nat.is_eq(D.at(D.bits(l),P.group(x),0n),0n),D.turned(False{},D.words(l),P.group(x)))

def emptied_holding(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Placed(x,D.holding(l),D.groups(l))) ->
  {state(c,D.with_groups(l,D.summed(False{},D.holding(l),D.groups(l),P.group(x)))) ==
   S.choose(L.empty(S.Exact{},state(c,l),88n,S.word(P.group(x))),L.edit(S.Exact{},S.AndNot64{},state(c,l),89n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),state(c,l)) : S.Value}:
  (first,second) = ok
  +left = state(c,D.with_groups(l,D.summed(False{},D.holding(l),D.groups(l),P.group(x))))
  %A.read_holding(c,l,P.group(x),0n,first) : {left == S.choose(S.binary(S.Eq{},S.Exact{},_,S.word(0n)),L.edit(S.Exact{},S.AndNot64{},state(c,l),89n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),state(c,l)) : S.Value}
  %A.edit_groups(c,l,False{},P.group(P.group(x)),V.mask(P.group(x)),second) : {left == S.choose(S.bit(Nat.is_eq(D.at(D.holding(l),P.group(x),0n),0n)),_,state(c,l)) : S.Value}
  A.pick_groups(c,l,Nat.is_eq(D.at(D.holding(l),P.group(x),0n),0n),D.turned(False{},D.groups(l),P.group(x)))

def emptied_local(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Placed(x,D.local(l),D.nearby(l))) ->
  {state(c,D.with_nearby(l,D.summed(False{},D.local(l),D.nearby(l),P.group(x)))) ==
   S.choose(L.empty(S.Exact{},state(c,l),214n,S.word(P.group(x))),L.edit(S.Exact{},S.AndNot64{},state(c,l),215n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),state(c,l)) : S.Value}:
  (first,second) = ok
  +left = state(c,D.with_nearby(l,D.summed(False{},D.local(l),D.nearby(l),P.group(x))))
  %A.read_local(c,l,P.group(x),0n,first) : {left == S.choose(S.binary(S.Eq{},S.Exact{},_,S.word(0n)),L.edit(S.Exact{},S.AndNot64{},state(c,l),215n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),state(c,l)) : S.Value}
  %A.edit_nearby(c,l,False{},P.group(P.group(x)),V.mask(P.group(x)),second) : {left == S.choose(S.bit(Nat.is_eq(D.at(D.local(l),P.group(x),0n),0n)),_,state(c,l)) : S.Value}
  A.pick_nearby(c,l,Nat.is_eq(D.at(D.local(l),P.group(x),0n),0n),D.turned(False{},D.nearby(l),P.group(x)))

def rows_of(+on: Bool, +xs: List<&2,List<&2,Nat>>, +x: Nat) -> {S.rows(D.turned(on,xs,x)) == S.rows(xs) : Nat}:
  M.length(xs,P.group(x),0n,P.word(D.edit(on),P.cell(xs,P.group(x)),V.mask(x)))

# Holders of one frame have tables of their own.
def kept_up(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Placed(x,D.local(l),D.nearby(l))) ->
  {state(c,D.kept(l,x,True{})) == S.chain(L.edit(S.Exact{},S.BitOr{64n},state(c,l),214n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.set215_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (first,second) = ok
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_local(l,D.turned(True{},local,x))
      %A.edit_local(c,l,True{},P.group(x),V.mask(x),first) : {state(c,D.kept(l,x,True{})) == S.chain(_,+v => L.set215_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
      A.edit_nearby(c,t,True{},P.group(P.group(x)),V.mask(P.group(x)),second)

def kept_down(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Placed(x,D.local(l),D.nearby(l))) ->
  {state(c,D.kept(l,x,False{})) == S.chain(L.edit(S.Exact{},S.AndNot64{},state(c,l),214n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.clear215_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (first,second) = ok
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +zs = D.turned(False{},local,x)
      +t : D.Life = D.with_local(l,zs)
      %A.edit_local(c,l,False{},P.group(x),V.mask(x),first) : {state(c,D.kept(l,x,False{})) == S.chain(_,+v => L.clear215_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
      emptied_local(c,t,x,(%Equal.sym(Nat,S.rows(zs),S.rows(local),rows_of(False{},local,x)) : {Nat.is_lt(P.group(x),_) == True{} : Bool} first,second))

def after_up(+c: D.Fixed, +l: D.Life, +x: Nat) -> D.Life:
  D.pick(Bool.not(D.discovery(c)),D.published(c,l,x),l)

def either_grown(+c: D.Fixed, +b: Bool, +p: D.Life, +q: D.Life, +x: Nat,
                 yes: {state(c,after_up(c,p,x)) == L.grow_src(S.Exact{},state(c,p),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value},
                 no: {state(c,after_up(c,q,x)) == L.grow_src(S.Exact{},state(c,q),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}) ->
  {state(c,after_up(c,D.pick(b,p,q),x)) == S.bind(state(c,D.pick(b,p,q)),+v => L.grow_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}:
  match b:
    case True{}: yes
    case False{}: no

def kept_grows(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Growing(c,l,x)) -> Growing(c,D.kept(l,x,True{}),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def held_grows(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Growing(c,l,x)) -> Growing(c,D.held(l,x,True{}),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def nearby_up(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Placed(x,D.local(l),D.nearby(l)), +more: Growing(c,l,x)) ->
  {state(c,after_up(c,D.pick(D.shared(c,x),l,D.kept(l,x,True{})),x)) == L.nearby_src(S.Exact{},state(c,l),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +k = D.kept(l,x,True{})
  %unless(c,D.shared(c,x),k,l,S.chain(L.edit(S.Exact{},S.BitOr{64n},state(c,l),214n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.set215_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),kept_up(c,l,x,ok)) :
    {state(c,after_up(c,D.pick(D.shared(c,x),l,k),x)) == S.bind(_,+v => L.grow_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
  either_grown(c,D.shared(c,x),l,k,x,grow(c,l,x,True{},more),grow(c,k,x,True{},kept_grows(c,l,x,more)))

def nearby_down(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Placed(x,D.local(l),D.nearby(l))) ->
  {state(c,D.pick(D.shared(c,x),l,D.kept(l,x,False{}))) == L.unlocal_src(S.Exact{},state(c,l),S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  unless(c,D.shared(c,x),D.kept(l,x,False{}),l,S.chain(L.edit(S.Exact{},S.AndNot64{},state(c,l),214n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.clear215_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),kept_down(c,l,x,ok))

def held_then(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> D.Life:
  +h : D.Life = D.held(l,x,on)
  +h : D.Life = D.pick(D.shared(c,x),h,D.kept(h,x,on))
  D.pick(Bool.and(on,Bool.not(D.discovery(c))),D.published(c,h,x),h)

def Kept(+l: D.Life, +x: Nat) -> Data: Both(Placed(x,D.holding(l),D.groups(l)),Placed(x,D.local(l),D.nearby(l)))

# One edit and the steps after it, for any steps. With the real ones spelled out,
# the kernel would run both sides to their ends.
def after_edit(s: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value,
               +a: S.Atom, +z: S.Atom, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value, +end: S.Value, +first: S.Value, +second: S.Value,
               +one: {S.Good{a} == first : S.Value},
               +same: {S.chain(second,+v => k(S.Exact{},v,x,y,r,w,b,q,h)) == s(S.Exact{},S.Good{a},x,y,r,w,b,q,h) : S.Value},
               +two: {S.Good{z} == second : S.Value},
               +rest: {end == k(S.Exact{},S.Good{z},x,y,r,w,b,q,h) : S.Value}) ->
  {end == S.chain(first,+v => s(S.Exact{},v,x,y,r,w,b,q,h)) : S.Value}:
  %one : {end == S.chain(_,+v => s(S.Exact{},v,x,y,r,w,b,q,h)) : S.Value}
  %same : {end == _ : S.Value}
  %two : {end == S.chain(_,+v => k(S.Exact{},v,x,y,r,w,b,q,h)) : S.Value}
  rest

def set89_is(+v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.chain(L.edit(S.Exact{},S.BitOr{64n},v,89n,L.high(w),q),+v => L.nearby_src(S.Exact{},v,x,y,r,w,b,q,h)) == L.set89_src(S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def holder_up(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Kept(l,x), +more: Growing(c,l,x)) ->
  {state(c,held_then(c,l,x,True{})) == S.chain(L.edit(S.Exact{},S.BitOr{64n},state(c,l),88n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.set89_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (here,near) = ok
      (first,second) = here
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_holding(l,D.turned(True{},holding,x))
      +new = state(c,held_then(c,l,x,True{}))
      after_edit(L.set89_src,L.nearby_src,D.record(c,t),D.record(c,D.held(l,x,True{})),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)),new,
        L.edit(S.Exact{},S.BitOr{64n},state(c,l),88n,S.word(P.group(x)),S.word(V.mask(x))),
        L.edit(S.Exact{},S.BitOr{64n},state(c,t),89n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),
        A.edit_holding(c,l,True{},P.group(x),V.mask(x),first),
        set89_is(state(c,t),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),
        A.edit_groups(c,t,True{},P.group(P.group(x)),V.mask(P.group(x)),second),
        nearby_up(c,D.held(l,x,True{}),x,near,held_grows(c,l,x,more)))

def holder_down(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Kept(l,x)) ->
  {state(c,held_then(c,l,x,False{})) == S.chain(L.edit(S.Exact{},S.AndNot64{},state(c,l),88n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.clear89_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (here,near) = ok
      (first,second) = here
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +zs = D.turned(False{},holding,x)
      +t : D.Life = D.with_holding(l,zs)
      +new = state(c,held_then(c,l,x,False{}))
      %A.edit_holding(c,l,False{},P.group(x),V.mask(x),first) : {new == S.chain(_,+v => L.clear89_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
      %emptied_holding(c,t,x,(%Equal.sym(Nat,S.rows(zs),S.rows(holding),rows_of(False{},holding,x)) : {Nat.is_lt(P.group(x),_) == True{} : Bool} first,second)) :
        {new == S.bind(_,+v => L.unlocal_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
      nearby_down(c,D.held(l,x,False{}),x,near)

def listed_grows(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Growing(c,l,x)) -> Growing(c,D.listed(l,x,True{}),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def set86_is(+v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.chain(L.edit(S.Exact{},S.BitOr{64n},v,86n,L.high(w),q),+v => L.held_up_src(S.Exact{},v,x,y,r,w,b,q,h)) == L.set86_src(S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def held_up_is(+v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.choose(h,S.chain(L.edit(S.Exact{},S.BitOr{64n},v,88n,w,b),+v => L.set89_src(S.Exact{},v,x,y,r,w,b,q,h)),v) == L.held_up_src(S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def sides_on(+v: S.Value, +x: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.chain(L.edit(S.Exact{},S.BitOr{64n},v,85n,w,b),+v => L.set86_src(S.Exact{},v,x,S.bit(True{}),r,w,b,q,h)) == L.sides_src(S.Exact{},v,x,S.bit(True{}),r,w,b,q,h) : S.Value}: {==}

def sides_up(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Listed(l,x), +more: Growing(c,l,x)) ->
  {state(c,D.written(c,l,x,True{})) == L.sides_src(S.Exact{},state(c,l),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (here,later) = ok
      (first,second) = here
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_bits(l,D.turned(True{},bits,x))
      +u : D.Life = D.listed(l,x,True{})
      +new = state(c,D.written(c,l,x,True{}))
      %sides_on(state(c,l),S.word(x),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : {new == _ : S.Value}
      after_edit(L.set86_src,L.held_up_src,D.record(c,t),D.record(c,u),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)),new,
        L.edit(S.Exact{},S.BitOr{64n},state(c,l),85n,S.word(P.group(x)),S.word(V.mask(x))),
        L.edit(S.Exact{},S.BitOr{64n},state(c,t),86n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),
        A.edit_bits(c,l,True{},P.group(x),V.mask(x),first),
        set86_is(state(c,t),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),
        A.edit_words(c,t,True{},P.group(P.group(x)),V.mask(P.group(x)),second),
        (%held_up_is(state(c,u),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : {new == _ : S.Value}
        when(c,D.holder(c,x),held_then(c,u,x,True{}),u,S.chain(L.edit(S.Exact{},S.BitOr{64n},state(c,u),88n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.set89_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),
          e => holder_up(c,u,x,later,listed_grows(c,l,x,more)))))

def sides_down(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Listed(l,x)) ->
  {state(c,D.written(c,l,x,False{})) == L.sides_src(S.Exact{},state(c,l),S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (here,later) = ok
      (first,second) = here
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +zs = D.turned(False{},bits,x)
      +t : D.Life = D.with_bits(l,zs)
      +u : D.Life = D.listed(l,x,False{})
      +new = state(c,D.written(c,l,x,False{}))
      %A.edit_bits(c,l,False{},P.group(x),V.mask(x),first) : {new == S.chain(_,+v => L.clear86_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
      %emptied_bits(c,t,x,(%Equal.sym(Nat,S.rows(zs),S.rows(bits),rows_of(False{},bits,x)) : {Nat.is_lt(P.group(x),_) == True{} : Bool} first,second)) :
        {new == S.bind(_,+v => L.held_down_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
      when(c,D.holder(c,x),held_then(c,u,x,False{}),u,S.chain(L.edit(S.Exact{},S.AndNot64{},state(c,u),88n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.clear89_src(S.Exact{},v,S.word(x),S.bit(False{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),
        e => holder_down(c,u,x,later))

def sides(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Listed(l,x), +more: Growing(c,l,x)) ->
  {state(c,D.written(c,l,x,on)) == L.sides_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match on:
    case True{}: sides_up(c,l,x,ok,more)
    case False{}: sides_down(c,l,x,ok)

# The test for a holder. Its word can lie past the end of the table.
def Held(+c: D.Fixed, +x: Nat) -> Data:
  {Bool.or(Bool.not(Cmp.is_lt(D.signed(P.group(x),S.rows(D.holders(c))))),Nat.is_lt(P.group(x),S.rows(D.holders(c)))) == True{} : Bool}

def holder_when(+c: D.Fixed, +l: D.Life, +x: Nat, +a: Bool, +ok: On(Bool.or(Bool.not(a),Nat.is_lt(P.group(x),S.rows(D.holders(c)))))) ->
  {S.bit(Bool.and(a,Bool.not(Nat.is_eq(B.masked(64n,D.at(D.holders(c),P.group(x),0n),V.mask(x)),0n)))) ==
   S.binary(S.And{},S.Exact{},S.bit(a),S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},L.read(state(c,l),87n,S.word(P.group(x)),0n),S.word(V.mask(x))),S.word(0n))) : S.Value}:
  match a:
    case True{}:
      +test = S.bit(Bool.not(Nat.is_eq(B.masked(64n,D.at(D.holders(c),P.group(x),0n),V.mask(x)),0n)))
      %A.read_holders(c,l,P.group(x),0n,ok) : {test == S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},_,S.word(V.mask(x))),S.word(0n)) : S.Value}
      {==}
    case False{}: {==}

def holder_asked(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: Held(c,x)) -> {S.bit(D.holder(c,x)) == L.holder(S.Exact{},state(c,l),S.word(P.group(x)),S.word(V.mask(x))) : S.Value}:
  %A.get_holders(c,l) : {S.bit(D.holder(c,x)) == S.binary(S.And{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},S.word(P.group(x)),S.length(_)),
    S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},L.read(state(c,l),87n,S.word(P.group(x)),0n),S.word(V.mask(x))),S.word(0n))) : S.Value}
  holder_when(c,l,x,Cmp.is_lt(D.signed(P.group(x),S.rows(D.holders(c)))),ok)

def fitted(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Listed(l,x), +more: Growing(c,l,x), +has: Held(c,x)) ->
  {state(c,D.written(c,l,x,on)) == L.fit_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.blank(),S.blank(),S.blank()) : S.Value}:
  +new = state(c,D.written(c,l,x,on))
  %A.one_bit(x) : {new == S.bind(_,+b => S.bind(L.bit_of(S.Exact{},S.word(1n),S.word(P.group(x))),+q => S.bind(L.holder(S.Exact{},state(c,l),S.word(P.group(x)),b),+h => L.sides_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),b,q,h)))) : S.Value}
  %A.one_bit(P.group(x)) : {new == S.bind(_,+q => S.bind(L.holder(S.Exact{},state(c,l),S.word(P.group(x)),S.word(V.mask(x))),+h => L.sides_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),q,h))) : S.Value}
  %holder_asked(c,l,x,has) : {new == S.bind(_,+h => L.sides_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),h)) : S.Value}
  sides(c,l,x,on,ok,more)

# The tables of words are long enough, so neither loop runs.
def Long(+l: D.Life, +x: Nat) -> Data:
  {S.binary(S.SignedLe{},S.Exact{},S.length(S.table(D.bits(l))),S.word(P.group(x))) == S.bit(False{}) : S.Value}
def Wide(+u: Nat, +l: D.Life) -> Data:
  {S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.table(D.words(l)))),S.length(S.table(D.bits(l)))) == S.bit(False{}) : S.Value}

def root_set(+l: D.Life, +x: Nat, +v: Nat, +ok: Root(l,x)) -> Root(D.with_cells(l,S.replaced(D.cells(l),x,13n,v)),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      %Equal.sym(Nat,D.at(S.replaced(cells,x,13n,v),x,2n),D.at(cells,x,2n),N.field(cells,x,x,2n,13n,v,Unit{})) :
        {Bool.and(Nat.is_lt(D.wide(_),S.rows(roots)),small(D.wide(_))) == True{} : Bool}
      ok

def flag_grows(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Growing(c,l,x)) -> Growing(c,D.with_cells(l,S.replaced(D.cells(l),x,13n,V.byte(on))),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = ok
      (fit,rest) = rest
      (rooted,rest) = rest
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      ((%Equal.sym(Nat,S.rows(S.replaced(cells,x,13n,V.byte(on))),S.rows(cells),M.length(cells,x,13n,V.byte(on))) : {Nat.is_lt(x,_) == True{} : Bool} inside),
       (fit,(root_set(l,x,V.byte(on),rooted),rest)))

def byte_of(+on: Bool) -> {S.word(V.byte(on)) == S.choose(S.bit(on),S.word(1n),S.word(0n)) : S.Value}:
  match on:
    case True{}: {==}
    case False{}: {==}

def flag_set(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: In(x,D.cells(l))) ->
  {state(c,D.with_cells(l,S.replaced(D.cells(l),x,13n,V.byte(on)))) ==
   S.update(L.put(S.member(state(c,l),7n),S.word(x),13n,S.choose(S.bit(on),S.word(1n),S.word(0n))),state(c,l),7n) : S.Value}:
  +new = state(c,D.with_cells(l,S.replaced(D.cells(l),x,13n,V.byte(on))))
  %byte_of(on) : {new == S.update(L.put(S.member(state(c,l),7n),S.word(x),13n,_),state(c,l),7n) : S.Value}
  %A.get_cells(c,l) : {new == S.update(L.put(_,S.word(x),13n,S.word(V.byte(on))),state(c,l),7n) : S.Value}
  %A.put_in(D.cells(l),x,13n,V.byte(on),inside) : {new == S.update(_,state(c,l),7n) : S.Value}
  A.set_cells(c,l,S.replaced(D.cells(l),x,13n,V.byte(on)))

def idle(t: S.Value, +v: S.Value, no: {t == S.bit(False{}) : S.Value}) -> {v == S.choose(t,S.Fault{},v) : S.Value}:
  %Equal.sym(S.Value,t,S.bit(False{}),no) : {v == S.choose(_,S.Fault{},v) : S.Value}
  {==}

def longer(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Long(l,x)) -> {state(c,l) == S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(state(c,l),85n)),S.word(P.group(x))),S.Fault{},state(c,l)) : S.Value}:
  %A.get_bits(c,l) : {state(c,l) == S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(_),S.word(P.group(x))),S.Fault{},state(c,l)) : S.Value}
  idle(S.binary(S.SignedLe{},S.Exact{},S.length(S.table(D.bits(l))),S.word(P.group(x))),state(c,l),ok)

def wider(+c: D.Fixed, +l: D.Life, +u: Nat, +ok: Wide(u,l)) ->
  {state(c,l) == S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(state(c,l),86n))),S.length(S.member(state(c,l),85n))),S.Fault{},state(c,l)) : S.Value}:
  %A.get_bits(c,l) : {state(c,l) == S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(state(c,l),86n))),S.length(_)),S.Fault{},state(c,l)) : S.Value}
  %A.get_words(c,l) : {state(c,l) == S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(_)),S.length(S.table(D.bits(l)))),S.Fault{},state(c,l)) : S.Value}
  idle(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.table(D.words(l)))),S.length(S.table(D.bits(l)))),state(c,l),ok)

# One bound value and what is done with it, for any function of it.
def then_by(k: @+v:S.Value -> S.Value, +t: S.Value, +a: S.Atom, +end: S.Value, +first: S.Value, +is_t: {S.Good{a} == t : S.Value},
            +one: {t == first : S.Value}, +rest: {end == k(t) : S.Value}) ->
  {end == S.bind(first,k) : S.Value}:
  %one : {end == S.bind(_,k) : S.Value}
  %is_t : {end == S.bind(_,k) : S.Value}
  %Equal.sym(S.Value,S.Good{a},t,is_t) : {end == k(_) : S.Value}
  rest

def assign_with(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +u: Nat, +a: S.Atom, +x: S.Atom, +w: S.Atom, +y: S.Value, +r: S.Value, +v: S.Value, +end: S.Value,
                +one: {S.Good{a} == S.update(L.put(S.member(v,7n),S.Good{x},13n,S.choose(y,S.word(1n),S.word(0n))),v,7n) : S.Value},
                +high: {S.Good{w} == L.high(S.Good{x}) : S.Value},
                +long: {S.Good{a} == S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(S.Good{a},85n)),S.Good{w}),S.Fault{},S.Good{a}) : S.Value},
                +wide: {S.Good{a} == S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(S.Good{a},86n))),S.length(S.member(S.Good{a},85n))),S.Fault{},S.Good{a}) : S.Value},
                +rest: {end == k(S.Exact{},S.Good{a},S.Good{x},y,r,S.Good{w},S.blank(),S.blank(),S.blank()) : S.Value}) ->
  {end == L.assign_by(k,u,S.Exact{},v,S.Good{x},y,r,S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  %one : {end == S.chain(_,+v => S.bind(L.high(S.Good{x}),+w => S.bind(S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(v,85n)),w),S.Fault{},v),+v => S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(v,86n))),S.length(S.member(v,85n))),S.Fault{},v),+v => k(S.Exact{},v,S.Good{x},y,r,w,S.blank(),S.blank(),S.blank()))))) : S.Value}
  %high : {end == S.bind(_,+w => S.bind(S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(S.Good{a},85n)),w),S.Fault{},S.Good{a}),+v => S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(v,86n))),S.length(S.member(v,85n))),S.Fault{},v),+v => k(S.Exact{},v,S.Good{x},y,r,w,S.blank(),S.blank(),S.blank())))) : S.Value}
  %long : {end == S.bind(_,+v => S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(v,86n))),S.length(S.member(v,85n))),S.Fault{},v),+v => k(S.Exact{},v,S.Good{x},y,r,S.Good{w},S.blank(),S.blank(),S.blank()))) : S.Value}
  %wide : {end == S.bind(_,+v => k(S.Exact{},v,S.Good{x},y,r,S.Good{w},S.blank(),S.blank(),S.blank())) : S.Value}
  rest

# The same with the values under any name, so that nothing is unfolded to see they agree.
def assign_on(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +u: Nat, +t: S.Value, +n: S.Value, +g: S.Value, +y: S.Value, +r: S.Value, +v: S.Value, +end: S.Value,
              +a: S.Atom, +x: S.Atom, +w: S.Atom, +is_t: {S.Good{a} == t : S.Value}, +is_n: {S.Good{x} == n : S.Value}, +is_g: {S.Good{w} == g : S.Value}) ->
  @+one: {t == S.update(L.put(S.member(v,7n),n,13n,S.choose(y,S.word(1n),S.word(0n))),v,7n) : S.Value} ->
  @+high: {g == L.high(n) : S.Value} ->
  @+long: {t == S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(t,85n)),g),S.Fault{},t) : S.Value} ->
  @+wide: {t == S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(t,86n))),S.length(S.member(t,85n))),S.Fault{},t) : S.Value} ->
  @+rest: {end == k(S.Exact{},t,n,y,r,g,S.blank(),S.blank(),S.blank()) : S.Value} ->
  {end == L.assign_by(k,u,S.Exact{},v,n,y,r,S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  %is_t : @+one: {_ == S.update(L.put(S.member(v,7n),n,13n,S.choose(y,S.word(1n),S.word(0n))),v,7n) : S.Value} -> @+high: {g == L.high(n) : S.Value} -> @+long: {_ == S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(_,85n)),g),S.Fault{},_) : S.Value} -> @+wide: {_ == S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(_,86n))),S.length(S.member(_,85n))),S.Fault{},_) : S.Value} -> @+rest: {end == k(S.Exact{},_,n,y,r,g,S.blank(),S.blank(),S.blank()) : S.Value} -> {end == L.assign_by(k,u,S.Exact{},v,n,y,r,S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}
  %is_n : @+one: {S.Good{a} == S.update(L.put(S.member(v,7n),_,13n,S.choose(y,S.word(1n),S.word(0n))),v,7n) : S.Value} -> @+high: {g == L.high(_) : S.Value} -> @+long: {S.Good{a} == S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(S.Good{a},85n)),g),S.Fault{},S.Good{a}) : S.Value} -> @+wide: {S.Good{a} == S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(S.Good{a},86n))),S.length(S.member(S.Good{a},85n))),S.Fault{},S.Good{a}) : S.Value} -> @+rest: {end == k(S.Exact{},S.Good{a},_,y,r,g,S.blank(),S.blank(),S.blank()) : S.Value} -> {end == L.assign_by(k,u,S.Exact{},v,_,y,r,S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}
  %is_g : @+one: {S.Good{a} == S.update(L.put(S.member(v,7n),S.Good{x},13n,S.choose(y,S.word(1n),S.word(0n))),v,7n) : S.Value} -> @+high: {_ == L.high(S.Good{x}) : S.Value} -> @+long: {S.Good{a} == S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(S.Good{a},85n)),_),S.Fault{},S.Good{a}) : S.Value} -> @+wide: {S.Good{a} == S.choose(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.member(S.Good{a},86n))),S.length(S.member(S.Good{a},85n))),S.Fault{},S.Good{a}) : S.Value} -> @+rest: {end == k(S.Exact{},S.Good{a},S.Good{x},y,r,_,S.blank(),S.blank(),S.blank()) : S.Value} -> {end == L.assign_by(k,u,S.Exact{},v,S.Good{x},y,r,S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}
  +one => +high => +long => +wide => +rest => assign_with(k,u,a,x,w,y,r,v,end,one,high,long,wide,rest)

def assigned(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Listed(l,x), +more: Growing(c,l,x), +has: Held(c,x), +long: Long(l,x), +wide: Wide(u,l)) ->
  {state(c,D.written(c,D.with_cells(l,S.replaced(D.cells(l),x,13n,V.byte(on))),x,on)) == L.assign_by(L.fit_src,u,S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = more
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_cells(l,S.replaced(D.cells(l),x,13n,V.byte(on)))
      +new = state(c,D.written(c,t,x,on))
      assign_on(L.fit_src,u,state(c,t),S.word(x),S.word(P.group(x)),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},state(c,l),new,
        D.record(c,t),S.Word{x},S.Word{P.group(x)},{==},{==},{==})(
        flag_set(c,l,x,on,inside),{==},longer(c,t,x,on,long),wider(c,t,u,wide),
        fitted(c,t,x,on,ok,flag_grows(c,l,x,on,more),has))
