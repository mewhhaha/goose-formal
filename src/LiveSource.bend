import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./RowPush.bend as R
import ./Semantics.bend as S

def put(+t: S.Value, +x: S.Value, +c: Nat, +e: S.Value) -> S.Value:
  S.apply(~S.revise,t,S.apply(~S.pair,x,S.apply(~S.pair,S.word(c),e)))

def mask_of(+x: Nat) -> Nat:
  B.low(64n,B.shift(B.low(6n,B.masked(64n,x,63n)),1n))

# The statements of the source, in order.
def read(v: S.Value, k: Nat, x: S.Value, col: Nat) -> S.Value:
  S.apply(~S.column,S.member(v,k),S.apply(~S.pair,x,S.word(col)))

def more(p: S.Policy, +v: S.Value, +k: Nat) -> S.Value:
  S.update(S.calculate(S.Plus{},False{},p,S.member(v,k),S.word(1n)),v,k)

def edit(p: S.Policy, e: S.Op, +v: S.Value, +k: Nat, +x: S.Value, y: S.Value) -> S.Value:
  S.update(put(S.member(v,k),x,0n,S.binary(e,p,read(v,k,x,0n),y)),v,k)

def high(x: S.Value) -> S.Value:
  S.apply(~S.shr_signed,x,S.word(6n))

def bit_of(+p: S.Policy, one: S.Value, x: S.Value) -> S.Value:
  S.binary(S.ShiftLeft{64n},p,one,S.apply(~S.narrow,S.word(6n),S.checked_signed(p,6n,S.binary(S.BitAnd{64n},p,x,S.word(63n)))))

def at_root(p: S.Policy, v: S.Value, x: S.Value) -> S.Value:
  S.binary(S.Eq{},p,read(v,7n,x,1n),S.word(0n))

def global(p: S.Policy, k: S.Value) -> S.Value:
  S.binary(S.Ne{},p,S.member(k,5n),S.word(0n))

def empty(p: S.Policy, v: S.Value, k: Nat, x: S.Value) -> S.Value:
  S.binary(S.Eq{},p,read(v,k,x,0n),S.word(0n))

def cell_flags() -> Nat: 0n

def holder(+p: S.Policy, +v: S.Value, +w: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},p,S.binary(S.SignedLt{},p,w,S.length(S.member(v,87n))),S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,read(v,87n,w,0n),b),S.word(0n)))

def mark_root(+p: S.Policy, +v: S.Value, +x: S.Value) -> S.Value:
  S.seq(v,S.seq(x,S.choose(S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.And{},p,S.invert(S.member(v,143n)),
      S.binary(S.Eq{},p,read(v,1n,x,1n),S.word(0n))),S.binary(S.SignedLt32{},p,read(v,1n,x,13n),S.word(0n))),
      S.binary(S.Eq{},p,S.binary(S.BitAnd{8n},p,read(v,1n,x,16n),S.word(2n)),S.word(0n))),S.binary(S.Ne{},p,read(v,1n,x,5n),read(v,1n,x,4n))),
    S.chain(S.update(put(S.member(v,1n),x,16n,S.binary(S.BitOr{8n},p,read(v,1n,x,16n),S.word(2n))),v,1n),
      +v => S.update(S.apply(~S.push_row,S.member(v,249n),R.cons(S.cast32(p,x),R.empty())),v,249n)),v)))

def guard_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.seq(v,S.seq(x,S.seq(y,S.choose(S.binary(S.Eq{},p,S.binary(S.Ne{},p,read(v,7n,x,13n),S.word(0n)),y),v,k(p,v,x,y,r,w,b,q,h)))))

def worked_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.And{},p,S.member(v,287n),at_root(p,v,x)),more(p,v,290n),v),+v => k(p,v,x,y,r,w,b,q,h))

def keyed_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.apply(~S.index,S.member(v,60n),x),+r => k(p,v,x,y,r,w,b,q,h))

def shared_step(j: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(global(p,r),j(p,v,x,y,r,w,b,q,h),v),+v => k(p,v,x,y,r,w,b,q,h))

def globals_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(more(p,v,81n),+v => k(p,v,x,y,r,w,b,q,h))

def counted_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, j: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(y,S.bind(more(p,v,121n),+v => k(p,v,x,y,r,w,b,q,h)),j(p,v,x,y,r,w,b,q,h))

def less_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.update(S.binary(S.SignedSub{},p,S.member(v,121n),S.word(1n)),v,121n),+v => k(p,v,x,y,r,w,b,q,h))

def symbol_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.widen32(read(v,7n,x,0n)),+w => k(p,v,x,y,r,w,b,q,h))

def placed_step(j: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(S.binary(S.And{},p,S.binary(S.SignedGe{},p,w,S.word(0n)),S.binary(S.SignedLt{},p,w,S.length(S.member(v,315n)))),j(p,v,x,y,r,w,b,q,h),v)

def hidden_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.widen32(read(v,315n,w,0n)),+w => k(p,v,x,y,r,w,b,q,h))

def slot_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},p,w,S.word(0n)),S.bind(bit_of(p,S.word(1n),w),+b => k(p,v,x,y,r,w,b,q,h)),v)

def slot_bit_step(j: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(y,edit(p,S.BitOr{64n},v,265n,high(w),b),j(p,v,x,y,r,w,b,q,h))

def slot_off_step(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  edit(p,S.AndNot64{},v,265n,high(w),b)

def visible_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.And{},p,S.invert(S.member(v,143n)),at_root(p,v,x)),more(p,v,130n),v),+v => k(p,v,x,y,r,w,b,q,h))

def tick_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(more(p,v,72n),+v => k(p,v,x,y,r,w,b,q,h))

def groups_by(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.SignedLt{},p,S.binary(S.SignedMul{False{}},p,S.word(u),S.length(S.member(v,86n))),S.length(S.member(v,85n))),S.Fault{},v),+v => k(p,v,x,y,r,w,b,q,h))

def assign_by(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.chain(S.update(put(S.member(v,7n),x,13n,S.choose(y,S.word(1n),S.word(0n))),v,7n),+v => S.bind(high(x),+w => S.bind(S.choose(S.binary(S.SignedLe{},p,S.length(S.member(v,85n)),w),S.Fault{},v),+v => S.bind(S.choose(S.binary(S.SignedLt{},p,S.binary(S.SignedMul{False{}},p,S.word(u),S.length(S.member(v,86n))),S.length(S.member(v,85n))),S.Fault{},v),+v => k(p,v,x,y,r,w,b,q,h)))))

def assign_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  assign_by(k,64n,p,v,x,y,r,w,b,q,h)

def fit_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.word(1n),+o => S.bind(bit_of(p,o,x),+b => S.bind(bit_of(p,o,w),+q => S.bind(holder(p,v,w,b),+h => k(p,v,x,y,r,w,b,q,h)))))

def sides_step(j: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(y,S.chain(edit(p,S.BitOr{64n},v,85n,w,b),+v => k(p,v,x,y,r,w,b,q,h)),j(p,v,x,y,r,w,b,q,h))

def set86_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.chain(edit(p,S.BitOr{64n},v,86n,high(w),q),+v => k(p,v,x,y,r,w,b,q,h))

def held_up_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(h,S.chain(edit(p,S.BitOr{64n},v,88n,w,b),+v => k(p,v,x,y,r,w,b,q,h)),v)

def set89_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.chain(edit(p,S.BitOr{64n},v,89n,high(w),q),+v => k(p,v,x,y,r,w,b,q,h))

def nearby_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, k0: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.invert(global(p,r)),S.chain(edit(p,S.BitOr{64n},v,214n,w,b),+v => k0(p,v,x,y,r,w,b,q,h)),v),+v => k(p,v,x,y,r,w,b,q,h))

def set215_step(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  edit(p,S.BitOr{64n},v,215n,high(w),q)

def grow_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(S.invert(S.member(v,143n)),S.bind(more(p,v,129n),+v => k(p,v,x,y,r,w,b,q,h)),v)

def island_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.SignedGt{},p,S.member(v,155n),S.word(0n)),
    S.update(put(S.member(v,9n),S.member(v,155n),95n,S.calculate(S.Plus{},False{},p,S.apply(~S.column,S.member(v,9n),S.apply(~S.pair,S.member(v,155n),S.word(95n))),S.word(1n))),v,9n),v),+v => k(p,v,x,y,r,w,b,q,h))

def publish_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(at_root(p,v,x),S.bind(more(p,v,130n),+v => k(p,v,x,y,r,w,b,q,h)),v)

def cell_step(j: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.chain(S.seq(v,S.seq(x,S.choose(S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.And{},p,S.invert(S.member(v,143n)),at_root(p,v,x)), S.invert(S.binary(S.Ne{},p,read(v,7n,x,14n),S.word(0n)))),S.binary(S.Ne{},p,read(v,7n,x,5n),read(v,7n,x,4n))),j(p,v,x,y,r,w,b,q,h),v))),+v => k(p,v,x,y,r,w,b,q,h))

def leave_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  k(p,v,x,y,r,w,b,q,h)

def flagged_step(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.chain(S.update(put(S.member(v,7n),x,14n,S.choose(S.bit(True{}),S.word(1n),S.word(0n))),v,7n), +v => S.update(S.apply(~S.push_row,S.member(v,248n),R.cons(S.cast32(p,x),R.empty())),v,248n))

def parent_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.seq(v,S.seq(S.widen32(read(v,7n,x,2n)),k(p,v,x,y,r,S.widen32(read(v,7n,x,2n)),b,q,h)))

def root_step(j: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.And{},p,S.invert(S.member(v,143n)), S.binary(S.Eq{},p,read(v,1n,w,1n),S.word(0n))),S.binary(S.SignedLt32{},p,read(v,1n,w,13n),S.word(0n))), S.binary(S.Eq{},p,S.binary(S.BitAnd{8n},p,read(v,1n,w,16n),S.word(2n)),S.word(0n))),S.binary(S.Ne{},p,read(v,1n,w,5n),read(v,1n,w,4n))),j(p,v,x,y,r,w,b,q,h),v)

def rooted_step(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.chain(S.update(put(S.member(v,1n),w,16n,S.binary(S.BitOr{8n},p,read(v,1n,w,16n),S.word(2n))),v,1n), +v => S.update(S.apply(~S.push_row,S.member(v,249n),R.cons(S.cast32(p,w),R.empty())),v,249n))

def clear85_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.chain(edit(p,S.AndNot64{},v,85n,w,b),+v => k(p,v,x,y,r,w,b,q,h))

def clear86_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(empty(p,v,85n,w),edit(p,S.AndNot64{},v,86n,high(w),q),v),+v => k(p,v,x,y,r,w,b,q,h))

def held_down_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(h,S.chain(edit(p,S.AndNot64{},v,88n,w,b),+v => k(p,v,x,y,r,w,b,q,h)),v)

def clear89_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(empty(p,v,88n,w),edit(p,S.AndNot64{},v,89n,high(w),q),v),+v => k(p,v,x,y,r,w,b,q,h))

def unlocal_step(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(S.invert(global(p,r)),S.chain(edit(p,S.AndNot64{},v,214n,w,b),+v => k(p,v,x,y,r,w,b,q,h)),v)

def clear215_step(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.choose(empty(p,v,214n,w),edit(p,S.AndNot64{},v,215n,high(w),q),v)

def slot_off_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  slot_off_step(p,v,x,y,r,w,b,q,h)

def slot_bit_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  slot_bit_step(slot_off_src,p,v,x,y,r,w,b,q,h)

def slot_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  slot_step(slot_bit_src,p,v,x,y,r,w,b,q,h)

def hidden_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  hidden_step(slot_src,p,v,x,y,r,w,b,q,h)

def placed_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  placed_step(hidden_src,p,v,x,y,r,w,b,q,h)

def symbol_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  symbol_step(placed_src,p,v,x,y,r,w,b,q,h)

def less_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  less_step(symbol_src,p,v,x,y,r,w,b,q,h)

def counted_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  counted_step(symbol_src,less_src,p,v,x,y,r,w,b,q,h)

def globals_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  globals_step(counted_src,p,v,x,y,r,w,b,q,h)

def clear215_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  clear215_step(p,v,x,y,r,w,b,q,h)

def unlocal_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  unlocal_step(clear215_src,p,v,x,y,r,w,b,q,h)

def clear89_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  clear89_step(unlocal_src,p,v,x,y,r,w,b,q,h)

def held_down_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  held_down_step(clear89_src,p,v,x,y,r,w,b,q,h)

def clear86_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  clear86_step(held_down_src,p,v,x,y,r,w,b,q,h)

def clear85_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  clear85_step(clear86_src,p,v,x,y,r,w,b,q,h)

def flagged_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  flagged_step(p,v,x,y,r,w,b,q,h)

def rooted_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  rooted_step(p,v,x,y,r,w,b,q,h)

def root_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  root_step(rooted_src,p,v,x,y,r,w,b,q,h)

def parent_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  parent_step(root_src,p,v,x,y,r,w,b,q,h)

def leave_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  leave_step(parent_src,p,v,x,y,r,w,b,q,h)

def cell_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  cell_step(flagged_src,leave_src,p,v,x,y,r,w,b,q,h)

def publish_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  publish_step(cell_src,p,v,x,y,r,w,b,q,h)

def island_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  island_step(publish_src,p,v,x,y,r,w,b,q,h)

def grow_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  grow_step(island_src,p,v,x,y,r,w,b,q,h)

def set215_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  set215_step(p,v,x,y,r,w,b,q,h)

def nearby_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  nearby_step(grow_src,set215_src,p,v,x,y,r,w,b,q,h)

def set89_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  set89_step(nearby_src,p,v,x,y,r,w,b,q,h)

def held_up_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  held_up_step(set89_src,p,v,x,y,r,w,b,q,h)

def set86_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  set86_step(held_up_src,p,v,x,y,r,w,b,q,h)

def sides_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  sides_step(clear85_src,set86_src,p,v,x,y,r,w,b,q,h)

def fit_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  fit_step(sides_src,p,v,x,y,r,w,b,q,h)

def assign_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  assign_step(fit_src,p,v,x,y,r,w,b,q,h)

def tick_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  tick_step(assign_src,p,v,x,y,r,w,b,q,h)

def visible_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  visible_step(tick_src,p,v,x,y,r,w,b,q,h)

def shared_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  shared_step(globals_src,visible_src,p,v,x,y,r,w,b,q,h)

def keyed_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  keyed_step(shared_src,p,v,x,y,r,w,b,q,h)

def worked_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  worked_step(keyed_src,p,v,x,y,r,w,b,q,h)

def guard_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  guard_step(worked_src,p,v,x,y,r,w,b,q,h)

# The tied statements are the model of the whole function.
def linked_source(+p0: List<&2,List<&2,Nat>>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>,+p3: List<&2,List<&2,Nat>>,+p4:Nat,+p5:Nat,+p6: List<&2,List<&2,Nat>>,+p7: List<&2,List<&2,Nat>>,+p8: List<&2,List<&2,Nat>>,+p9: List<&2,List<&2,Nat>>,+p10: List<&2,List<&2,Nat>>,+p11:Nat,+p12:Nat,+p13:Nat,+p14:Bool,+p15:Nat,+p16: List<&2,List<&2,Nat>>,+p17: List<&2,List<&2,Nat>>,+p18: List<&2,List<&2,Nat>>,+p19: List<&2,List<&2,Nat>>,+p20: List<&2,List<&2,Nat>>,+p21:Bool,+p22:Nat,+p23: List<&2,List<&2,Nat>>,+p24:Nat,+p25:Bool) ->
  {Model.run(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25) ==
   guard_src(S.Exact{},S.put(1n, S.table(p0), S.put(7n, S.table(p1), S.put(9n, S.table(p2), S.put(60n, S.table(p3), S.put(72n, S.word(p4), S.put(81n, S.word(p5), S.put(85n, S.table(p6), S.put(86n, S.table(p7), S.put(87n, S.table(p8), S.put(88n, S.table(p9), S.put(89n, S.table(p10), S.put(121n, S.word(p11), S.put(129n, S.word(p12), S.put(130n, S.word(p13), S.put(143n, S.bit(p14), S.put(155n, S.word(p15), S.put(214n, S.table(p16), S.put(215n, S.table(p17), S.put(248n, S.table(p18), S.put(249n, S.table(p19), S.put(265n, S.table(p20), S.put(287n, S.bit(p21), S.put(290n, S.word(p22), S.put(315n, S.table(p23), S.blank())))))))))))))))))))))))),S.word64(p24),S.bit(p25),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match p25:
    case False{}: {==}
    case True{}: {==}
