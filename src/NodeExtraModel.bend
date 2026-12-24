import Base
import ./ProbeWalk.bend as W
import ./RowPush.bend as P
import ./Semantics.bend as S

# node_extra_index as a program over the values of its record. The checked
# form tests at every search that the hash table can be searched.
def hash(+key: S.Value, +m: S.Value) -> S.Value:
  +v : S.Value = S.binary(S.Multiply{64n},S.Exact{},key,S.magnitude([21n,120n,41n,122n,23n,55n,94n,27n,30n,1n]))
  S.seq(key,S.seq(m,S.seq(v,S.binary(S.BitAnd{64n},S.Exact{},S.binary(S.BitXor{64n},S.Exact{},v,S.apply(~S.shr,v,S.word(32n))),m))))

def mask(+r: S.Value) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},S.length(S.member(r,6n)),S.word(1n))

def search(+r: S.Value, +key: S.Value) -> S.Value:
  +m = mask(r)
  S.seq(m,S.bind(hash(key,m),+v => W.walk(S.visits(S.member(r,6n)),r,key,m,v,S.Exact{})))

def allowed(checked: Bool, +r: S.Value, +v: S.Value) -> S.Value:
  match checked:
    case False{}: v
    case True{}: S.choose(S.open_table(S.member(r,6n),S.member(r,8n)),v,S.Fault{})

def probe(+checked: Bool, +r: S.Value, +key: S.Value) -> S.Value:
  S.seq(r,S.seq(key,allowed(checked,r,search(r,key))))

# An entry is the number of a row plus one.
def number(+row: S.Value) -> S.Value:
  S.cast32(S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},row,S.word(1n)))

def store(+r: S.Value, +field: Nat, +at: S.Value, +row: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.member(r,field),S.apply(~S.pair,at,S.apply(~S.pair,S.word(0n),number(row)))),r,field)

def append(+r: S.Value, +id: S.Value) -> S.Value:
  S.update(S.apply(~S.push_row,S.member(r,8n),P.cons(S.cast32(S.Exact{},id),P.cons(P.minus_one32(),P.cons(P.minus_one32(),
    P.cons(P.minus_one32(),P.cons(P.minus_one32(),P.cons(P.minus_one32(),P.cons(S.boundary(False{},64n),P.empty())))))))),r,8n)

def zero() -> S.Value:
  S.apply(~S.row_cell,S.word(0n),S.Good{S.PendingRow{Nil{}}})

def larger(+r: S.Value, +field: Nat, +size: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},S.length(S.member(r,field)),size),
    S.update(S.apply(~S.resize,S.member(r,field),S.apply(~S.pair,size,zero())),r,field),r)

def cleared(+r: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(0n),S.length(S.member(r,6n))),
    S.update(S.apply(~S.resize,S.clear(S.member(r,6n)),S.apply(~S.pair,S.length(S.member(r,6n)),zero())),r,6n),r)

def negative(+row: S.Value) -> S.Value:
  S.binary(S.SignedLt32{},S.Exact{},S.member(row,0n),S.word(0n))

def entered(+checked: Bool, +r: S.Value, +row: S.Value, +at: S.Value) -> S.Value:
  S.chain(S.choose(negative(row),S.chain(store(r,6n,probe(checked,r,S.widen32(S.member(row,0n))),at),+r => r),r),+r => r)

def following(+i: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))

def remaining(+r: S.Value, +i: S.Value) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},i,S.length(S.member(r,8n)))

def rounds(n: Nat, +checked: Bool, +r: S.Value, +i: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      S.choose(remaining(r,i),S.chain(S.bind(S.apply(~S.index,S.member(r,8n),i),+row => entered(checked,r,row,i)),
        +r => S.bind(following(i),+i => rounds(k,checked,r,i))),r)

def double(+r: S.Value, +field: Nat) -> S.Value:
  S.binary(S.SignedMul{False{}},S.Exact{},S.length(S.member(r,field)),S.word(2n))

def sized(+length: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},length,S.word(0n)),S.word(32n),S.binary(S.SignedMul{False{}},S.Exact{},length,S.word(2n)))

def capacity(+r: S.Value) -> S.Value:
  sized(S.length(S.member(r,6n)))

def refilled(+checked: Bool, +r: S.Value) -> S.Value:
  S.chain(S.bind(S.word(0n),+i => rounds(S.visits(S.member(r,8n)),checked,r,i)),+r => r)

def rebuild(+checked: Bool, +r: S.Value, +size: S.Value) -> S.Value:
  S.bind(size,+size => S.chain(cleared(r),+r => S.chain(larger(r,6n,size),+r => refilled(checked,r))))

def rebuilt(+checked: Bool, +r: S.Value) -> S.Value:
  rebuild(checked,r,capacity(r))

def crowded(+r: S.Value) -> S.Value:
  S.binary(S.SignedGe{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.member(r,9n),S.word(2n)),S.length(S.member(r,6n)))

def counted(+r: S.Value) -> S.Value:
  S.update(following(S.member(r,9n)),r,9n)

def finished(+row: S.Value, +r: S.Value) -> S.Value:
  S.apply(~S.pair,row,r)

def recorded(+checked: Bool, +r: S.Value, +id: S.Value, +key: S.Value) -> S.Value:
  S.bind(S.length(S.member(r,8n)),+row => S.chain(store(r,6n,probe(checked,r,key),row),+r =>
    S.chain(append(r,id),+r => S.chain(counted(r),+r => finished(row,r)))))

def inserted(+checked: Bool, +r: S.Value, +id: S.Value, +key: S.Value) -> S.Value:
  S.chain(S.choose(crowded(r),rebuilt(checked,r),r),+r => recorded(checked,r,id,key))

def known(+entry: S.Value, +r: S.Value, new: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},entry,S.word(0n)),
    finished(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},entry,S.word(1n))),r),new)

def hashed(+checked: Bool, +r: S.Value, +id: S.Value, +key: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGt{},S.Exact{},S.length(S.member(r,6n)),S.word(0n)),
    S.bind(S.apply(~S.column,S.member(r,6n),S.apply(~S.pair,probe(checked,r,key),S.word(0n))),
      +entry => known(entry,r,inserted(checked,r,id,key))),
    inserted(checked,r,id,key))

def placed(+r: S.Value, +id: S.Value) -> S.Value:
  S.bind(S.length(S.member(r,8n)),+row => S.chain(store(r,7n,id,row),+r => S.chain(append(r,id),+r => finished(row,r))))

def reach(+r: S.Value, +id: S.Value, f: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(S.length(S.member(r,4n)),+a =>
    S.bind(S.choose(S.binary(S.SignedLe{},S.Exact{},a,id),following(id),a),+b =>
      S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},b,double(r,7n)),double(r,7n),b),+c =>
        S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},c,S.word(64n)),S.word(64n),c),f))))

def indexed(+r: S.Value, +id: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},id,S.length(S.member(r,7n))),
    S.bind(S.apply(~S.column,S.member(r,7n),S.apply(~S.pair,id,S.word(0n))),+entry => known(entry,r,placed(r,id))),
    reach(r,id,+size => S.chain(larger(r,7n,size),+r => placed(r,id))))

# The search takes the id through a conversion that keeps every word.
def whole(+checked: Bool, +r: S.Value, +id: S.Value, +key: S.Value) -> S.Value:
  S.seq(r,S.seq(id,S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),indexed(r,id),hashed(checked,r,id,key))))
