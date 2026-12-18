import Base
import ./Signed.bend as Z
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./MemoRows.bend as M
import ./SizePlan.bend as P
import ./ImageAgreement.bend as Y

def pair(a: S.Value,b: S.Value) -> S.Value:
  S.apply(~S.pair,a,b)

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def eq(a: S.Value,b: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},a,S.word(b))

def get(+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: Bool,tag: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(M.tag(ys,i))),tag),S.word(0n),
    S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,S.within(inside,S.word(M.bits(ys,i))),S.word(2n)),S.word(3n)))

def read(p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  get(ys,i,Nat.is_lt(i,S.rows(ys)),S.cast32(p,S.word(i)))

def put(p: S.Policy,+r: S.Value,i: Nat,v: Nat) -> S.Value:
  S.seq(r,G.execute(N.setter(),G.Bind{N.set_value(),S.word(v),G.Bind{N.set_shift(),S.word(2n),
    G.Bind{N.set_id(),S.word(i),G.Bind{N.set_owner(),r,G.EmptyEnv{}}}}},p))

def save(+p: S.Policy,+i: Nat,decision: S.Value) -> S.Value:
  S.chain(decision,+q => S.bind(S.second(q),+r => S.bind(S.first(q),+b =>
    S.chain(S.choose(b,put(p,r,i,2n),put(p,r,i,1n)),+out => pair(b,out)))))

def column(+ys: List<&2,List<&2,Nat>>,+i: Nat,k: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(ys)),S.word(S.cell(S.row_at(ys,i),k)))

def guard(+i: Nat,ys: List<&2,List<&2,Nat>>) -> S.Value:
  either(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(Cmp.is_ge(Z.compare(i,S.rows(ys)))))

def kind(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  S.choose(guard(i,ys),S.word(0n),column(ys,i,0n))

def array(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  +mode = column(ys,i,9n)
  either(eq(mode,1n),S.binary(S.And{},S.Exact{},eq(mode,2n),
    S.binary(S.SignedLt{},S.Exact{},column(ys,i,2n),S.word(0n))))

def gate(r: S.Value,+k: S.Value,child: S.Value) -> S.Value:
  S.choose(either(eq(k,8n),eq(k,9n)),
    S.chain(child,+v => S.bind(S.second(v),+next => pair(eq(S.first(v),1n),next))),
    pair(S.bit(False{}),r))

def Search() -> Type:
  @+pair: S.Value -> @+record: S.Value -> S.Value

def fields(k: S.Value,result: S.Value,search: Search()) -> S.Value:
  S.chain(result,+v => S.bind(S.second(v),+r =>
    S.choose(S.first(v),pair(either(eq(k,9n),search(v,r)),r),pair(S.bit(False{}),r))))

def branch(+r: S.Value,+k: S.Value,open: S.Value,size: S.Value,search: Search()) -> S.Value:
  S.choose(eq(k,5n),pair(open,r),fields(k,gate(r,k,size),search))

def select(+p: S.Policy,+i: Nat,+r: S.Value,+v: S.Value,+k: S.Value,open: S.Value,
           size: S.Value,search: Search()) -> S.Value:
  S.bind(v,+code => S.choose(S.binary(S.Ne{},S.Exact{},code,S.word(0n)),pair(eq(code,2n),r),
    S.bind(k,+tag => save(p,i,branch(r,tag,open,size,search)))))

def run(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
        size: S.Value,search: Search()) -> S.Value:
  +r = P.input(xs,ys)
  S.choose(guard(i,ys),pair(S.bit(False{}),r),
    select(p,i,r,read(p,ys,i),kind(ys,i),array(ys,i),size,search))

def lower(+i: Nat) -> Search():
  +v => +r => Y.lower(S.visits(S.member(r,5n)),S.visits(S.member(r,4n)),r,S.word(i),G.EmptyEnv{})

def child(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  N.query(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),P.input(xs,ys),S.word(i),S.Fault{})

def model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.model(xs,ys,i) == run(S.Exact{},xs,ys,S.bits64(i),child(xs,ys,S.bits64(i)),lower(S.bits64(i))) : S.Value}:
  {==}
