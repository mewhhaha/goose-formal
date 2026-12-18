import Base
import ./BINDINGS.bend as N
import ./MemoRows.bend as M
import ./SizePlan.bend as P
import ./SizeRoot.bend as R
import ./SizeMemo.bend as H
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z

def read(+ys: List<&2,List<&2,Nat>>, +i: Nat, +inside: Bool, tag: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(M.tag(ys,i))),tag),S.word(0n),
    S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,S.within(inside,S.word(M.bits(ys,i))),S.word(0n)),S.word(3n)))

def equal(a: S.Value,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},a,S.word(k))

def unequal(a: S.Value,k: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},a,S.word(k))

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def positive(a: S.Value) -> S.Value:
  S.binary(S.SignedGe{},S.Exact{},a,S.word(0n))

def array(+kind: S.Value,count: S.Value) -> S.Value:
  S.choose(either(equal(kind,0n),R.test(equal(kind,2n),positive(count))),S.word(0n),
    S.choose(either(equal(kind,1n),equal(kind,2n)),S.word(1n),S.word(2n)))

def cursor(xs: List<&2,List<&2,Nat>>, +kind: S.Value, +decl: S.Value) -> S.Value:
  yes = R.test(either(equal(kind,8n),equal(kind,9n)),positive(decl))
  first = S.widen32(S.apply(~S.column,S.table(xs),S.apply(~S.pair,decl,S.word(4n))))
  S.choose(yes,first,S.boundary(True{},0n))

def env(j: S.Value,a: S.Value,e: G.Env) -> G.Env:
  G.Bind{N.size_cursor(),j,G.Bind{N.size_class(),a,G.Bind{N.size_cursor(),S.boundary(True{},0n),e}}}

def walk(helper: G.Expr,fields: G.Expr,+p: S.Policy,+i: Nat,e: G.Env,seed: S.Value,start: S.Value) -> S.Value:
  S.bind(seed,+a => S.bind(start,+j => R.promote(helper,p,i,G.execute(fields,env(j,a,e),p))))

def select(+r: S.Value,+kind: S.Value,storage: S.Value,length: S.Value,
           mode: S.Value,count: S.Value,flags: S.Value,rest: S.Value) -> S.Value:
  S.choose(equal(kind,3n),
    S.apply(~S.pair,S.choose(unequal(storage,0n),S.word(1n),S.word(0n)),r),
  S.choose(equal(kind,7n),
    S.apply(~S.pair,S.choose(equal(length,0n),S.word(1n),S.word(0n)),r),
  S.choose(equal(kind,5n),S.apply(~S.pair,array(mode,count),r),
  S.choose(R.test(equal(kind,9n),equal(S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(31n)),0n)),
    S.apply(~S.pair,S.word(0n),r),rest))))

def field(ys: List<&2,List<&2,Nat>>,at: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.table(ys),S.apply(~S.pair,at,S.word(k)))

def compute(helper: G.Expr,fields: G.Expr,p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,i: Nat,
            e: G.Env,+at: S.Value) -> S.Value:
  +kind = field(ys,at,0n)
  start = cursor(xs,kind,field(ys,at,3n))
  seed = S.choose(equal(kind,9n),S.word(1n),S.word(0n))
  select(P.input(xs,ys),kind,field(ys,at,10n),field(ys,at,11n),field(ys,at,9n),field(ys,at,2n),
    field(ys,at,5n),walk(helper,fields,p,i,e,seed,start))

def fetch(ys: List<&2,List<&2,Nat>>,+i: Nat,ok: Bool) -> S.Value:
  S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{S.row_at(ys,i)}}),S.word(i)))

def hit(r: S.Value,tag: S.Value) -> S.Value:
  S.apply(~S.pair,S.widen_unsigned(S.binary(S.WrapSub{32n},S.Exact{},tag,S.word(1n))),r)

def base(env: G.Env,tag: S.Value,at: S.Value) -> G.Env:
  G.Bind{N.size_class(),S.word(0n),G.Bind{N.size_at(),at,G.Bind{N.size_hit(),tag,env}}}

def begin(fields: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,
          e: G.Env,neg: Bool,ok: Bool,lookup: S.Value) -> S.Value:
  +r = P.input(xs,ys)
  S.choose(S.bit(neg),S.apply(~S.pair,S.word(0n),r),
    S.bind(lookup,+v => S.choose(unequal(v,0n),hit(r,v),
      S.bind(fetch(ys,i,ok),+at => H.save(p,i,compute(N.root(),fields,p,xs,ys,i,base(e,v,at),at))))))

def split(+fields: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,+e: G.Env) ->
  {G.execute(G.Block{N.region(fields)},P.environment(xs,ys,i,e),p) ==
   begin(fields,p,xs,ys,i,P.environment(xs,ys,i,e),Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),
    read(ys,i,Nat.is_lt(i,S.rows(ys)),S.cast32(p,S.word(i)))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}
