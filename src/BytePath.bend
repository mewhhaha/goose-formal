import Base
import ./Bits.bend as B
import ./ByteAgreement.bend as A
import ./ByteClass.bend as D
import ./Capture.bend as C
import ./Contracts.bend as K
import ./EncodedScalar.bend as E
import ./FieldMemo.bend as F
import ./Goose.bend as G
import ./Requires.bend as R
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Signed.bend as Z

def tree(test: Bool) -> G.Expr:
  Bool.pick(G.Expr,test,K.enforce(C.tree(),R.rules()),C.tree())

def loop(+test: Bool, n: Nat) -> G.Expr:
  +t = tree(test)
  G.walk(n,28n,A.part(t,0n),A.part(t,1n),A.part(t,2n),A.part(t,3n),A.part(t,4n))

def args(rec: S.Value, id: S.Value, flag: S.Value) -> G.Env:
  G.Bind{25n,flag,G.Bind{1n,id,G.Bind{0n,rec,G.EmptyEnv{}}}}

def set(test: Bool, which: Nat, rec: S.Value, id: S.Value, flag: S.Value, p: S.Policy) -> S.Value:
  G.execute(A.part(tree(test),which),args(rec,id,flag),p)

def fetch(t: S.Value, i: S.Value, j: Nat) -> S.Value:
  S.apply(~S.column,t,S.apply(~S.pair,i,S.word(j)))

def read(r: S.Value,i: S.Value) -> S.Value:
  S.widen32(fetch(S.member(r,4n),i,6n))

def encoded(r: S.Value,v: S.Value) -> S.Value:
  G.execute(G.Let{29n,G.Name{0n},G.Let{30n,G.Name{33n},C.body7()}},
    G.Bind{33n,v,G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{})

def test_field(rec: S.Value, flags: S.Value, ty: S.Value) -> S.Value:
  check = S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),S.word(0n))
  S.binary(S.And{},S.Exact{},check,encoded(rec,S.widen32(ty)))

def round(+r: S.Value, +v: S.Value, yes: S.Value, no: S.Value, next: S.Value) -> S.Value:
  +xs = S.member(r,4n)
  S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
    S.choose(test_field(r,fetch(xs,v,1n),fetch(xs,v,10n)),yes,S.seq(read(r,v),next)),no)

def one(+test: Bool, +k: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(test,1n+k),G.Bind{28n,v,env},p) ==
   round(G.lookup(env,0n),v,
     set(test,2n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,25n),p),
     set(test,4n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,25n),p),
     G.execute(loop(test,k),G.Bind{28n,read(G.lookup(env,0n),v),G.Bind{28n,v,env}},p)) : S.Value}:
  match test p:
    case True{} S.Exact{}: {==}
    case False{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Modulo{m}: {==}

def walk(n: Nat, +r: S.Value, +v: S.Value, +yes: S.Value, +no: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      round(r,v,yes,no,walk(k,r,read(r,v),yes,no))

def run(n: Nat, +test: Bool, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(test,n),G.Bind{28n,v,env},p) ==
   walk(n,G.lookup(env,0n),v,
     set(test,2n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,25n),p),
     set(test,4n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,25n),p)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +r = G.lookup(env,0n)
      +yes = set(test,2n,r,G.lookup(env,1n),G.lookup(env,25n),p)
      +no = set(test,4n,r,G.lookup(env,1n),G.lookup(env,25n),p)
      %run(k,test,G.Bind{28n,v,env},read(r,v),p) :
        {G.execute(loop(test,1n+k),G.Bind{28n,v,env},p) == round(r,v,yes,no,_) : S.Value}
      one(test,k,env,v,p)

def output(+test: Bool, +v: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
           +id: Nat, +f: Bool, +p: S.Policy) ->
  {set(test,Bool.pick(Nat,v,2n,4n),A.input(xs,ys),S.word(id),S.bit(f),p) ==
   F.source(xs,ys,id,f,v,test,p) : S.Value}:
  match test v p:
    case True{} True{} S.Exact{}: {==}
    case True{} False{} S.Exact{}: {==}
    case False{} True{} S.Exact{}: {==}
    case False{} False{} S.Exact{}: {==}
    case True{} True{} S.Modulo{m}: {==}
    case True{} False{} S.Modulo{m}: {==}
    case False{} True{} S.Modulo{m}: {==}
    case False{} False{} S.Modulo{m}: {==}

def chosen(+pad: Bool, +b: Bool,+hit: S.Value,+tail: S.Value) ->
  {S.choose(S.choose(S.bit(pad),S.bit(b),S.bit(False{})),hit,tail) ==
   S.choose(S.bit(Bool.and(pad,b)),hit,tail) : S.Value}:
  match pad:
    case True{}: {==}
    case False{}: {==}

def found(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>,
          +yes: S.Value, +tail: S.Value) ->
  {S.choose(test_field(A.input(xs,ys),S.word(S.cell(row,1n)),S.word(S.cell(row,10n))),yes,tail) ==
   S.choose(S.bit(D.field(ys,row)),yes,tail) : S.Value}:
  +i = S.link(True{},S.cell(row,10n))
  +pad = Nat.is_eq(B.single(19n,S.cell(row,1n)),0n)
  %Equal.sym(S.Value,E.query(ys,i),S.bit(E.answer(ys,i)),E.correct(ys,i)) :
    {S.choose(S.choose(S.bit(pad),_,S.bit(False{})),yes,tail) ==
     S.choose(S.bit(D.field(ys,row)),yes,tail) : S.Value}
  chosen(pad,E.answer(ys,i),yes,tail)

def selected(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>,
             +yes: S.Value, +tail: S.Value, +next: S.Value, ih: {tail == next : S.Value}) ->
  {S.choose(test_field(A.input(xs,ys),S.word(S.cell(row,1n)),S.word(S.cell(row,10n))),yes,tail) ==
   S.choose(S.bit(D.field(ys,row)),yes,next) : S.Value}:
  %ih : {S.choose(test_field(A.input(xs,ys),S.word(S.cell(row,1n)),S.word(S.cell(row,10n))),yes,tail) ==
    S.choose(S.bit(D.field(ys,row)),yes,_) : S.Value}
  found(xs,ys,row,yes,tail)

def field(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +row: List<&2,Nat>, +yes: S.Value, +no: S.Value, +next: S.Value,
          go: @+v:S.Value -> S.Value,
          ih: {go(S.word(S.link(True{},S.cell(row,6n)))) == next : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),
    S.choose(test_field(A.input(xs,ys),S.within(inside,S.word(S.cell(row,1n))),
      S.within(inside,S.word(S.cell(row,10n)))),yes,
        S.bind(S.widen32(S.within(inside,S.word(S.cell(row,6n)))),go)),no) ==
   N.step(Cmp.is_lt(sign),inside,D.field(ys,row),yes,no,next) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      selected(xs,ys,row,yes,go(S.word(S.link(True{},S.cell(row,6n)))),next,ih)
    case GT{} True{}:
      selected(xs,ys,row,yes,go(S.word(S.link(True{},S.cell(row,6n)))),next,ih)

def agree(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +yes: S.Value, +no: S.Value) ->
  {walk(n,A.input(xs,ys),S.word(i),yes,no) == D.scan(n,xs,ys,i,yes,no) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +next = S.link(True{},S.cell(row,6n))
      field(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,ys,row,yes,no,D.scan(k,xs,ys,next,yes,no),
        +v => walk(k,A.input(xs,ys),v,yes,no),agree(k,xs,ys,next,yes,no))
