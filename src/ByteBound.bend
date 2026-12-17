import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./ByteClass.bend as D
import ./ByteTests.bend as T
import ./Memo.bend as M
import ./MemoLookup.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as U
import ./TypeQuery.bend as K

def path(+xs: List<&2,List<&2,Nat>>, i: Nat) -> Bool:
  S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},i)

def decl(+i: Nat, n: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,n))

def Ready(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> Type:
  {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} &
    {S.safe(S.Plus{},63n,i,1n) == True{} : Bool} &
    A.Truth(decl(D.cell(ys,i,3n),S.rows(xs))) &
    A.Truth(path(xs,D.cell(ys,i,4n)))

def condition(early: Bool, +inside: Bool, increment: Bool, d: Nat, first: Nat, +xs: List<&2,List<&2,Nat>>) -> S.Value:
  +at = S.within(inside,S.word(d))
  live = S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},at,S.word(0n)),
         S.binary(S.Lt{},S.Exact{},at,S.word(S.rows(xs))))
  chain = S.check_path(S.within(inside,S.word(first)),S.table(xs),6n,True{},S.Always{})
  S.choose(S.bit(early),S.bit(True{}),S.choose(S.bit(inside),
    S.choose(S.bit(increment),S.binary(S.And{},S.Exact{},live,chain),S.bit(False{})),S.bit(False{})))

def allowed(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  condition(D.early(i),Nat.is_lt(i,S.rows(ys)),S.safe(S.Plus{},63n,i,1n),
    D.cell(ys,i,3n),D.cell(ys,i,4n),xs)

def checks(+negative: Bool,+inside: Bool,+simple: Bool,
           ok: U.Active(S.binary(S.And{},S.Exact{},S.choose(S.bit(negative),S.bit(True{}),S.bit(inside)),S.bit(simple)))) ->
  A.Truth(Bool.or(negative,inside)) & A.Truth(simple):
  match negative inside simple:
    case True{} _ True{}: (Unit{},Unit{})
    case True{} _ False{}: match ok:
    case False{} True{} True{}: (Unit{},Unit{})
    case False{} True{} False{}: match ok:
    case False{} False{} _: match ok:

def use(-P: Type,+early: Bool, +inside: Bool, +safe: Bool, +d: Nat, +first: Nat, +xs: List<&2,List<&2,Nat>>,
        ok: U.Active(condition(early,inside,safe,d,first,xs)),
        skip: {early == True{} : Bool} -> P,
        enter: ({inside == True{} : Bool} & {safe == True{} : Bool} &
          A.Truth(decl(d,S.rows(xs))) & A.Truth(path(xs,first))) -> P) -> P:
  match early inside safe:
    case True{} _ _: skip({==})
    case False{} False{} _: match ok:
    case False{} True{} False{}: match ok:
    case False{} True{} True{}:
      enter(({==},{==},checks(Cmp.is_lt(Z.compare(d,0n)),Nat.is_lt(d,S.rows(xs)),path(xs,first),ok)))

def admit(-P: Type,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          ok: {allowed(xs,ys,i) == S.bit(True{}) : S.Value},
          skip: {D.early(i) == True{} : Bool} -> P, enter: Ready(xs,ys,i) -> P) -> P:
  use(P,D.early(i),Nat.is_lt(i,S.rows(ys)),S.safe(S.Plus{},63n,i,1n),D.cell(ys,i,3n),D.cell(ys,i,4n),xs,
    U.yes(allowed(xs,ys,i),ok),skip,enter)

def omitted(+early: Bool,+valid: Bool,+kind: Nat) ->
  {S.choose(S.bit(early),S.bit(True{}),
    S.binary(S.Ne{},S.Exact{},S.Good{Bool.pick(S.Atom,valid,S.Word{kind},S.Word{0n})},S.word(8n))) ==
    S.bit(Bool.or(early,Bool.or(Bool.not(valid),Nat.is_ne(kind,8n)))) : S.Value}:
  match early valid:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def ignore(+ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {T.ignore(ys,i) == S.bit(D.skip(ys,i)) : S.Value}:
  +n = S.rows(ys)
  +kind = D.cell(ys,i,0n)
  %Equal.sym(S.Value,T.kind(ys,i),S.Good{Bool.pick(S.Atom,D.valid(ys,i),S.Word{kind},S.Word{0n})},
    K.lookup_safe(Z.high(63n,i),Z.high(63n,n),i,n,kind,S.Word{0n})) :
    {S.choose(S.bit(D.early(i)),S.bit(True{}),S.binary(S.Ne{},S.Exact{},_,S.word(8n))) ==
     S.bit(D.skip(ys,i)) : S.Value}
  omitted(D.early(i),D.valid(ys,i),kind)

def contents(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +old = D.cell(ys,i,23n)
  H.stored(D.hit(old,S.sum(64n,i,1n)),D.saved(old))

def bit_read(+check: Bool,+old: Nat,+tag: Nat) ->
  {T.guarded(Bool.pick(S.Value,check,S.bit(True{}),S.bit(True{})),M.read(S.word(old),S.word(tag),S.word(0n))) ==
   H.stored(D.hit(old,tag),D.saved(old)) : S.Value}:
  match check:
    case True{}: H.read(old,tag)
    case False{}: H.read(old,tag)

def bits(+check: Bool, +a: Bool, +b: Bool, +old: Nat, +tag: Nat,
         inside: {a == True{} : Bool}, safe: {b == True{} : Bool}) ->
  {T.guarded(Bool.pick(S.Value,check,M.permitted(a,b,True{},0n),S.bit(True{})),
    M.read(S.within(a,S.word(old)),S.checked(b,tag),S.word(0n))) ==
   H.stored(D.hit(old,tag),D.saved(old)) : S.Value}:
  %Equal.sym(Bool,a,True{},inside) :
    {T.guarded(Bool.pick(S.Value,check,M.permitted(_,b,True{},0n),S.bit(True{})),
      M.read(S.within(_,S.word(old)),S.checked(b,tag),S.word(0n))) ==
     H.stored(D.hit(old,tag),D.saved(old)) : S.Value}
  %Equal.sym(Bool,b,True{},safe) :
    {T.guarded(Bool.pick(S.Value,check,M.permitted(True{},_,True{},0n),S.bit(True{})),
      M.read(S.word(old),S.checked(_,tag),S.word(0n))) ==
     H.stored(D.hit(old,tag),D.saved(old)) : S.Value}
  bit_read(check,old,tag)

def memory(+ys: List<&2,List<&2,Nat>>, +i: Nat, +test: Bool, inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           safe: {S.safe(S.Plus{},63n,i,1n) == True{} : Bool}) ->
  {T.known(ys,i,test,S.Exact{}) == contents(ys,i) : S.Value}:
  bits(test,Nat.is_lt(i,S.rows(ys)),S.safe(S.Plus{},63n,i,1n),D.cell(ys,i,23n),S.sum(64n,i,1n),inside,safe)

def legal(+negative: Bool,+kind: Bool, +sign: Cmp, +inside: Bool, ok: A.Truth(Bool.or(Cmp.is_lt(sign),inside))) ->
  {S.choose(S.bit(negative),S.bit(True{}),S.binary(S.Or{},S.Exact{},
    S.invert(S.choose(S.bit(kind),S.bit(Cmp.is_ge(sign)),S.bit(False{}))),S.bit(inside))) ==
   S.bit(True{}) : S.Value}:
  match negative kind sign inside:
    case True{} _ _ _: {==}
    case False{} False{} _ _: {==}
    case False{} True{} LT{} _: {==}
    case False{} True{} EQ{} True{}: {==}
    case False{} True{} GT{} True{}: {==}
    case False{} True{} EQ{} False{}: match ok:
    case False{} True{} GT{} False{}: match ok:

def guard(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          fits: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}, ok: A.Truth(decl(D.cell(ys,i,3n),S.rows(xs)))) ->
  {T.root_guard(xs,ys,i) == S.bit(True{}) : S.Value}:
  +d = D.cell(ys,i,3n)
  +k = D.cell(ys,i,0n)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},fits) :
    {S.choose(S.bit(neg),S.bit(True{}),S.choose(S.bit(_),
      S.binary(S.Or{},S.Exact{},S.invert(S.binary(S.And{},S.Exact{},
        S.binary(S.Eq{},S.Exact{},S.within(_,S.word(k)),S.word(8n)),
        S.binary(S.SignedGe{},S.Exact{},S.within(_,S.word(d)),S.word(0n)))),
        S.binary(S.Lt{},S.Exact{},S.within(_,S.word(d)),S.word(S.rows(xs)))),S.bit(False{}))) == S.bit(True{}) : S.Value}
  legal(neg,Nat.is_eq(k,8n),Z.compare(d,0n),Nat.is_lt(d,S.rows(xs)),ok)

def given(+test: Bool,+guard: S.Value, proof: {guard == S.bit(True{}) : S.Value}) ->
  {Bool.pick(S.Value,test,guard,S.bit(True{})) == S.bit(True{}) : S.Value}:
  match test:
    case True{}: proof
    case False{}: {==}

def flag(+tag: Bool, +flag: Bool) ->
  {S.choose(S.bit(tag),S.bit(flag),S.bit(False{})) == S.bit(Bool.and(tag,flag)) : S.Value}:
  match tag:
    case True{}: {==}
    case False{}: {==}

def marked(+kind: Bool, +sign: Cmp, +inside: Bool, +tag: Nat, +flags: Nat,
           ok: A.Truth(Bool.or(Cmp.is_lt(sign),inside))) ->
  {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},
    S.choose(S.bit(kind),S.bit(Cmp.is_ge(sign)),S.bit(False{})),
    S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(tag))),S.word(5n))),
    S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(inside,S.word(flags)),S.power(43n)),S.word(0n))) ==
   S.bit(Bool.and(kind,Bool.and(Cmp.is_ge(sign),Bool.and(Nat.is_eq(S.link(True{},tag),5n),
     Nat.is_ne(B.single(43n,flags),0n))))) : S.Value}:
  match kind sign inside:
    case False{} _ _: {==}
    case True{} LT{} _: {==}
    case True{} EQ{} True{}: flag(Nat.is_eq(S.link(True{},tag),5n),Nat.is_ne(B.single(43n,flags),0n))
    case True{} GT{} True{}: flag(Nat.is_eq(S.link(True{},tag),5n),Nat.is_ne(B.single(43n,flags),0n))
    case True{} EQ{} False{}: match ok:
    case True{} GT{} False{}: match ok:

def guarded(+sign: Cmp, +v: S.Value, +b: Bool, eq: {v == S.bit(b) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),v) == S.bit(Bool.and(Cmp.is_ge(sign),b)) : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: eq
    case GT{}: eq

def holds(+b: Bool, ok: A.Truth(b)) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def use_true(+b: Bool, ok: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : A.Truth(_) Unit{}

def root(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +test: Bool,
         +fits: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}, ok: A.Truth(decl(D.cell(ys,i,3n),S.rows(xs)))) ->
  {T.root(xs,ys,i,test) == S.bit(D.root(xs,ys,i)) : S.Value}:
  +d = D.cell(ys,i,3n)
  +k = D.cell(ys,i,0n)
  +row = S.row_at(xs,d)
  +tag = S.cell(row,2n)
  +flags = S.cell(row,1n)
  +sign = Z.compare(d,0n)
  +x = S.within(Nat.is_lt(i,S.rows(ys)),S.Good{S.Row{S.row_at(ys,i)}})
  +active = decl(d,S.rows(xs))
  +yes : {active == True{} : Bool} = holds(active,ok)
  +bound = T.root_guard(xs,ys,i)
  %Equal.sym(S.Value,Bool.pick(S.Value,test,bound,S.bit(True{})),S.bit(True{}),
    given(test,bound,guard(xs,ys,i,fits,use_true(active,yes)))) :
    {S.choose(_,S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),
       S.bind(x,+r => T.marked(S.member(r,0n),S.member(r,3n),xs))),S.Fault{}) == S.bit(D.root(xs,ys,i)) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},fits) :
    {S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),
       S.bind(S.within(_,S.Good{S.Row{S.row_at(ys,i)}}),+r => T.marked(S.member(r,0n),S.member(r,3n),xs))) ==
      S.bit(D.root(xs,ys,i)) : S.Value}
  guarded(Z.compare(i,0n),T.marked(S.word(k),S.word(d),xs),
    Bool.and(Nat.is_eq(k,8n),Bool.and(Cmp.is_ge(sign),Bool.and(Nat.is_eq(S.link(True{},tag),5n),
      Nat.is_ne(B.single(43n,flags),0n)))),marked(Nat.is_eq(k,8n),sign,Nat.is_lt(d,S.rows(xs)),tag,flags,use_true(active,yes)))
