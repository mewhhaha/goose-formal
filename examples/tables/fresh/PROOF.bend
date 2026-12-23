import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./NestSpec.bend as Q
import ./NestModel.bend as V
import ./NestTotal.bend as T
import ./FreshModel.bend as F
import ./FreshSource.bend as N
import ./Cursor32.bend as D
import ./NestGuard.bend as K
import ./Contracts.bend as Checked

def Laws.fresh(xs,ts,ss,e,o):
  N.exact(xs,ts,ss,e,o)

def translation(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat) ->
  {M.run(xs,ts,ss,e,o) == S.predicate(G.eval(C.tree(),C.inputs(xs,ts,ss,e,o),S.Exact{})) : Maybe<&2,Bool>}:
  +out = Laws.result(S.Exact{},xs,ts,ss,e,o)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ts,ss,e,o),S.Exact{}),V.value(out),N.source(xs,ts,ss,e,o,S.Exact{})) :
    {M.run(xs,ts,ss,e,o) == S.predicate(_) : Maybe<&2,Bool>}
  %Equal.sym(Maybe<&2,Bool>,S.predicate(V.value(out)),out,N.answered(out)) : {M.run(xs,ts,ss,e,o) == _ : Maybe<&2,Bool>}
  N.exact(xs,ts,ss,e,o)

# What the entry condition says about one input. The symbol and its type
# only matter for a name.
def typed(+ts: List<&2,List<&2,Nat>>, +t: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(ts)))

def known(+ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> Bool:
  +s = D.wide(S.cell(row,11n))
  Bool.or(Laws.unnamed(row),Bool.and(Nat.is_lt(s,S.rows(ss)),typed(ts,S.cell(S.row_at(ss,s),1n))))

def searched(+xs: List<&2,List<&2,Nat>>, +o: Nat) -> Bool:
  Bool.and(S.optional_link(o,S.rows(xs)),T.family(xs))

def entry(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat) -> Bool:
  Bool.and(Nat.is_lt(e,S.rows(xs)),Bool.and(searched(xs,o),known(ts,ss,S.row_at(xs,e))))

def both(v: S.Value, w: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},v,w)

def linked(+v: S.Value, +limit: Nat) -> S.Value:
  V.either(S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),S.binary(S.Lt{},S.Exact{},v,S.word(limit)))

def link(low: Bool, +inside: Bool) -> {V.either(S.bit(low),S.bit(inside)) == S.bit(Bool.or(low,inside)) : S.Value}:
  match low:
    case False{}: {==}
    case True{}: {==}

def symbol(here: Bool, +t: Nat, +limit: Nat) ->
  {both(S.bit(here),linked(S.within(here,S.word(t)),limit)) == S.bit(Bool.and(here,Bool.or(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,limit)))) : S.Value}:
  match here:
    case False{}: {==}
    case True{}: link(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,limit))

def kind(other: Bool, +low: Bool, +rest: S.Value, +b: Bool, ok: {rest == S.bit(b) : S.Value}) ->
  {V.either(V.either(S.bit(other),S.bit(low)),rest) == S.bit(Bool.or(Bool.or(other,low),b)) : S.Value}:
  match other low:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: Equal.trans(S.Value,V.either(S.bit(False{}),rest),V.either(S.bit(False{}),S.bit(b)),S.bit(b),
      %ok : {V.either(S.bit(False{}),rest) == V.either(S.bit(False{}),_) : S.Value} {==},{==})

def flat(low: Bool, inside: Bool, fam: Bool, +b: Bool) ->
  {both(both(S.choose(S.bit(low),S.bit(True{}),S.bit(inside)),S.bit(fam)),S.bit(b)) == S.bit(Bool.and(Bool.and(Bool.or(low,inside),fam),b)) : S.Value}:
  match low inside fam:
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} _ False{}: {==}
    case True{} _ True{}: {==}

def outer(+low: Bool, +inside: Bool, +fam: Bool, +rest: S.Value, +b: Bool, ok: {rest == S.bit(b) : S.Value}) ->
  {both(both(S.choose(S.bit(low),S.bit(True{}),S.bit(inside)),S.bit(fam)),rest) == S.bit(Bool.and(Bool.and(Bool.or(low,inside),fam),b)) : S.Value}:
  %Equal.sym(S.Value,rest,S.bit(b),ok) :
    {both(both(S.choose(S.bit(low),S.bit(True{}),S.bit(inside)),S.bit(fam)),_) == S.bit(Bool.and(Bool.and(Bool.or(low,inside),fam),b)) : S.Value}
  flat(low,inside,fam,b)

def cell(+xs: List<&2,List<&2,Nat>>, here: Bool, +e: Nat, +k: Nat) -> S.Value:
  S.within(here,S.word(S.cell(S.row_at(xs,e),k)))

def names(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +here: Bool, +e: Nat) -> S.Value:
  +s = S.widen32(cell(xs,here,e,11n))
  +t = S.apply(S.column,S.table(ss),S.apply(S.pair,s,S.word(1n)))
  V.either(V.either(S.binary(S.Ne{},S.Exact{},S.widen32(cell(xs,here,e,2n)),S.word(17n)),S.binary(S.SignedLt32{},S.Exact{},cell(xs,here,e,11n),S.word(0n))),
    both(S.binary(S.Lt{},S.Exact{},s,S.word(S.rows(ss))),V.either(S.binary(S.SignedLt{},S.Exact{},t,S.word(0n)),S.binary(S.Lt{},S.Exact{},t,S.word(S.rows(ts))))))

def there(here: Bool, +xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat) ->
  {S.choose(S.bit(here),both(both(S.choose(S.bit(Cmp.is_lt(Z.compare(o,0n))),S.bit(True{}),S.bit(Nat.is_lt(o,S.rows(xs)))),S.bit(T.family(xs))),
     names(xs,ts,ss,here,e)),S.bit(False{})) == S.bit(Bool.and(here,Bool.and(searched(xs,o),known(ts,ss,S.row_at(xs,e))))) : S.Value}:
  match here:
    case False{}: {==}
    case True{}:
      +row = S.row_at(xs,e)
      +s = D.wide(S.cell(row,11n))
      +t = S.cell(S.row_at(ss,s),1n)
      outer(Cmp.is_lt(Z.compare(o,0n)),Nat.is_lt(o,S.rows(xs)),T.family(xs),names(xs,ts,ss,True{},e),known(ts,ss,row),
        kind(Bool.not(Q.is_kind(row,17n)),Cmp.is_lt(Z.compare32(S.cell(row,11n),0n)),
          both(S.bit(Nat.is_lt(s,S.rows(ss))),linked(S.within(Nat.is_lt(s,S.rows(ss)),S.word(t)),S.rows(ts))),
          Bool.and(Nat.is_lt(s,S.rows(ss)),typed(ts,t)),
          symbol(Nat.is_lt(s,S.rows(ss)),t,S.rows(ts))))

def admitted(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat) ->
  {G.eval(Requires.entry(),C.inputs(xs,ts,ss,e,o),S.Exact{}) == S.bit(entry(xs,ts,ss,S.bits64(e),S.bits64(o))) : S.Value}:
  there(Nat.is_lt(S.bits64(e),S.rows(xs)),xs,ts,ss,S.bits64(e),S.bits64(o))

# Every admitted question is decided. A name's rows exist, and the search
# answers from any owner.
def decided(node: Bool, unnamed: Bool, sym: Bool, untyped: Bool, have: Bool, ref: Bool, out: Bool, +bound: Maybe<&2,Bool>,
            +search: Bool, ok: {Bool.and(node,Bool.and(search,Bool.or(unnamed,Bool.and(sym,Bool.or(untyped,have))))) == True{} : Bool},
            go: T.Answers(bound)) -> T.Answers(Laws.decide(node,unnamed,sym,untyped,have,ref,out,bound)):
  match node unnamed sym untyped have ref out:
    case False{} _ _ _ _ _ _: T.impossible(T.Answers(None{}),ok)
    case True{} True{} _ _ _ _ _: (False{},{==})
    case True{} False{} False{} _ _ _ _: T.impossible(T.Answers(None{}),T.right(search,False{},ok))
    case True{} False{} True{} True{} _ _ _: (False{},{==})
    case True{} False{} True{} False{} False{} _ _: T.impossible(T.Answers(None{}),T.right(search,False{},ok))
    case True{} False{} True{} False{} True{} True{} _: (False{},{==})
    case True{} False{} True{} False{} True{} False{} True{}: (False{},{==})
    case True{} False{} True{} False{} True{} False{} False{}: go

def answers(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat,
            +ok: {entry(xs,ts,ss,S.bits64(e),S.bits64(o)) == True{} : Bool}) -> T.Answers(Laws.result(S.Exact{},xs,ts,ss,e,o)):
  +row = S.row_at(xs,S.bits64(e))
  +s = D.wide(S.cell(row,11n))
  +symbol = S.row_at(ss,s)
  +t = S.cell(symbol,1n)
  +node = Nat.is_lt(S.bits64(e),S.rows(xs))
  +rest = Bool.and(searched(xs,S.bits64(o)),known(ts,ss,row))
  decided(node,Laws.unnamed(row),Nat.is_lt(s,S.rows(ss)),Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(ts)),
    Laws.reference(S.row_at(ts,t)),Laws.outside(symbol),Q.search(S.Exact{},xs,S.bits64(o),s,0n),searched(xs,S.bits64(o)),ok,
    T.total(xs,S.bits64(o),s,0n,T.left(searched(xs,S.bits64(o)),known(ts,ss,row),T.right(node,rest,ok))))

def Safety.total(xs,ts,ss,e,o,allowed):
  +xs = xs
  +ts = ts
  +ss = ss
  +e = e
  +o = o
  %Equal.sym(Maybe<&2,Bool>,M.run(xs,ts,ss,e,o),Laws.result(S.Exact{},xs,ts,ss,e,o),N.exact(xs,ts,ss,e,o)) : T.Answers(_)
  answers(xs,ts,ss,e,o,T.truth(entry(xs,ts,ss,S.bits64(e),S.bits64(o)),
    %admitted(xs,ts,ss,e,o) : {_ == S.bit(True{}) : S.Value} allowed))

# The search starts from the owner, which the entry condition covers.
def guarded(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat) -> S.Value:
  +env = N.scope(xs,ts,ss,e,o)
  S.seq(G.lookup(env,5n),S.seq(G.lookup(env,6n),S.seq(G.lookup(env,7n),S.seq(G.lookup(env,8n),
    G.execute(K.checked(K.tree(n,1n+S.rows(xs))),env,S.Exact{})))))

def before(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat) ->
  {G.eval(Checked.enforce(C.tree(),Requires.rules()),C.inputs(xs,ts,ss,e,o),S.Exact{}) ==
   F.outer(N.record(xs,ts,ss),S.word64(e),+v => guarded(S.paced(S.rows(xs),130n),xs,ts,ss,e,o)) : S.Value}:
  {==}

def Safety.calls(xs,ts,ss,e,o,allowed):
  +xs = xs
  +ts = ts
  +ss = ss
  +e = e
  +o = o
  +n = S.paced(S.rows(xs),130n)
  +env = N.scope(xs,ts,ss,e,o)
  +i = S.bits64(o)
  +a = S.optional_link(i,S.rows(xs))
  +b = known(ts,ss,S.row_at(xs,S.bits64(e)))
  +ok = T.left(searched(xs,i),b,T.right(Nat.is_lt(S.bits64(e),S.rows(xs)),Bool.and(searched(xs,i),b),T.truth(entry(xs,ts,ss,S.bits64(e),i),
    %admitted(xs,ts,ss,e,o) : {_ == S.bit(True{}) : S.Value} allowed)))
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ts,ss,e,o),S.Exact{}),F.outer(N.record(xs,ts,ss),S.word64(e),+v => N.opened(n,xs,ts,ss,e,o,S.Exact{})),N.before(xs,ts,ss,e,o,S.Exact{})) :
    {G.eval(Checked.enforce(C.tree(),Requires.rules()),C.inputs(xs,ts,ss,e,o),S.Exact{}) == _ : S.Value}
  %K.answers(n,env,F.others(ts,ss),xs,i,0n,{==},{==},{==},T.left(a,T.family(xs),ok),T.right(a,T.family(xs),ok),{==}) :
    {G.eval(Checked.enforce(C.tree(),Requires.rules()),C.inputs(xs,ts,ss,e,o),S.Exact{}) ==
     F.outer(N.record(xs,ts,ss),S.word64(e),+v => S.seq(G.lookup(env,5n),S.seq(G.lookup(env,6n),S.seq(G.lookup(env,7n),S.seq(G.lookup(env,8n),_))))) : S.Value}
  before(xs,ts,ss,e,o)

# One node of kind 0 whose child list is empty. Keep the end marker
# abstract. It has too many digits to expand.
def alone(+j: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,0n,0n,j]]

def childless(+j: Nat, ok: {Z.compare(D.wide(j),0n) == LT{} : Cmp}) -> {T.family(alone(j)) == True{} : Bool}:
  +i = D.wide(j)
  %Equal.sym(Cmp,Z.compare(i,0n),LT{},ok) : {Bool.and(Bool.and(Bool.or(Cmp.is_lt(_),
    Bool.and(Nat.is_lt(i,1n),S.acyclic(1n,alone(j),6n,True{},S.Always{},[i],D.wide(S.cell(S.row_at(alone(j),i),6n))))),True{}),True{}) == True{} : Bool}
  {==}

def witness(+j: Nat, ok: {Z.compare(D.wide(j),0n) == LT{} : Cmp}) ->
  {G.eval(Requires.entry(),C.inputs(alone(j),[],[],0n,0n),S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,T.family(alone(j)),True{},childless(j,ok)) :
    {both(both(S.bit(True{}),S.bit(_)),S.bit(True{})) == S.bit(True{}) : S.Value}
  {==}

def Safety.satisfiable():
  +j = Z.weight(31n)
  (alone(j),([],([],(0n,(0n,witness(j,D.negative(j,D.high(31n))))))))
