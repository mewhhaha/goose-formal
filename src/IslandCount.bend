import Base
import ./ListLinks.bend as L
import ./LiveCell.bend as V
import ./PairWrites.bend as P
import ./Revision.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# A record holds two tables and three scalars. Replacing a value in the
# first table advances one of two counters. The first counter also has a
# copy in column 1 of the second table, in the row that the third scalar
# selects. A selector that is not positive selects no row.
def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, grown: Nat, killed: Nat, island: Nat) -> S.Atom:
  S.Field{0n,S.Table{xs},S.Field{1n,S.Table{ys},S.Field{2n,S.Word{grown},S.Field{3n,S.Word{killed},S.Field{4n,S.Word{island},S.EmptyRecord{}}}}}}

def next(n: Nat) -> Nat:
  S.sum(64n,n,1n)

def count(+ys: List<&2,List<&2,Nat>>, +e: Nat) -> Nat:
  S.cell(S.row_at(ys,e),1n)

def counted(+ys: List<&2,List<&2,Nat>>, +e: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ys,e,1n,next(count(ys,e)))

def advance(p: S.Policy, v: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},p,v,S.word(1n))

def local(+p: S.Policy, +r: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGt{},S.Exact{},S.member(r,4n),S.word(0n)),
    S.update(S.apply(~S.revise,S.member(r,1n),S.apply(~S.pair,S.member(r,4n),S.apply(~S.pair,S.word(1n),
      advance(p,S.apply(~S.column,S.member(r,1n),S.apply(~S.pair,S.member(r,4n),S.word(1n))))))),r,1n),r)

def turn(+p: S.Policy, +v: Nat, +r: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.word(v),S.word(0n)),
    S.bind(S.update(advance(p,S.member(r,2n)),r,2n),+r => local(p,r)),
    S.update(advance(p,S.member(r,3n)),r,3n))

def model(+p: S.Policy, read: S.Value, put: S.Value, +v: Nat, +old: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},read,S.word(v)),old,S.chain(S.update(put,old,0n),+r => turn(p,v,r)))

def machine(+c: Cmp, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat, +v: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_eq(v,0n)),S.Good{record(zs,ys,g,next(k),e)},
    S.choose(S.bit(Cmp.is_le(c)),S.Good{record(zs,ys,next(g),k,e)},
      P.guard(Nat.cmp(e,S.rows(ys)),S.Good{record(zs,counted(ys,e),next(g),k,e)})))

# The bounds check of the read covers the store.
def bumped(+b: Bool, +x: Nat, +y: Nat, +ys: List<&2,List<&2,Nat>>, +e: Nat, +r: S.Atom) ->
  {S.update(S.within(b,S.set_row(ys,e,1n,y)),S.Good{r},1n) ==
   S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(e),S.apply(~S.pair,S.word(1n),S.within(b,S.word(y))))),S.Good{r},1n) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def added(+b: Bool, +x: Nat, +m: Nat) ->
  {S.within(b,S.word(next(x))) == advance(S.Modulo{m},S.within(b,S.word(x))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def placed(+b: Bool, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ws: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat) ->
  {S.within(b,S.Good{record(zs,ws,g,k,e)}) ==
   S.update(S.within(b,S.within(b,S.table(ws))),S.Good{record(zs,ys,g,k,e)},1n) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def store(p: S.Policy, read: S.Value, +ys: List<&2,List<&2,Nat>>, +e: Nat, +r: S.Atom) -> S.Value:
  S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(e),S.apply(~S.pair,S.word(1n),advance(p,read)))),S.Good{r},1n)

def stored(+zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat, +v: S.Value,
           same: {S.within(Nat.is_lt(e,S.rows(ys)),S.word(next(count(ys,e)))) == v : S.Value}) ->
  {S.within(Nat.is_lt(e,S.rows(ys)),S.Good{record(zs,counted(ys,e),g,k,e)}) ==
   S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(e),S.apply(~S.pair,S.word(1n),v))),S.Good{record(zs,ys,g,k,e)},1n) : S.Value}:
  +b = Nat.is_lt(e,S.rows(ys))
  +y = next(count(ys,e))
  +ws = counted(ys,e)
  +r = record(zs,ys,g,k,e)
  +out = S.within(b,S.Good{record(zs,ws,g,k,e)})
  %same : {out == S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(e),S.apply(~S.pair,S.word(1n),_))),S.Good{r},1n) : S.Value}
  %bumped(b,0n,y,ys,e,r) : {out == _ : S.Value}
  %Equal.sym(S.Value,S.set_row(ys,e,1n,y),S.within(b,S.table(ws)),L.edit(ys,e,1n,y)) :
    {out == S.update(S.within(b,_),S.Good{r},1n) : S.Value}
  placed(b,zs,ys,ws,g,k,e)

def selected(+c: Cmp, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat, +m: Nat) ->
  {S.choose(S.bit(Cmp.is_le(c)),S.Good{record(zs,ys,g,k,e)},P.guard(Nat.cmp(e,S.rows(ys)),S.Good{record(zs,counted(ys,e),g,k,e)})) ==
   S.choose(S.bit(Cmp.is_gt(c)),store(S.Modulo{m},S.within(Nat.is_lt(e,S.rows(ys)),S.word(count(ys,e))),ys,e,record(zs,ys,g,k,e)),
     S.Good{record(zs,ys,g,k,e)}) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}:
      +out : S.Value = S.Good{record(zs,counted(ys,e),g,k,e)}
      +b = Nat.is_lt(e,S.rows(ys))
      +read = S.within(b,S.word(count(ys,e)))
      Equal.trans(S.Value,P.guard(Nat.cmp(e,S.rows(ys)),out),S.within(b,out),store(S.Modulo{m},read,ys,e,record(zs,ys,g,k,e)),
        P.gate(Nat.cmp(e,S.rows(ys)),out),
        stored(zs,ys,g,k,e,advance(S.Modulo{m},read),added(b,count(ys,e),m)))

def turned(+z: Bool, +c: Cmp, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat, +m: Nat) ->
  {S.choose(S.bit(z),S.Good{record(zs,ys,g,next(k),e)},S.choose(S.bit(Cmp.is_le(c)),S.Good{record(zs,ys,next(g),k,e)},
     P.guard(Nat.cmp(e,S.rows(ys)),S.Good{record(zs,counted(ys,e),next(g),k,e)}))) ==
   S.choose(S.bit(Bool.not(z)),S.choose(S.bit(Cmp.is_gt(c)),
       store(S.Modulo{m},S.within(Nat.is_lt(e,S.rows(ys)),S.word(count(ys,e))),ys,e,record(zs,ys,next(g),k,e)),S.Good{record(zs,ys,next(g),k,e)}),
     S.Good{record(zs,ys,g,next(k),e)}) : S.Value}:
  match z:
    case True{}: {==}
    case False{}: selected(c,zs,ys,next(g),k,e,m)

def flipped(+q: Bool, +new: S.Value, +old: S.Value) ->
  {S.choose(S.bit(Bool.not(q)),new,old) == S.choose(S.bit(q),old,new) : S.Value}:
  match q:
    case True{}: {==}
    case False{}: {==}

def entered(+d: Cmp, +x: Nat, +v: Nat, +new: S.Value, +p: S.Policy, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat,
            same: {new == turn(p,v,S.Good{record(zs,ys,g,k,e)}) : S.Value}) ->
  {P.guard(d,S.choose(S.bit(Bool.not(Nat.is_eq(x,v))),S.choose(S.bit(Cmp.is_lt(d)),new,S.Fault{}),S.Good{record(xs,ys,g,k,e)})) ==
   model(p,S.within(Cmp.is_lt(d),S.word(x)),S.within(Cmp.is_lt(d),S.table(zs)),v,S.Good{record(xs,ys,g,k,e)}) : S.Value}:
  match d:
    case EQ{}: {==}
    case GT{}: {==}
    case LT{}:
      +old : S.Value = S.Good{record(xs,ys,g,k,e)}
      %same : {S.choose(S.bit(Bool.not(Nat.is_eq(x,v))),new,old) == S.choose(S.bit(Nat.is_eq(x,v)),old,_) : S.Value}
      flipped(Nat.is_eq(x,v),new,old)

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat, +i: Nat, +v: Nat, +m: Nat) ->
  {P.guard(Nat.cmp(i,S.rows(xs)),S.choose(S.bit(Bool.not(Nat.is_eq(P.cell(xs,i),v))),S.choose(S.bit(Nat.is_lt(i,S.rows(xs))),
     machine(Z.compare(e,0n),S.replaced(xs,i,0n,v),ys,g,k,e,v),S.Fault{}),S.Good{record(xs,ys,g,k,e)})) ==
   model(S.Modulo{m},S.within(Nat.is_lt(i,S.rows(xs)),S.word(P.cell(xs,i))),S.set_row(xs,i,0n,v),v,S.Good{record(xs,ys,g,k,e)}) : S.Value}:
  +zs = S.replaced(xs,i,0n,v)
  +a = Nat.is_lt(i,S.rows(xs))
  +old : S.Value = S.Good{record(xs,ys,g,k,e)}
  +new = machine(Z.compare(e,0n),zs,ys,g,k,e,v)
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(a,S.table(zs)),L.edit(xs,i,0n,v)) :
    {P.guard(Nat.cmp(i,S.rows(xs)),S.choose(S.bit(Bool.not(Nat.is_eq(P.cell(xs,i),v))),S.choose(S.bit(a),new,S.Fault{}),old)) ==
     model(S.Modulo{m},S.within(a,S.word(P.cell(xs,i))),_,v,old) : S.Value}
  entered(Nat.cmp(i,S.rows(xs)),P.cell(xs,i),v,new,S.Modulo{m},zs,xs,ys,g,k,e,turned(Nat.is_eq(v,0n),Z.compare(e,0n),zs,ys,g,k,e,m))

# The final record. An equal value changes nothing.
def outcome(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat, +i: Nat, +v: Nat) -> S.Atom:
  +zs = S.replaced(xs,i,0n,v)
  Bool.pick(S.Atom,Nat.is_eq(P.cell(xs,i),v),record(xs,ys,g,k,e),
    Bool.pick(S.Atom,Nat.is_eq(v,0n),record(zs,ys,g,next(k),e),
      Bool.pick(S.Atom,Cmp.is_gt(Z.compare(e,0n)),record(zs,counted(ys,e),next(g),k,e),record(zs,ys,next(g),k,e))))

def allowed(+a: Bool, +x: Nat, +v: Nat, +sk: Bool, +sg: Bool, +c: Cmp, +b: Bool, +y: Nat) -> S.Value:
  S.choose(S.bit(a),S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.within(a,S.word(x)),S.word(v)),
    S.choose(S.binary(S.Eq{},S.Exact{},S.word(v),S.word(0n)),S.bit(sk),
      S.choose(S.bit(sg),S.choose(S.bit(Cmp.is_le(c)),S.bit(True{}),S.choose(S.bit(b),
        S.calculate(S.Plus{},True{},S.Exact{},S.within(b,S.word(y)),S.word(1n)),S.bit(False{}))),S.bit(False{})))),S.bit(False{}))

def Admitted(b: Bool, y: Nat) -> Type:
  {b == True{} : Bool} & {S.safe(S.Plus{},63n,y,1n) == True{} : Bool}

def admitted(+b: Bool, +y: Nat,
             ok: {S.choose(S.bit(b),S.calculate(S.Plus{},True{},S.Exact{},S.within(b,S.word(y)),S.word(1n)),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  Admitted(b,y):
  match b:
    case True{}: ({==},R.bound(S.safe(S.Plus{},63n,y,1n),ok))
    case False{}: Empty.absurd(Admitted(False{},y),T.yes(S.bit(False{}),ok))

def exact(+b: Bool, +y: Nat, ok: {S.safe(S.Plus{},63n,y,1n) == True{} : Bool}) ->
  {S.within(b,S.word(next(y))) == advance(S.Exact{},S.within(b,S.word(y))) : S.Value}:
  match b:
    case True{}: Equal.sym(S.Value,S.checked(S.safe(S.Plus{},63n,y,1n),next(y)),S.word(next(y)),V.advanced(S.safe(S.Plus{},63n,y,1n),next(y),ok))
    case False{}: {==}

def inside(+b: Bool, +v: S.Value, ok: {b == True{} : Bool}) -> {S.within(b,v) == v : S.Value}:
  %Equal.sym(Bool,b,True{},ok) : {S.within(_,v) == v : S.Value}
  {==}

def rowed(+zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat,
          ok: Admitted(Nat.is_lt(e,S.rows(ys)),count(ys,e))) ->
  {store(S.Exact{},S.within(Nat.is_lt(e,S.rows(ys)),S.word(count(ys,e))),ys,e,record(zs,ys,g,k,e)) ==
   S.Good{record(zs,counted(ys,e),g,k,e)} : S.Value}:
  (h,safe) = ok
  +b = Nat.is_lt(e,S.rows(ys))
  +read = S.within(b,S.word(count(ys,e)))
  +out : S.Value = S.Good{record(zs,counted(ys,e),g,k,e)}
  +got = store(S.Exact{},read,ys,e,record(zs,ys,g,k,e))
  Equal.trans(S.Value,got,S.within(b,out),out,
    Equal.sym(S.Value,S.within(b,out),got,stored(zs,ys,g,k,e,advance(S.Exact{},read),exact(b,count(ys,e),safe))),inside(b,out,h))

def island(+c: Cmp, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat,
           ok: {S.choose(S.bit(Cmp.is_le(c)),S.bit(True{}),S.choose(S.bit(Nat.is_lt(e,S.rows(ys))),
             S.calculate(S.Plus{},True{},S.Exact{},S.within(Nat.is_lt(e,S.rows(ys)),S.word(count(ys,e))),S.word(1n)),S.bit(False{}))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_gt(c)),store(S.Exact{},S.within(Nat.is_lt(e,S.rows(ys)),S.word(count(ys,e))),ys,e,record(zs,ys,g,k,e)),
     S.Good{record(zs,ys,g,k,e)}) ==
   S.Good{Bool.pick(S.Atom,Cmp.is_gt(c),record(zs,counted(ys,e),g,k,e),record(zs,ys,g,k,e))} : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: rowed(zs,ys,g,k,e,admitted(Nat.is_lt(e,S.rows(ys)),count(ys,e),ok))

def settled(+q: Bool, +z: Bool, +sk: Bool, +sg: Bool, +old: S.Atom, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            +g: Nat, +k: Nat, +e: Nat,
            ok: {S.choose(S.bit(q),S.bit(True{}),S.choose(S.bit(z),S.bit(sk),S.choose(S.bit(sg),
              S.choose(S.bit(Cmp.is_le(Z.compare(e,0n))),S.bit(True{}),S.choose(S.bit(Nat.is_lt(e,S.rows(ys))),
                S.calculate(S.Plus{},True{},S.Exact{},S.within(Nat.is_lt(e,S.rows(ys)),S.word(count(ys,e))),S.word(1n)),S.bit(False{}))),S.bit(False{})))) ==
              S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(q),S.Good{old},S.choose(S.bit(Bool.not(z)),
     S.bind(S.update(S.checked(sg,next(g)),S.Good{record(zs,ys,g,k,e)},2n),+r => local(S.Exact{},r)),
     S.update(S.checked(sk,next(k)),S.Good{record(zs,ys,g,k,e)},3n))) ==
   S.Good{Bool.pick(S.Atom,q,old,Bool.pick(S.Atom,z,record(zs,ys,g,next(k),e),
     Bool.pick(S.Atom,Cmp.is_gt(Z.compare(e,0n)),record(zs,counted(ys,e),next(g),k,e),record(zs,ys,next(g),k,e))))} : S.Value}:
  match q z sk sg:
    case True{} _ _ _: {==}
    case False{} True{} True{} _: {==}
    case False{} True{} False{} sg:
      Empty.absurd({S.Fault{} == S.Good{record(zs,ys,g,next(k),e)} : S.Value},T.yes(S.bit(False{}),ok))
    case False{} False{} sk False{}:
      Empty.absurd({S.Fault{} == S.Good{Bool.pick(S.Atom,Cmp.is_gt(Z.compare(e,0n)),record(zs,counted(ys,e),next(g),k,e),record(zs,ys,next(g),k,e))} : S.Value},
        T.yes(S.bit(False{}),ok))
    case False{} False{} sk True{}: island(Z.compare(e,0n),zs,ys,next(g),k,e,ok)

def opened(+a: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +x: Nat, +g: Nat, +k: Nat, +e: Nat, +v: Nat,
           ok: {allowed(a,x,v,S.safe(S.Plus{},63n,k,1n),S.safe(S.Plus{},63n,g,1n),
                  Z.compare(e,0n),Nat.is_lt(e,S.rows(ys)),count(ys,e)) == S.bit(True{}) : S.Value}) ->
  {model(S.Exact{},S.within(a,S.word(x)),S.within(a,S.table(zs)),v,S.Good{record(xs,ys,g,k,e)}) ==
   S.Good{Bool.pick(S.Atom,Nat.is_eq(x,v),record(xs,ys,g,k,e),Bool.pick(S.Atom,Nat.is_eq(v,0n),record(zs,ys,g,next(k),e),
     Bool.pick(S.Atom,Cmp.is_gt(Z.compare(e,0n)),record(zs,counted(ys,e),next(g),k,e),record(zs,ys,next(g),k,e))))} : S.Value}:
  match a:
    case True{}: settled(Nat.is_eq(x,v),Nat.is_eq(v,0n),S.safe(S.Plus{},63n,k,1n),S.safe(S.Plus{},63n,g,1n),record(xs,ys,g,k,e),zs,ys,g,k,e,ok)
    case False{}:
      Empty.absurd({S.Fault{} == S.Good{Bool.pick(S.Atom,Nat.is_eq(x,v),record(xs,ys,g,k,e),Bool.pick(S.Atom,Nat.is_eq(v,0n),record(zs,ys,g,next(k),e),
        Bool.pick(S.Atom,Cmp.is_gt(Z.compare(e,0n)),record(zs,counted(ys,e),next(g),k,e),record(zs,ys,next(g),k,e))))} : S.Value},T.yes(S.bit(False{}),ok))

def closed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +g: Nat, +k: Nat, +e: Nat, +i: Nat, +v: Nat,
           ok: {allowed(Nat.is_lt(i,S.rows(xs)),P.cell(xs,i),v,S.safe(S.Plus{},63n,k,1n),S.safe(S.Plus{},63n,g,1n),
                  Z.compare(e,0n),Nat.is_lt(e,S.rows(ys)),count(ys,e)) == S.bit(True{}) : S.Value}) ->
  {model(S.Exact{},S.within(Nat.is_lt(i,S.rows(xs)),S.word(P.cell(xs,i))),S.set_row(xs,i,0n,v),v,S.Good{record(xs,ys,g,k,e)}) ==
   S.Good{outcome(xs,ys,g,k,e,i,v)} : S.Value}:
  +zs = S.replaced(xs,i,0n,v)
  +a = Nat.is_lt(i,S.rows(xs))
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(a,S.table(zs)),L.edit(xs,i,0n,v)) :
    {model(S.Exact{},S.within(a,S.word(P.cell(xs,i))),_,v,S.Good{record(xs,ys,g,k,e)}) == S.Good{outcome(xs,ys,g,k,e,i,v)} : S.Value}
  opened(a,xs,ys,zs,P.cell(xs,i),g,k,e,v,ok)
