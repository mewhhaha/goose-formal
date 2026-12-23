import Base
import ./Bits.bend as B
import ./ListLinks.bend as L
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./Token.bend as T

# The summary index is the word index divided by 64, rounded down.
def group(i: Nat) -> Nat:
  S.signed_shift(i,6n)

# One record owns a table of words and a table of group summaries.
# Every edit reads and writes one element of a single table.
type Edit is Data:
  Mark{}
  Clear{}

def operator(e: Edit) -> S.Op:
  match e:
    case Mark{}: S.BitOr{64n}
    case Clear{}: S.AndNot64{}

def word(e: Edit, x: Nat, y: Nat) -> Nat:
  match e:
    case Mark{}: B.word_or(64n,x,y)
    case Clear{}: B.and_not(64n,x,y)

def cell(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def edited(e: Edit, +xs: List<&2,List<&2,Nat>>, +i: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,0n,word(e,cell(xs,i),v))

def read(t: S.Value, i: Nat) -> S.Value:
  S.apply(~S.column,t,S.apply(~S.pair,S.word(i),S.word(0n)))

def edit(e: Edit, +t: S.Value, +i: Nat, v: Nat) -> S.Value:
  S.apply(~S.revise,t,S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),
    S.binary(operator(e),S.Exact{},read(t,i),S.word(v)))))

def owner(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{0n,S.Table{xs},S.Field{1n,S.Table{ys},S.EmptyRecord{}}}

# The read succeeds exactly when the write does. A missing row faults.
def once(+e: Edit, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +ok: Bool) ->
  {S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),
     S.binary(operator(e),S.Exact{},S.within(ok,S.word(cell(xs,i))),S.word(v))))) ==
   S.within(ok,S.set_row(xs,i,0n,word(e,cell(xs,i),v))) : S.Value}:
  match e ok:
    case Mark{} True{}: {==}
    case Mark{} False{}: {==}
    case Clear{} True{}: {==}
    case Clear{} False{}: {==}

def twice(ok: Bool, v: S.Value) -> {S.within(ok,v) == S.within(ok,S.within(ok,v)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def stored(+e: Edit, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.table(edited(e,xs,i,v))) == edit(e,S.table(xs),i,v) : S.Value}:
  +ok = Nat.is_lt(i,S.rows(xs))
  +new = word(e,cell(xs,i),v)
  Equal.trans(S.Value,S.within(ok,S.table(edited(e,xs,i,v))),S.within(ok,S.set_row(xs,i,0n,new)),edit(e,S.table(xs),i,v),
    (%Equal.sym(S.Value,S.set_row(xs,i,0n,new),S.within(ok,S.table(edited(e,xs,i,v))),L.edit(xs,i,0n,new)) :
      {S.within(ok,S.table(edited(e,xs,i,v))) == S.within(ok,_) : S.Value}
     twice(ok,S.table(edited(e,xs,i,v)))),
    Equal.sym(S.Value,edit(e,S.table(xs),i,v),S.within(ok,S.set_row(xs,i,0n,new)),once(e,xs,i,v,ok)))

# Both functions edit the word first. The second edit starts from the
# updated record, so it cannot restore the old word.
def marking(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, x: Nat, +y: Nat) -> S.Value:
  S.chain(S.update(edit(Mark{},S.table(xs),i,x),S.Good{owner(xs,ys)},0n),
    +r => S.update(edit(Mark{},S.member(r,1n),j,y),r,1n))

def zero(t: S.Value, i: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},read(t,i),S.word(0n))

def erasing(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, x: Nat, +y: Nat) -> S.Value:
  S.chain(S.update(edit(Clear{},S.table(xs),i,x),S.Good{owner(xs,ys)},0n),
    +r => S.choose(zero(S.member(r,0n),i),S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r))

def push(ok: Bool, +xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>) ->
  {S.within(ok,S.Good{owner(xs,zs)}) == S.update(S.within(ok,S.table(zs)),S.Good{owner(xs,ys)},1n) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def last(+e: Edit, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +y: Nat) ->
  {S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(xs,edited(e,ys,j,y))}) ==
   S.update(edit(e,S.table(ys),j,y),S.Good{owner(xs,ys)},1n) : S.Value}:
  %stored(e,ys,j,y) : {S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(xs,edited(e,ys,j,y))}) ==
    S.update(_,S.Good{owner(xs,ys)},1n) : S.Value}
  push(Nat.is_lt(j,S.rows(ys)),xs,ys,edited(e,ys,j,y))

def marks(+a: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +y: Nat) ->
  {S.within(a,S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(zs,edited(Mark{},ys,j,y))})) ==
   S.chain(S.update(S.within(a,S.table(zs)),S.Good{owner(xs,ys)},0n),
     +r => S.update(edit(Mark{},S.member(r,1n),j,y),r,1n)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: last(Mark{},zs,ys,j,y)

def marked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(j,S.rows(ys)),
     S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y))})) == marking(xs,ys,i,j,x,y) : S.Value}:
  +zs = edited(Mark{},xs,i,x)
  %stored(Mark{},xs,i,x) :
    {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(zs,edited(Mark{},ys,j,y))})) ==
     S.chain(S.update(_,S.Good{owner(xs,ys)},0n),+r => S.update(edit(Mark{},S.member(r,1n),j,y),r,1n)) : S.Value}
  marks(Nat.is_lt(i,S.rows(xs)),xs,zs,ys,j,y)

# Clear the summary bit only if no other bit survives in the word.
def cleared(+zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +y: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_eq(cell(zs,i),0n)),
    S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(zs,edited(Clear{},ys,j,y))}),S.Good{owner(zs,ys)})

def tested(+c: Bool, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +y: Nat) ->
  {S.within(c,cleared(zs,ys,i,j,y)) ==
   S.choose(S.binary(S.Eq{},S.Exact{},S.within(c,S.word(cell(zs,i))),S.word(0n)),
     S.update(edit(Clear{},S.table(ys),j,y),S.Good{owner(zs,ys)},1n),S.Good{owner(zs,ys)}) : S.Value}:
  match c:
    case False{}: {==}
    case True{}:
      %last(Clear{},zs,ys,j,y) : {cleared(zs,ys,i,j,y) ==
        S.choose(S.bit(Nat.is_eq(cell(zs,i),0n)),_,S.Good{owner(zs,ys)}) : S.Value}
      {==}

def erases(+a: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
           +i: Nat, +j: Nat, +y: Nat) ->
  {S.within(a,S.within(Nat.is_lt(i,S.rows(zs)),cleared(zs,ys,i,j,y))) ==
   S.chain(S.update(S.within(a,S.table(zs)),S.Good{owner(xs,ys)},0n),
     +r => S.choose(zero(S.member(r,0n),i),S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: tested(Nat.is_lt(i,S.rows(zs)),zs,ys,i,j,y)

def erased(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,S.rows(edited(Clear{},xs,i,x))),
     cleared(edited(Clear{},xs,i,x),ys,i,j,y))) == erasing(xs,ys,i,j,x,y) : S.Value}:
  +zs = edited(Clear{},xs,i,x)
  %stored(Clear{},xs,i,x) :
    {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,S.rows(zs)),cleared(zs,ys,i,j,y))) ==
     S.chain(S.update(_,S.Good{owner(xs,ys)},0n),
       +r => S.choose(zero(S.member(r,0n),i),S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r)) : S.Value}
  erases(Nat.is_lt(i,S.rows(xs)),xs,zs,ys,i,j,y)

# The compiled code tests a bound before it forms the row address.
def guard(+c: Cmp, v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(c)),S.Fault{},S.choose(S.bit(Cmp.is_lt(c)),v,S.Fault{}))

def gate(+c: Cmp, v: S.Value) -> {guard(c,v) == S.within(Cmp.is_lt(c),v) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def branch(+z: Bool, yes: S.Value, no: S.Value) ->
  {S.choose(S.bit(Bool.not(z)),no,yes) == S.choose(S.bit(z),yes,no) : S.Value}:
  match z:
    case True{}: {==}
    case False{}: {==}

def reread(+c: Bool, v: S.Value) -> {S.choose(S.bit(c),v,S.Fault{}) == S.within(c,v) : S.Value}:
  match c:
    case True{}: {==}
    case False{}: {==}

def mark_machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat) ->
  {guard(Nat.cmp(i,S.rows(xs)),guard(Nat.cmp(j,S.rows(ys)),
     S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y))})) == marking(xs,ys,i,j,x,y) : S.Value}:
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(j,S.rows(ys))
  +out : S.Value = S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y))}
  %marked(xs,ys,i,j,x,y) : {guard(a,guard(b,out)) == _ : S.Value}
  %gate(b,out) : {guard(a,guard(b,out)) == S.within(Cmp.is_lt(a),_) : S.Value}
  gate(a,guard(b,out))

def clear_machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat) ->
  {guard(Nat.cmp(i,S.rows(xs)),S.choose(S.bit(Nat.is_lt(i,S.rows(edited(Clear{},xs,i,x)))),
     S.choose(S.bit(Bool.not(Nat.is_eq(cell(edited(Clear{},xs,i,x),i),0n))),S.Good{owner(edited(Clear{},xs,i,x),ys)},
       guard(Nat.cmp(j,S.rows(ys)),S.Good{owner(edited(Clear{},xs,i,x),edited(Clear{},ys,j,y))})),S.Fault{})) ==
   erasing(xs,ys,i,j,x,y) : S.Value}:
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(j,S.rows(ys))
  +zs = edited(Clear{},xs,i,x)
  +c = Nat.is_lt(i,S.rows(zs))
  +z = Nat.is_eq(cell(zs,i),0n)
  +keep : S.Value = S.Good{owner(zs,ys)}
  +out : S.Value = S.Good{owner(zs,edited(Clear{},ys,j,y))}
  +inner = S.choose(S.bit(Bool.not(z)),keep,guard(b,out))
  %erased(xs,ys,i,j,x,y) : {guard(a,S.choose(S.bit(c),inner,S.Fault{})) == _ : S.Value}
  %gate(b,out) : {guard(a,S.choose(S.bit(c),inner,S.Fault{})) ==
    S.within(Cmp.is_lt(a),S.within(c,S.choose(S.bit(z),_,keep))) : S.Value}
  %branch(z,guard(b,out),keep) : {guard(a,S.choose(S.bit(c),inner,S.Fault{})) ==
    S.within(Cmp.is_lt(a),S.within(c,_)) : S.Value}
  %reread(c,inner) : {guard(a,S.choose(S.bit(c),inner,S.Fault{})) == S.within(Cmp.is_lt(a),_) : S.Value}
  gate(a,S.choose(S.bit(c),inner,S.Fault{}))

def Inside(+xs: List<&2,List<&2,Nat>>, i: Nat) -> Type:
  {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}

def mark_result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat,
                inside: Inside(xs,i) & Inside(ys,j)) ->
  {marking(xs,ys,i,j,x,y) == S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y))} : S.Value}:
  (a,b) = inside
  +out : S.Value = S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y))}
  %marked(xs,ys,i,j,x,y) : {_ == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},a) : {S.within(_,S.within(Nat.is_lt(j,S.rows(ys)),out)) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},b) : {S.within(_,out) == out : S.Value}
  {==}

# The final summary table depends on the word after its own update.
def summary(+zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +y: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,Nat.is_eq(cell(zs,i),0n),edited(Clear{},ys,j,y),ys)

def settle(+z: Bool, +zs: List<&2,List<&2,Nat>>, +ws: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(z),S.Good{owner(zs,ws)},S.Good{owner(zs,ys)}) ==
   S.Good{owner(zs,Bool.pick(List<&2,List<&2,Nat>>,z,ws,ys))} : S.Value}:
  match z:
    case True{}: {==}
    case False{}: {==}

def clear_result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat,
                 inside: Inside(xs,i) & Inside(ys,j)) ->
  {erasing(xs,ys,i,j,x,y) ==
   S.Good{owner(edited(Clear{},xs,i,x),summary(edited(Clear{},xs,i,x),ys,i,j,y))} : S.Value}:
  (a,b) = inside
  +zs = edited(Clear{},xs,i,x)
  +out : S.Value = S.Good{owner(zs,summary(zs,ys,i,j,y))}
  +new : S.Value = S.Good{owner(zs,edited(Clear{},ys,j,y))}
  %erased(xs,ys,i,j,x,y) : {_ == out : S.Value}
  %Equal.sym(Nat,S.rows(zs),S.rows(xs),M.length(xs,i,0n,word(Clear{},cell(xs,i),x))) :
    {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,_),cleared(zs,ys,i,j,y))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},a) : {S.within(_,S.within(_,cleared(zs,ys,i,j,y))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},b) :
    {S.choose(S.bit(Nat.is_eq(cell(zs,i),0n)),S.within(_,new),S.Good{owner(zs,ys)}) == out : S.Value}
  settle(Nat.is_eq(cell(zs,i),0n),zs,edited(Clear{},ys,j,y),ys)

def both(+a: Bool, +b: Bool, ok: {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  match a b:
    case True{} True{}: ({==},{==})
    case True{} False{}: Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool},T.yes(S.bit(False{}),ok))
    case False{} +b: Empty.absurd({False{} == True{} : Bool} & {b == True{} : Bool},T.yes(S.bit(False{}),ok))
