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
# rest holds its other observed fields, which these edits never reach.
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

def owner(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, rest: S.Atom) -> S.Atom:
  S.Field{0n,S.Table{xs},S.Field{1n,S.Table{ys},rest}}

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
def marking(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, x: Nat, +y: Nat, +rest: S.Atom) -> S.Value:
  S.chain(S.update(edit(Mark{},S.table(xs),i,x),S.Good{owner(xs,ys,rest)},0n),
    +r => S.update(edit(Mark{},S.member(r,1n),j,y),r,1n))

def zero(t: S.Value, i: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},read(t,i),S.word(0n))

def erasing(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, x: Nat, +y: Nat, +rest: S.Atom) -> S.Value:
  S.chain(S.update(edit(Clear{},S.table(xs),i,x),S.Good{owner(xs,ys,rest)},0n),
    +r => S.choose(zero(S.member(r,0n),i),S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r))

def push(ok: Bool, +xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +rest: S.Atom) ->
  {S.within(ok,S.Good{owner(xs,zs,rest)}) == S.update(S.within(ok,S.table(zs)),S.Good{owner(xs,ys,rest)},1n) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def last(+e: Edit, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(xs,edited(e,ys,j,y),rest)}) ==
   S.update(edit(e,S.table(ys),j,y),S.Good{owner(xs,ys,rest)},1n) : S.Value}:
  %stored(e,ys,j,y) : {S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(xs,edited(e,ys,j,y),rest)}) ==
    S.update(_,S.Good{owner(xs,ys,rest)},1n) : S.Value}
  push(Nat.is_lt(j,S.rows(ys)),xs,ys,edited(e,ys,j,y),rest)

def marks(+a: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(a,S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(zs,edited(Mark{},ys,j,y),rest)})) ==
   S.chain(S.update(S.within(a,S.table(zs)),S.Good{owner(xs,ys,rest)},0n),
     +r => S.update(edit(Mark{},S.member(r,1n),j,y),r,1n)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: last(Mark{},zs,ys,j,y,rest)

def marked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(j,S.rows(ys)),
     S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y),rest)})) == marking(xs,ys,i,j,x,y,rest) : S.Value}:
  +zs = edited(Mark{},xs,i,x)
  %stored(Mark{},xs,i,x) :
    {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(zs,edited(Mark{},ys,j,y),rest)})) ==
     S.chain(S.update(_,S.Good{owner(xs,ys,rest)},0n),+r => S.update(edit(Mark{},S.member(r,1n),j,y),r,1n)) : S.Value}
  marks(Nat.is_lt(i,S.rows(xs)),xs,zs,ys,j,y,rest)

# Clear the summary bit only if no other bit survives in the word.
def cleared(+zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +y: Nat, +rest: S.Atom) -> S.Value:
  S.choose(S.bit(Nat.is_eq(cell(zs,i),0n)),
    S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(zs,edited(Clear{},ys,j,y),rest)}),S.Good{owner(zs,ys,rest)})

def tested(+c: Bool, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(c,cleared(zs,ys,i,j,y,rest)) ==
   S.choose(S.binary(S.Eq{},S.Exact{},S.within(c,S.word(cell(zs,i))),S.word(0n)),
     S.update(edit(Clear{},S.table(ys),j,y),S.Good{owner(zs,ys,rest)},1n),S.Good{owner(zs,ys,rest)}) : S.Value}:
  match c:
    case False{}: {==}
    case True{}:
      %last(Clear{},zs,ys,j,y,rest) : {cleared(zs,ys,i,j,y,rest) ==
        S.choose(S.bit(Nat.is_eq(cell(zs,i),0n)),_,S.Good{owner(zs,ys,rest)}) : S.Value}
      {==}

def erases(+a: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
           +i: Nat, +j: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(a,S.within(Nat.is_lt(i,S.rows(zs)),cleared(zs,ys,i,j,y,rest))) ==
   S.chain(S.update(S.within(a,S.table(zs)),S.Good{owner(xs,ys,rest)},0n),
     +r => S.choose(zero(S.member(r,0n),i),S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: tested(Nat.is_lt(i,S.rows(zs)),zs,ys,i,j,y,rest)

def erased(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,S.rows(edited(Clear{},xs,i,x))),
     cleared(edited(Clear{},xs,i,x),ys,i,j,y,rest))) == erasing(xs,ys,i,j,x,y,rest) : S.Value}:
  +zs = edited(Clear{},xs,i,x)
  %stored(Clear{},xs,i,x) :
    {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,S.rows(zs)),cleared(zs,ys,i,j,y,rest))) ==
     S.chain(S.update(_,S.Good{owner(xs,ys,rest)},0n),
       +r => S.choose(zero(S.member(r,0n),i),S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r)) : S.Value}
  erases(Nat.is_lt(i,S.rows(xs)),xs,zs,ys,i,j,y,rest)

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

def mark_machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {guard(Nat.cmp(i,S.rows(xs)),guard(Nat.cmp(j,S.rows(ys)),
     S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y),rest)})) == marking(xs,ys,i,j,x,y,rest) : S.Value}:
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(j,S.rows(ys))
  +out : S.Value = S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y),rest)}
  %marked(xs,ys,i,j,x,y,rest) : {guard(a,guard(b,out)) == _ : S.Value}
  %gate(b,out) : {guard(a,guard(b,out)) == S.within(Cmp.is_lt(a),_) : S.Value}
  gate(a,guard(b,out))

def clear_machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {guard(Nat.cmp(i,S.rows(xs)),S.choose(S.bit(Nat.is_lt(i,S.rows(edited(Clear{},xs,i,x)))),
     S.choose(S.bit(Bool.not(Nat.is_eq(cell(edited(Clear{},xs,i,x),i),0n))),S.Good{owner(edited(Clear{},xs,i,x),ys,rest)},
       guard(Nat.cmp(j,S.rows(ys)),S.Good{owner(edited(Clear{},xs,i,x),edited(Clear{},ys,j,y),rest)})),S.Fault{})) ==
   erasing(xs,ys,i,j,x,y,rest) : S.Value}:
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(j,S.rows(ys))
  +zs = edited(Clear{},xs,i,x)
  +c = Nat.is_lt(i,S.rows(zs))
  +z = Nat.is_eq(cell(zs,i),0n)
  +keep : S.Value = S.Good{owner(zs,ys,rest)}
  +out : S.Value = S.Good{owner(zs,edited(Clear{},ys,j,y),rest)}
  +inner = S.choose(S.bit(Bool.not(z)),keep,guard(b,out))
  %erased(xs,ys,i,j,x,y,rest) : {guard(a,S.choose(S.bit(c),inner,S.Fault{})) == _ : S.Value}
  %gate(b,out) : {guard(a,S.choose(S.bit(c),inner,S.Fault{})) ==
    S.within(Cmp.is_lt(a),S.within(c,S.choose(S.bit(z),_,keep))) : S.Value}
  %branch(z,guard(b,out),keep) : {guard(a,S.choose(S.bit(c),inner,S.Fault{})) ==
    S.within(Cmp.is_lt(a),S.within(c,_)) : S.Value}
  %reread(c,inner) : {guard(a,S.choose(S.bit(c),inner,S.Fault{})) == S.within(Cmp.is_lt(a),_) : S.Value}
  gate(a,S.choose(S.bit(c),inner,S.Fault{}))

def Inside(+xs: List<&2,List<&2,Nat>>, i: Nat) -> Type:
  {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}

def mark_result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat,
                inside: Inside(xs,i) & Inside(ys,j), +rest: S.Atom) ->
  {marking(xs,ys,i,j,x,y,rest) == S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y),rest)} : S.Value}:
  (a,b) = inside
  +out : S.Value = S.Good{owner(edited(Mark{},xs,i,x),edited(Mark{},ys,j,y),rest)}
  %marked(xs,ys,i,j,x,y,rest) : {_ == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},a) : {S.within(_,S.within(Nat.is_lt(j,S.rows(ys)),out)) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},b) : {S.within(_,out) == out : S.Value}
  {==}

# The final summary table depends on the word after its own update.
def summary(+zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +y: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,Nat.is_eq(cell(zs,i),0n),edited(Clear{},ys,j,y),ys)

def settle(+z: Bool, +zs: List<&2,List<&2,Nat>>, +ws: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +rest: S.Atom) ->
  {S.choose(S.bit(z),S.Good{owner(zs,ws,rest)},S.Good{owner(zs,ys,rest)}) ==
   S.Good{owner(zs,Bool.pick(List<&2,List<&2,Nat>>,z,ws,ys),rest)} : S.Value}:
  match z:
    case True{}: {==}
    case False{}: {==}

def clear_result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat,
                 inside: Inside(xs,i) & Inside(ys,j), +rest: S.Atom) ->
  {erasing(xs,ys,i,j,x,y,rest) ==
   S.Good{owner(edited(Clear{},xs,i,x),summary(edited(Clear{},xs,i,x),ys,i,j,y),rest)} : S.Value}:
  (a,b) = inside
  +zs = edited(Clear{},xs,i,x)
  +out : S.Value = S.Good{owner(zs,summary(zs,ys,i,j,y),rest)}
  +new : S.Value = S.Good{owner(zs,edited(Clear{},ys,j,y),rest)}
  %erased(xs,ys,i,j,x,y,rest) : {_ == out : S.Value}
  %Equal.sym(Nat,S.rows(zs),S.rows(xs),M.length(xs,i,0n,word(Clear{},cell(xs,i),x))) :
    {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,_),cleared(zs,ys,i,j,y,rest))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},a) : {S.within(_,S.within(_,cleared(zs,ys,i,j,y,rest))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},b) :
    {S.choose(S.bit(Nat.is_eq(cell(zs,i),0n)),S.within(_,new),S.Good{owner(zs,ys,rest)}) == out : S.Value}
  settle(Nat.is_eq(cell(zs,i),0n),zs,edited(Clear{},ys,j,y),ys,rest)

def both(+a: Bool, +b: Bool, ok: {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  match a b:
    case True{} True{}: ({==},{==})
    case True{} False{}: Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool},T.yes(S.bit(False{}),ok))
    case False{} +b: Empty.absurd({False{} == True{} : Bool} & {b == True{} : Bool},T.yes(S.bit(False{}),ok))

# A row borrowed before the edits is a snapshot of a table they never write.
# Its flag can keep the summary bit after the last word bit is gone.
def held(+ks: List<&2,List<&2,Nat>>, +k: Nat) -> S.Value:
  S.within(Nat.is_lt(k,S.rows(ks)),S.Good{S.Row{S.row_at(ks,k)}})

def flagged(h: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.member(h,2n),S.word(0n))

def plain(+ks: List<&2,List<&2,Nat>>, +k: Nat) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ks,k),2n),0n)

def releasing(+h: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) -> S.Value:
  S.seq(h,S.chain(S.update(edit(Clear{},S.table(xs),i,x),S.Good{owner(xs,ys,rest)},0n),
    +r => S.choose(S.binary(S.And{},S.Exact{},zero(S.member(r,0n),i),S.invert(flagged(h))),
      S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r)))

def freed(z: Bool, g: Bool, yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(z),S.choose(S.bit(g),yes,no),no)

def joined(+z: Bool, +g: Bool, yes: S.Value, no: S.Value) ->
  {freed(z,g,yes,no) == S.choose(S.binary(S.And{},S.Exact{},S.bit(z),S.invert(S.bit(Bool.not(g)))),yes,no) : S.Value}:
  match z g:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def freeing(+g: Bool, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +y: Nat, +rest: S.Atom) -> S.Value:
  freed(Nat.is_eq(cell(zs,i),0n),g,
    S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(zs,edited(Clear{},ys,j,y),rest)}),S.Good{owner(zs,ys,rest)})

def checked(+c: Bool, +g: Bool, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(c,freeing(g,zs,ys,i,j,y,rest)) ==
   S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.within(c,S.word(cell(zs,i))),S.word(0n)),S.invert(S.bit(Bool.not(g)))),
     S.update(edit(Clear{},S.table(ys),j,y),S.Good{owner(zs,ys,rest)},1n),S.Good{owner(zs,ys,rest)}) : S.Value}:
  match c:
    case False{}: {==}
    case True{}:
      +z = Nat.is_eq(cell(zs,i),0n)
      +keep : S.Value = S.Good{owner(zs,ys,rest)}
      %last(Clear{},zs,ys,j,y,rest) : {freeing(g,zs,ys,i,j,y,rest) ==
        S.choose(S.binary(S.And{},S.Exact{},S.bit(z),S.invert(S.bit(Bool.not(g)))),_,keep) : S.Value}
      joined(z,g,S.within(Nat.is_lt(j,S.rows(ys)),S.Good{owner(zs,edited(Clear{},ys,j,y),rest)}),keep)

def frees(+a: Bool, +g: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +i: Nat, +j: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(a,S.within(Nat.is_lt(i,S.rows(zs)),freeing(g,zs,ys,i,j,y,rest))) ==
   S.chain(S.update(S.within(a,S.table(zs)),S.Good{owner(xs,ys,rest)},0n),
     +r => S.choose(S.binary(S.And{},S.Exact{},zero(S.member(r,0n),i),S.invert(S.bit(Bool.not(g)))),
       S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: checked(Nat.is_lt(i,S.rows(zs)),g,zs,ys,i,j,y,rest)

def carried(+ok: Bool, +row: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(ok,S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,S.rows(edited(Clear{},xs,i,x))),
     freeing(Nat.is_eq(S.cell(row,2n),0n),edited(Clear{},xs,i,x),ys,i,j,y,rest)))) ==
   releasing(S.within(ok,S.Good{S.Row{row}}),xs,ys,i,j,x,y,rest) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}:
      +zs = edited(Clear{},xs,i,x)
      +g = Nat.is_eq(S.cell(row,2n),0n)
      %stored(Clear{},xs,i,x) :
        {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,S.rows(zs)),freeing(g,zs,ys,i,j,y,rest))) ==
         S.chain(S.update(_,S.Good{owner(xs,ys,rest)},0n),
           +r => S.choose(S.binary(S.And{},S.Exact{},zero(S.member(r,0n),i),S.invert(S.bit(Bool.not(g)))),
             S.update(edit(Clear{},S.member(r,1n),j,y),r,1n),r)) : S.Value}
      frees(Nat.is_lt(i,S.rows(xs)),g,xs,zs,ys,i,j,y,rest)

def released(+ks: List<&2,List<&2,Nat>>, +k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {S.within(Nat.is_lt(k,S.rows(ks)),S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,S.rows(edited(Clear{},xs,i,x))),
     freeing(plain(ks,k),edited(Clear{},xs,i,x),ys,i,j,y,rest)))) ==
   releasing(held(ks,k),xs,ys,i,j,x,y,rest) : S.Value}:
  carried(Nat.is_lt(k,S.rows(ks)),S.row_at(ks,k),xs,ys,i,j,x,y,rest)

# The code leaves the block early on a surviving bit, then on the flag.
def leave(+z: Bool, +g: Bool, yes: S.Value, no: S.Value) ->
  {S.choose(S.bit(Bool.not(z)),no,S.choose(S.bit(Bool.not(g)),no,yes)) == freed(z,g,yes,no) : S.Value}:
  match z g:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def release_machine(+ks: List<&2,List<&2,Nat>>, +k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {guard(Nat.cmp(k,S.rows(ks)),guard(Nat.cmp(i,S.rows(xs)),guard(Nat.cmp(i,S.rows(edited(Clear{},xs,i,x))),
     S.choose(S.bit(Bool.not(Nat.is_eq(cell(edited(Clear{},xs,i,x),i),0n))),S.Good{owner(edited(Clear{},xs,i,x),ys,rest)},
       S.choose(S.bit(Bool.not(plain(ks,k))),S.Good{owner(edited(Clear{},xs,i,x),ys,rest)},
         guard(Nat.cmp(j,S.rows(ys)),S.Good{owner(edited(Clear{},xs,i,x),edited(Clear{},ys,j,y),rest)})))))) ==
   releasing(held(ks,k),xs,ys,i,j,x,y,rest) : S.Value}:
  +d = Nat.cmp(k,S.rows(ks))
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(j,S.rows(ys))
  +zs = edited(Clear{},xs,i,x)
  +c = Nat.cmp(i,S.rows(zs))
  +z = Nat.is_eq(cell(zs,i),0n)
  +g = plain(ks,k)
  +keep : S.Value = S.Good{owner(zs,ys,rest)}
  +out : S.Value = S.Good{owner(zs,edited(Clear{},ys,j,y),rest)}
  +inner = S.choose(S.bit(Bool.not(z)),keep,S.choose(S.bit(Bool.not(g)),keep,guard(b,out)))
  +whole = guard(d,guard(a,guard(c,inner)))
  %released(ks,k,xs,ys,i,j,x,y,rest) : {whole == _ : S.Value}
  %gate(b,out) : {whole == S.within(Cmp.is_lt(d),S.within(Cmp.is_lt(a),S.within(Cmp.is_lt(c),freed(z,g,_,keep)))) : S.Value}
  %leave(z,g,guard(b,out),keep) : {whole == S.within(Cmp.is_lt(d),S.within(Cmp.is_lt(a),S.within(Cmp.is_lt(c),_))) : S.Value}
  %gate(c,inner) : {whole == S.within(Cmp.is_lt(d),S.within(Cmp.is_lt(a),_)) : S.Value}
  %gate(a,guard(c,inner)) : {whole == S.within(Cmp.is_lt(d),_) : S.Value}
  gate(d,guard(a,guard(c,inner)))

# Clear the summary only for an empty word whose key is not global.
def kept(z: Bool, g: Bool, ws: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,z,Bool.pick(List<&2,List<&2,Nat>>,g,ws,ys),ys)

def resolve(+z: Bool, +g: Bool, +zs: List<&2,List<&2,Nat>>, +ws: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +rest: S.Atom) ->
  {freed(z,g,S.Good{owner(zs,ws,rest)},S.Good{owner(zs,ys,rest)}) == S.Good{owner(zs,kept(z,g,ws,ys),rest)} : S.Value}:
  match z g:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def release_result(+ks: List<&2,List<&2,Nat>>, +k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat,
                   inside: Inside(ks,k) & (Inside(xs,i) & Inside(ys,j)), +rest: S.Atom) ->
  {releasing(held(ks,k),xs,ys,i,j,x,y,rest) ==
   S.Good{owner(edited(Clear{},xs,i,x),
     kept(Nat.is_eq(cell(edited(Clear{},xs,i,x),i),0n),plain(ks,k),edited(Clear{},ys,j,y),ys),rest)} : S.Value}:
  (h,(a,b)) = inside
  +zs = edited(Clear{},xs,i,x)
  +z = Nat.is_eq(cell(zs,i),0n)
  +g = plain(ks,k)
  +ws = edited(Clear{},ys,j,y)
  +out : S.Value = S.Good{owner(zs,kept(z,g,ws,ys),rest)}
  +done = freeing(g,zs,ys,i,j,y,rest)
  %released(ks,k,xs,ys,i,j,x,y,rest) : {_ == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(ks)),True{},h) :
    {S.within(_,S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,S.rows(zs)),done))) == out : S.Value}
  %Equal.sym(Nat,S.rows(zs),S.rows(xs),M.length(xs,i,0n,word(Clear{},cell(xs,i),x))) :
    {S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(i,_),done)) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},a) : {S.within(_,S.within(_,done)) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},b) :
    {freed(z,g,S.within(_,S.Good{owner(zs,ws,rest)}),S.Good{owner(zs,ys,rest)}) == out : S.Value}
  resolve(z,g,zs,ws,ys,rest)
