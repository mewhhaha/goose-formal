import Base
import ./ListLinks.bend as L
import ./MemoRows.bend as M
import ./Query.bend as Q
import ./Sequence.bend as E
import ./Semantics.bend as S
import ./Token.bend as T

def bound(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  T.enabled(True{},b,T.yes(S.bit(b),ok))

# Rows may omit zero-valued suffixes. A store can materialize those
# zeros but reading the changed column always yields the supplied word.
def at_cell(k: Nat, row: List<&2,Nat>, +v: Nat) ->
  {S.cell(S.set_cell(row,k,v),k) == v : Nat}:
  match k row:
    case 0n Nil{}: {==}
    case 0n h <> t: {==}
    case 1n+n Nil{}: at_cell(n,Nil{},v)
    case 1n+n h <> t: at_cell(n,t,v)

def active(+b: Bool, ok: {b == True{} : Bool}) -> T.Active(S.bit(b)):
  %Equal.sym(Bool,b,True{},ok) : T.Active(S.bit(_)) Unit{}

def read(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
         ok: T.Active(S.bit(Nat.is_lt(i,S.rows(xs))))) ->
  {S.cell(S.row_at(S.replaced(xs,i,k,v),i),k) == v : Nat}:
  match xs i:
    case Nil{} 0n: match ok:
    case Nil{} 1n+n: match ok:
    case h <> t 0n: at_cell(k,h,v)
    case h <> t 1n+n: read(t,n,k,v,ok)

def length(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
           ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {Nat.is_lt(i,S.rows(S.replaced(xs,i,k,v))) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(S.replaced(xs,i,k,v)),S.rows(xs),M.length(xs,i,k,v)) : {Nat.is_lt(i,_) == True{} : Bool}
  ok

def owner(key: Nat, xs: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{key,S.Table{xs},S.EmptyRecord{}}

def pair(key: Nat, xs: List<&2,List<&2,Nat>>, v: Nat) -> S.Atom:
  S.Pair{S.Word{v},owner(key,xs)}

def change(+key: Nat, +xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Nat) -> S.Value:
  S.update(S.set_row(xs,i,k,v),S.Good{owner(key,xs)},key)

def at_table(+key: Nat, +xs: List<&2,List<&2,Nat>>) ->
  {S.member(S.Good{owner(key,xs)},key) == S.table(xs) : S.Value}:
  %Equal.sym(Bool,Nat.is_eq(key,key),True{},E.reflexive(key)) :
    {S.choose(S.bit(_),S.table(xs),S.Fault{}) == S.table(xs) : S.Value}
  {==}

def replace(+key: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  {S.update(S.table(ys),S.Good{owner(key,xs)},key) == S.Good{owner(key,ys)} : S.Value}:
  %Equal.sym(Bool,Nat.is_eq(key,key),True{},E.reflexive(key)) :
    {S.choose(S.bit(_),S.Good{owner(key,ys)},S.Fault{}) == S.Good{owner(key,ys)} : S.Value}
  {==}

def write(+key: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
          ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {change(key,xs,i,k,v) == S.Good{owner(key,S.replaced(xs,i,k,v))} : S.Value}:
  %replace(key,xs,S.replaced(xs,i,k,v)) : {change(key,xs,i,k,v) == _ : S.Value}
  %L.allowed(xs,i,k,v,ok) :
    {change(key,xs,i,k,v) == S.update(_,S.Good{owner(key,xs)},key) : S.Value}
  {==}

def within(+key: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +order: Cmp) ->
  {S.put(key,Q.load(1n,order,S.table(ys)),S.blank()) ==
    S.update(S.within(Cmp.is_lt(order),S.table(ys)),S.Good{owner(key,xs)},key) : S.Value}:
  match order:
    case LT{}:
      Equal.sym(S.Value,S.update(S.table(ys),S.Good{owner(key,xs)},key),S.Good{owner(key,ys)},replace(key,xs,ys))
    case EQ{}: {==}
    case GT{}: {==}

def store(+key: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat) ->
  {S.put(key,Q.load(1n,Nat.cmp(i,S.rows(xs)),S.table(S.replaced(xs,i,k,v))),S.blank()) ==
    change(key,xs,i,k,v) : S.Value}:
  +ys = S.replaced(xs,i,k,v)
  %Equal.sym(S.Value,S.set_row(xs,i,k,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(ys)),L.edit(xs,i,k,v)) :
    {S.put(key,Q.load(1n,Nat.cmp(i,S.rows(xs)),S.table(ys)),S.blank()) ==
      S.update(_,S.Good{owner(key,xs)},key) : S.Value}
  within(key,xs,ys,Nat.cmp(i,S.rows(xs)))

def reading(+key: Nat, i: Nat, k: Nat, +p: S.Value) -> S.Value:
  x = S.apply(~S.column,S.member(p,key),S.apply(~S.pair,S.word(i),S.word(k)))
  S.apply(~S.pair,x,p)

def again(+key: Nat, i: Nat, k: Nat, owner: S.Value) -> S.Value:
  S.chain(owner,+p => reading(key,i,k,p))

def reread(+key: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
           +ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {again(key,i,k,change(key,xs,i,k,v)) == S.Good{pair(key,S.replaced(xs,i,k,v),v)} : S.Value}:
  +ys = S.replaced(xs,i,k,v)
  +out : S.Value = S.Good{pair(key,ys,v)}
  %Equal.sym(S.Value,change(key,xs,i,k,v),S.Good{owner(key,ys)},write(key,xs,i,k,v,ok)) :
    {again(key,i,k,_) == out : S.Value}
  %Equal.sym(S.Value,S.member(S.Good{owner(key,ys)},key),S.table(ys),at_table(key,ys)) :
    {S.apply(~S.pair,S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(k))),S.Good{owner(key,ys)}) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},length(xs,i,k,v,ok)) :
    {S.apply(~S.pair,S.within(_,S.word(S.cell(S.row_at(ys,i),k))),S.Good{owner(key,ys)}) == out : S.Value}
  %read(xs,i,k,v,active(Nat.is_lt(i,S.rows(xs)),ok)) : {S.Good{pair(key,ys,S.cell(S.row_at(ys,i),k))} == S.Good{pair(key,ys,_)} : S.Value}
  {==}

def output(+key: Nat, +ys: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> S.Value:
  S.Good{pair(key,ys,S.cell(S.row_at(ys,i),k))}

def verified_read(+key: Nat, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat,
                  ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {reading(key,i,k,S.Good{owner(key,ys)}) == output(key,ys,i,k) : S.Value}:
  +p : S.Value = S.Good{owner(key,ys)}
  %Equal.sym(S.Value,S.member(p,key),S.table(ys),at_table(key,ys)) :
    {S.apply(~S.pair,S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(k))),p) == output(key,ys,i,k) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},ok) :
    {S.apply(~S.pair,S.within(_,S.word(S.cell(S.row_at(ys,i),k))),p) == output(key,ys,i,k) : S.Value}
  {==}

def twice(+order: Cmp, +key: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat,
          ok: {Nat.is_lt(i,S.rows(ys)) == Cmp.is_lt(order) : Bool}) ->
  {Q.load(1n,order,Q.load(1n,order,output(key,ys,i,k))) ==
    again(key,i,k,S.update(S.within(Cmp.is_lt(order),S.table(ys)),S.Good{owner(key,xs)},key)) : S.Value}:
  match order:
    case EQ{}: {==}
    case GT{}: {==}
    case LT{}:
      %Equal.sym(S.Value,S.update(S.table(ys),S.Good{owner(key,xs)},key),S.Good{owner(key,ys)},replace(key,xs,ys)) :
        {output(key,ys,i,k) == again(key,i,k,_) : S.Value}
      Equal.sym(S.Value,reading(key,i,k,S.Good{owner(key,ys)}),output(key,ys,i,k),verified_read(key,ys,i,k,ok))

def read_back(+key: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat) ->
  {Q.load(1n,Nat.cmp(i,S.rows(xs)),Q.load(1n,Nat.cmp(i,S.rows(xs)),output(key,S.replaced(xs,i,k,v),i,k))) ==
    again(key,i,k,change(key,xs,i,k,v)) : S.Value}:
  +ys = S.replaced(xs,i,k,v)
  +o = Nat.cmp(i,S.rows(xs))
  %Equal.sym(S.Value,S.set_row(xs,i,k,v),S.within(Cmp.is_lt(o),S.table(ys)),L.edit(xs,i,k,v)) :
    {Q.load(1n,o,Q.load(1n,o,output(key,ys,i,k))) == again(key,i,k,S.update(_,S.Good{owner(key,xs)},key)) : S.Value}
  twice(o,key,xs,ys,i,k,
    %M.length(xs,i,k,v) : {Nat.is_lt(i,S.rows(ys)) == Nat.is_lt(i,_) : Bool}
    {==})

# A live reference retains the index. A by-value copy retains the
# row. Both have an eager bounds check at the binding site.
def before(live: Bool, valid: Bool, xs: List<&2,List<&2,Nat>>, +i: Nat, k: Nat, post: S.Value) -> S.Value:
  match live:
    case True{}:
      item = S.within(valid,S.Good{S.Row{S.row_at(xs,i)}})
      +at = S.second(S.apply(~S.pair,item,S.word(i)))
      S.seq(at,S.chain(post,+p => S.apply(~S.pair,
        S.apply(~S.column,S.member(p,0n),S.apply(~S.pair,at,S.word(k))),p)))
    case False{}:
      +item = S.within(valid,S.Good{S.Row{S.row_at(xs,i)}})
      S.seq(item,S.chain(post,+p => S.apply(~S.pair,S.member(item,k),p)))

def result(live: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat) -> S.Atom:
  pair(0n,S.replaced(xs,i,k,v),Bool.pick(Nat,live,v,S.cell(S.row_at(xs,i),k)))

def returned(+live: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
             +ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {before(live,True{},xs,i,k,change(0n,xs,i,k,v)) == S.Good{result(live,xs,i,k,v)} : S.Value}:
  match live:
    case True{}: reread(0n,xs,i,k,v,ok)
    case False{}:
      %Equal.sym(S.Value,change(0n,xs,i,k,v),S.Good{owner(0n,S.replaced(xs,i,k,v))},write(0n,xs,i,k,v,ok)) :
        {before(False{},True{},xs,i,k,_) == S.Good{result(False{},xs,i,k,v)} : S.Value}
      {==}

def post(+live: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
         +ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {before(live,Nat.is_lt(i,S.rows(xs)),xs,i,k,change(0n,xs,i,k,v)) == S.Good{result(live,xs,i,k,v)} : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},ok) :
    {before(live,_,xs,i,k,change(0n,xs,i,k,v)) == S.Good{result(live,xs,i,k,v)} : S.Value}
  returned(live,xs,i,k,v,ok)

def after(live: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, v: Nat) -> S.Value:
  +ys = S.replaced(xs,i,k,v)
  S.Good{pair(0n,ys,S.cell(S.row_at(Bool.pick(List<&2,List<&2,Nat>>,live,ys,xs),i),k))}

def matches(+live: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
            ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {after(live,xs,i,k,v) == S.Good{result(live,xs,i,k,v)} : S.Value}:
  match live:
    case False{}: {==}
    case True{}:
      %read(xs,i,k,v,active(Nat.is_lt(i,S.rows(xs)),ok)) :
        {after(True{},xs,i,k,v) == S.Good{pair(0n,S.replaced(xs,i,k,v),_)} : S.Value}
      {==}

def copied(+order: Cmp, +live: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
           +ok: {Nat.is_lt(i,S.rows(xs)) == Cmp.is_lt(order) : Bool}) ->
  {Q.load(1n,order,Q.load(1n,order,after(live,xs,i,k,v))) ==
    before(live,Cmp.is_lt(order),xs,i,k,change(0n,xs,i,k,v)) : S.Value}:
  match order:
    case EQ{}:
      match live:
        case True{}: {==}
        case False{}: {==}
    case GT{}:
      match live:
        case True{}: {==}
        case False{}: {==}
    case LT{}:
      %Equal.sym(S.Value,after(live,xs,i,k,v),S.Good{result(live,xs,i,k,v)},matches(live,xs,i,k,v,ok)) :
        {_ == before(live,True{},xs,i,k,change(0n,xs,i,k,v)) : S.Value}
      Equal.sym(S.Value,before(live,True{},xs,i,k,change(0n,xs,i,k,v)),S.Good{result(live,xs,i,k,v)},
        returned(live,xs,i,k,v,ok))
