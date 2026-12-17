import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V

# The cursor and the program can have distinct token tables. The cursor
# supplies the kind. Byte boundaries always come from the program.
def read(+pos: S.Value, end: Nat, kinds: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},pos,S.word(end)),S.word(0n),
    S.apply(~S.column,S.table(kinds),S.apply(~S.pair,pos,S.word(7n))))

def safe(id: Nat, distance: Nat) -> Bool:
  S.safe(S.Plus{},63n,id,distance)

def offset(id: Nat, distance: Nat) -> Nat:
  S.sum(64n,id,distance)

def permitted(p: S.Policy, id: Nat, distance: Nat) -> Bool:
  match p:
    case S.Exact{}: safe(id,distance)
    case S.Modulo{m}: True{}

def look(p: S.Policy, +id: Nat, end: Nat, kinds: List<&2,List<&2,Nat>>, +distance: Nat) -> S.Value:
  read(S.checked(permitted(p,id,distance),offset(id,distance)),end,kinds)

def query(p: S.Policy, data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, +id: Nat, ys: List<&2,Nat>) -> S.Value:
  S.within(permitted(p,id,1n),X.same(data,rows,offset(id,1n),ys))

def both(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def checked(+lo: Bool, +hi: Bool, +b: S.Value,
            ok: {both(S.choose(S.bit(lo),S.bit(hi),S.bit(False{})),b) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(lo),S.bit(hi),S.bit(False{})) == S.bit(True{}) : S.Value}:
  match lo hi:
    case True{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))
    case False{} _:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))

def first(+neg: Bool, +past: Bool, +inside: Bool, +row: List<&2,Nat>, +size: Nat, +b: S.Value,
          ok: {both(T.contract(neg,past,inside,row,size),b) == S.bit(True{}) : S.Value}) ->
  {T.contract(neg,past,inside,row,size) == S.bit(True{}) : S.Value}:
  match neg past inside:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      checked(Nat.is_le(T.start(row),T.stop(row)),Nat.is_le(T.stop(row),size),b,ok)
    case False{} False{} False{}:
      Empty.absurd({S.Fault{} == S.bit(True{}) : S.Value},T.yes(S.Fault{},ok))

def right(+a: S.Value, +b: S.Value, yes: {a == S.bit(True{}) : S.Value}, ok: {both(a,b) == S.bit(True{}) : S.Value}) ->
  {b == S.bit(True{}) : S.Value}:
  %yes : {both(_,b) == S.bit(True{}) : S.Value}
  ok

def span(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  T.contract(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data))

def bounds(+valid: Bool, +idx: Nat, end: Nat, size: Nat) -> S.Value:
  +v = S.checked(valid,idx)
  both(S.bit(valid),S.binary(S.Or{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},v,S.word(end)),
    S.binary(S.Lt{},S.Exact{},v,S.word(size))))

def ahead(+id: Nat, end: Nat, kinds: List<&2,List<&2,Nat>>) -> S.Value:
  bounds(S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n),end,S.rows(kinds))

def selected(+hi: Bool, +inside: Bool, +v: Nat,
             ok: T.Active(S.choose(S.bit(hi),S.bit(True{}),S.bit(inside)))) ->
  {S.choose(S.bit(hi),S.word(0n),S.within(inside,S.word(v))) == S.word(Bool.pick(Nat,hi,0n,v)) : S.Value}:
  match hi inside:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      match ok:

def next(+i: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>) -> Nat:
  Bool.pick(Nat,Cmp.is_ge(Z.compare(i,end)),0n,S.cell(S.row_at(kinds,i),7n))

def load(+valid: Bool, +i: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>,
         ok: {bounds(valid,i,end,S.rows(kinds)) == S.bit(True{}) : S.Value}) ->
  {read(S.checked(valid,i),end,kinds) == S.word(next(i,end,kinds)) : S.Value}:
  match valid:
    case False{}:
      Empty.absurd({S.Fault{} == S.word(next(i,end,kinds)) : S.Value},T.yes(S.bit(False{}),ok))
    case True{}:
      selected(Cmp.is_ge(Z.compare(i,end)),Nat.is_lt(i,S.rows(kinds)),S.cell(S.row_at(kinds,i),7n),
        T.yes(bounds(True{},i,end,S.rows(kinds)),ok))

def reach(+id: Nat, end: Nat, kinds: List<&2,List<&2,Nat>>, +distance: Nat) -> S.Value:
  bounds(safe(id,distance),offset(id,distance),end,S.rows(kinds))

def valid(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
          ok: {span(data,rows,id) == S.bit(True{}) : S.Value}) ->
  {T.valid(data,rows,id) == True{} : Bool}:
  T.safe(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data),ok)

def permitted_sum(+ok: Bool, +idx: Nat, +end: Nat, +size: Nat, +b: S.Value,
                  yes: {both(bounds(ok,idx,end,size),b) == S.bit(True{}) : S.Value}) ->
  {ok == True{} : Bool}:
  match ok:
    case True{}: {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool},T.yes(S.bit(False{}),yes))

def exists(+past: Bool, +inside: Bool, +b: S.Value,
           ok: {both(S.choose(S.bit(past),S.bit(True{}),S.bit(inside)),b) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(past),S.bit(True{}),S.bit(inside)) == S.bit(True{}) : S.Value}:
  match past inside:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))

def limit(+ok: Bool, +idx: Nat, +end: Nat, +size: Nat, +b: S.Value,
          yes: {both(bounds(ok,idx,end,size),b) == S.bit(True{}) : S.Value}) ->
  {bounds(ok,idx,end,size) == S.bit(True{}) : S.Value}:
  match ok:
    case True{}: exists(Cmp.is_ge(Z.compare(idx,end)),Nat.is_lt(idx,size),b,yes)
    case False{}:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),yes))

def token(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +pos: S.Value) -> S.Value:
  +lo = S.widen32(S.apply(~S.column,S.table(rows),S.apply(~S.pair,pos,S.word(1n))))
  +hi = S.widen32(S.apply(~S.column,S.table(rows),S.apply(~S.pair,pos,S.word(2n))))
  S.binary(S.Or{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},pos,S.word(0n)),
      S.binary(S.SignedGe{},S.Exact{},pos,S.word(S.rows(rows)))),
    both(S.binary(S.Le{},S.Exact{},lo,hi),S.binary(S.Le{},S.Exact{},hi,S.word(S.count(data)))))

def later(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  token(data,rows,S.checked(safe(id,1n),offset(id,1n)))

def open(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, ok: {safe(id,1n) == True{} : Bool}) ->
  {later(data,rows,id) == span(data,rows,offset(id,1n)) : S.Value}:
  %Equal.sym(Bool,safe(id,1n),True{},ok) :
    {token(data,rows,S.checked(_,offset(id,1n))) == span(data,rows,offset(id,1n)) : S.Value}
  {==}

def word(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +ys: List<&2,Nat>,
         ok: {span(data,rows,id) == S.bit(True{}) : S.Value}) ->
  {X.same(data,rows,id,ys) == S.bit(V.same(X.selected(data,rows,id),V.whole(ys))) : S.Value}:
  +flag = S.bit(V.same(X.selected(data,rows,id),V.whole(ys)))
  %Equal.sym(Bool,T.valid(data,rows,id),True{},valid(data,rows,id,ok)) : {S.within(_,flag) == flag : S.Value}
  {==}

def name(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +ys: List<&2,Nat>,
         +safe1: {safe(id,1n) == True{} : Bool},
         ok: {later(data,rows,id) == S.bit(True{}) : S.Value}) ->
  {query(S.Exact{},data,rows,id,ys) == S.bit(V.same(X.selected(data,rows,offset(id,1n)),V.whole(ys))) : S.Value}:
  +i = offset(id,1n)
  +flag = S.bit(V.same(X.selected(data,rows,i),V.whole(ys)))
  %Equal.sym(Bool,safe(id,1n),True{},safe1) : {S.within(_,X.same(data,rows,i,ys)) == flag : S.Value}
  word(data,rows,i,ys,%open(data,rows,id,safe1) : {_ == S.bit(True{}) : S.Value} ok)
