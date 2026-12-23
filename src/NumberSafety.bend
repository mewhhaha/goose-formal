import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./NumberList.bend as N
import ./Enlarge.bend as E
import ./NumberSource.bend as Source

# The entry condition in terms of the tests before the walk.
def path(+rows: List<&2,List<&2,Nat>>, +head: Nat) -> Bool:
  S.acyclic(1n+S.rows(rows),rows,6n,True{},S.Always{},Nil{},head)

def condition(+rows: List<&2,List<&2,Nat>>, +negative: Bool, +inside: Bool, +kind: Nat, +head: Nat) -> S.Value:
  S.choose(S.bit(negative),S.bit(True{}),S.choose(S.bit(Bool.not(inside)),S.bit(True{}),
    S.binary(S.Or{},S.Exact{},S.invert(S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(13n))),
      S.check_path(S.within(inside,S.word(head)),S.table(rows),6n,True{},S.Always{}))))

def bit_of(+x: S.Value) -> Bool:
  match x:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def truth(+a: Bool, same: {S.bit(a) == S.bit(True{}) : S.Value}) -> {a == True{} : Bool}:
  %same : {a == bit_of(_) : Bool}
    {==}

def contradicted(-a: Bool, bad: {True{} == False{} : Bool}) -> {a == True{} : Bool}:
  Empty.absurd({a == True{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},bad)))

def words(+known: Bool, +void: Bool, +tuple: Bool, +list: List<&2,List<&2,Nat>>, +id: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,known,
    Bool.pick(List<&2,List<&2,Nat>>,void,Nil{},Bool.pick(List<&2,List<&2,Nat>>,tuple,list,[[id]])),[[id]])

def one(+out: List<&2,List<&2,Nat>>, +x: Nat) -> {N.with(out,x) == S.join_rows(out,[[x]]) : List<&2,List<&2,Nat>>}:
  match out:
    case Nil{}: {==}
    case y <> +ys:
      %one(ys,x) : {y <> N.with(ys,x) == y <> _ : List<&2,List<&2,Nat>>}
        {==}

def scalar(+out: List<&2,List<&2,Nat>>, +id: Nat) -> {N.numbers(N.with(out,id)) == N.numbers(S.join_rows(out,[[id]])) : S.Value}:
  %one(out,id) : {N.numbers(N.with(out,id)) == N.numbers(_) : S.Value}
    {==}

def same(+out: List<&2,List<&2,Nat>>) -> {N.numbers(out) == N.numbers(S.join_rows(out,Nil{})) : S.Value}:
  %N.ended(out) : {N.numbers(out) == N.numbers(_) : S.Value}
    {==}

def Final(+negative: Bool, +past: Bool, +inside: Bool, +void: Bool, +tuple: Bool, +out: List<&2,List<&2,Nat>>, +id: Nat, +walk: S.Value, +list: List<&2,List<&2,Nat>>) -> Data:
  {Source.shape(negative,past,inside,void,tuple,N.numbers(out),walk,N.numbers(N.with(out,id))) ==
   N.numbers(S.join_rows(out,words(Bool.not(Bool.or(negative,past)),void,tuple,list,id))) : S.Value}

def cases(+negative: Bool, +past: Bool, +inside: Bool, +void: Bool, +tuple: Bool, +out: List<&2,List<&2,Nat>>, +id: Nat, +walk: S.Value, +list: List<&2,List<&2,Nat>>,
          here: {negative == False{} : Bool} -> {past == False{} : Bool} -> {inside == True{} : Bool},
          rest: {negative == False{} : Bool} -> {inside == True{} : Bool} -> {tuple == True{} : Bool} -> {walk == N.numbers(S.join_rows(out,list)) : S.Value}) ->
  Final(negative,past,inside,void,tuple,out,id,walk,list):
  match negative past inside void tuple:
    case True{} _ _ _ _: scalar(out,id)
    case False{} True{} _ _ _: scalar(out,id)
    case False{} False{} False{} _ _: N.impossible(S.Fault{},N.numbers(S.join_rows(out,words(True{},void,tuple,list,id))),here({==},{==}))
    case False{} False{} True{} True{} _: same(out)
    case False{} False{} True{} False{} False{}: scalar(out,id)
    case False{} False{} True{} False{} True{}: rest({==},{==},{==})

# A nonnegative id that passes the signed length test is within the rows.
def ordered(+order: Cmp, no: {Cmp.is_ge(order) == False{} : Bool}) -> {Cmp.is_lt(order) == True{} : Bool}:
  match order:
    case LT{}: {==}
    case EQ{}: contradicted(False{},no)
    case GT{}: contradicted(False{},no)

def bounded(+low: Bool, +high: Bool, +id: Nat, +size: Nat,
            a: {Cmp.is_lt(Z.order(low,False{},id,0n)) == False{} : Bool}, b: {Cmp.is_ge(Z.order(low,high,id,size)) == False{} : Bool}) ->
  {Cmp.is_lt(Nat.cmp(id,size)) == True{} : Bool}:
  match low high:
    case True{} _: contradicted(Cmp.is_lt(Nat.cmp(id,size)),a)
    case False{} True{}: contradicted(Cmp.is_lt(Nat.cmp(id,size)),b)
    case False{} False{}: ordered(Nat.cmp(id,size),b)

def simple(+negative: Bool, +inside: Bool, +tuple: Bool, +good: Bool) -> S.Value:
  S.choose(S.bit(negative),S.bit(True{}),S.choose(S.bit(Bool.not(inside)),S.bit(True{}),S.choose(S.bit(Bool.not(tuple)),S.bit(True{}),S.bit(good))))

def plain(+rows: List<&2,List<&2,Nat>>, +negative: Bool, +inside: Bool, +kind: Nat, +head: Nat) ->
  {condition(rows,negative,inside,kind,head) == simple(negative,inside,Nat.is_eq(kind,13n),path(rows,head)) : S.Value}:
  match negative inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: {==}

def needed(+negative: Bool, +inside: Bool, +tuple: Bool, +good: Bool, ok: {simple(negative,inside,tuple,good) == S.bit(True{}) : S.Value},
           a: {negative == False{} : Bool}, b: {inside == True{} : Bool}, c: {tuple == True{} : Bool}) -> {good == True{} : Bool}:
  match negative inside tuple:
    case True{} _ _: contradicted(good,a)
    case False{} False{} _: Empty.absurd({good == True{} : Bool},E.conflict(b))
    case False{} True{} False{}: Empty.absurd({good == True{} : Bool},E.conflict(c))
    case False{} True{} True{}: truth(good,ok)

def ready(+rows: List<&2,List<&2,Nat>>, +negative: Bool, +inside: Bool, +kind: Nat, +head: Nat,
          ok: {condition(rows,negative,inside,kind,head) == S.bit(True{}) : S.Value},
          a: {negative == False{} : Bool}, b: {inside == True{} : Bool}, c: {Nat.is_eq(kind,13n) == True{} : Bool}) ->
  {path(rows,head) == True{} : Bool}:
  needed(negative,inside,Nat.is_eq(kind,13n),path(rows,head),%plain(rows,negative,inside,kind,head) : {_ == S.bit(True{}) : S.Value} ok,a,b,c)

# The appended words on every input that the condition allows.
def words_of(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +id: Nat) -> List<&2,List<&2,Nat>>:
  +row = S.row_at(types,id)
  words(Bool.not(Bool.or(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))))),Nat.is_eq(S.cell(row,0n),1n),Nat.is_eq(S.cell(row,0n),13n),
    N.linked(1n+S.rows(rows),rows,10n,6n,S.cell(row,4n)),id)

def required(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  +row = S.row_at(types,id)
  condition(rows,Cmp.is_lt(Z.compare(id,0n)),Cmp.is_lt(Nat.cmp(id,S.rows(types))),S.cell(row,0n),S.cell(row,4n))

def appended(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat, +ok: {required(rows,types,id) == S.bit(True{}) : S.Value}) ->
  {Source.result(rows,types,out,id) == N.numbers(S.join_rows(out,words_of(rows,types,id))) : S.Value}:
  +row = S.row_at(types,id)
  +size = S.rows(types)
  +head = S.cell(row,4n)
  +fuel : Nat = 1n+S.rows(rows)
  cases(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,size)),Cmp.is_lt(Nat.cmp(id,size)),Nat.is_eq(S.cell(row,0n),1n),Nat.is_eq(S.cell(row,0n),13n),out,id,
    N.collect(fuel,rows,10n,6n,head,out),N.linked(fuel,rows,10n,6n,head),
    a => b => bounded(Z.high(63n,id),Z.high(63n,size),id,size,a,b),
    a => b => c => N.whole(fuel,rows,10n,6n,head,out,Nil{},ready(rows,Cmp.is_lt(Z.compare(id,0n)),Cmp.is_lt(Nat.cmp(id,size)),S.cell(row,0n),head,ok,a,b,c)))
