import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TextCopy.bend as X
import ./Token.bend as T

def source(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, nodes: List<&2,List<&2,Nat>>,
           inside: Bool, n: Nat) -> S.Value:
  p = S.put(0n,S.view(data),S.put(3n,S.table(rows),S.put(4n,S.table(nodes),S.blank())))
  S.part(Model.callee0(p,T.field(inside,n)))

def called(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>,
           +inside: Bool, +n: Nat) ->
  {source(data,rows,nodes,inside,n) == L.lookup(data,rows,inside,B.extend(31n,32n,n)) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +i = B.extend(31n,32n,n)
      %T.branches(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))),
        data,S.row_at(rows,i),Nat.is_lt(i,S.rows(rows))) :
        {source(data,rows,nodes,True{},n) == S.part(_) : S.Value}
      {==}

def wide(+inside: Bool, +n: Nat) ->
  {T.field(inside,n) == S.within(inside,S.word(B.extend(31n,32n,n))) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def L.text(data,rows,nodes,i,j,reason):
  +data = data
  +rows = rows
  +nodes = nodes
  +i = i
  +j = j
  +inside = Nat.is_lt(i,S.rows(nodes))
  +found = Nat.is_lt(j,S.rows(nodes))
  +extra = Cmp.is_ge(Z.compare(j,0n))
  +n = S.cell(S.row_at(nodes,i),3n)
  +p = S.cell(S.row_at(nodes,j),3n)
  +token = B.extend(31n,32n,n)
  +param = B.extend(31n,32n,p)
  +reason = reason
  +out = L.message(data,rows,inside,token,extra,found,param,reason)
  +last = S.part(S.view(reason))
  +second = source(data,rows,nodes,found,p)
  %Equal.sym(S.Value,T.field(inside,n),S.within(inside,S.word(token)),wide(inside,n)) :
    {L.report(_,source(data,rows,nodes,inside,n),extra,second,last) == out : S.Value}
  %Equal.sym(S.Value,source(data,rows,nodes,inside,n),L.lookup(data,rows,inside,token),called(data,rows,nodes,inside,n)) :
    {L.report(S.within(inside,S.word(token)),_,extra,second,last) == out : S.Value}
  %Equal.sym(S.Value,second,L.lookup(data,rows,found,param),called(data,rows,nodes,found,p)) :
    {L.report(S.within(inside,S.word(token)),L.lookup(data,rows,inside,token),extra,_,last) == out : S.Value}
  {==}

def Holds(v: S.Value) -> Type:
  {v == S.bit(True{}) : S.Value}

def Yes(b: Bool) -> Type:
  {b == True{} : Bool}

def Total(v: S.Value) -> Type:
  &answer:S.Atom -> {v == S.Good{answer} : S.Value}

def both(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

# Keep the rest of the caller's condition when taking a token lookup.
def ordered(+a: Bool, +b: Bool, +rest: S.Value, ok: Holds(both(both(S.bit(a),S.bit(b)),rest))) ->
  Yes(Bool.and(a,b)) & Holds(rest):
  match a b:
    case True{} True{}: ({==},ok)
    case True{} False{}: Empty.absurd(Yes(False{}) & Holds(rest),T.yes(S.bit(False{}),ok))
    case False{} _: Empty.absurd(Yes(False{}) & Holds(rest),T.yes(S.bit(False{}),ok))

def safe(+neg: Bool, +past: Bool, +inside: Bool, +row: List<&2,Nat>, +size: Nat, +rest: S.Value,
         ok: Holds(both(T.contract(neg,past,inside,row,size),rest))) ->
  Yes(Bool.or(Bool.or(neg,past),Bool.and(inside,T.fits(row,size)))) & Holds(rest):
  match neg past inside:
    case True{} _ _: ({==},ok)
    case False{} True{} _: ({==},ok)
    case False{} False{} False{}: Empty.absurd(Yes(False{}) & Holds(rest),T.yes(S.Fault{},ok))
    case False{} False{} True{}: ordered(Nat.is_le(T.start(row),T.stop(row)),Nat.is_le(T.stop(row),size),rest,ok)

def cell(rows: List<&2,List<&2,Nat>>, index: S.Value, col: Nat) -> S.Value:
  S.widen32(S.apply(~S.column,S.table(rows),S.apply(~S.pair,index,S.word(col))))

def check(+rows: List<&2,List<&2,Nat>>, size: Nat, +inside: Bool, n: Nat) -> S.Value:
  +i = T.field(inside,n)
  neg = S.binary(S.SignedLt{},S.Exact{},i,S.word(0n))
  past = S.binary(S.SignedGe{},S.Exact{},i,S.word(S.rows(rows)))
  +hi = cell(rows,i,2n)
  bounds = both(S.binary(S.Le{},S.Exact{},cell(rows,i,1n),hi),S.binary(S.Le{},S.Exact{},hi,S.word(size)))
  both(S.bit(inside),S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},neg,past),bounds))

def checked(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +inside: Bool, +n: Nat, +rest: S.Value,
            ok: Holds(both(check(rows,S.count(data),inside,n),rest))) ->
  Yes(inside) & (Yes(T.valid(data,rows,B.extend(31n,32n,n))) & Holds(rest)):
  match inside:
    case False{}: Empty.absurd(Yes(False{}) & (Yes(T.valid(data,rows,B.extend(31n,32n,n))) & Holds(rest)),T.yes(S.bit(False{}),ok))
    case True{}:
      +i = B.extend(31n,32n,n)
      ({==},safe(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))),Nat.is_lt(i,S.rows(rows)),
        S.row_at(rows,i),S.count(data),rest,ok))

def event(token: Nat, middle: List<&2,Nat>, reason: S.Atom) -> S.Atom:
  +xs = S.joined(Nil{},S.concat(S.concat(middle,L.separator()),X.fragment(reason)))
  S.Pair{S.Pair{S.Word{token},S.View{0n,S.count(xs),xs}},S.Bit{True{}}}

def with_parameter(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +inside: Bool, +n: Nat, +token: Nat,
                   +a: S.Atom, +reason: S.Atom, ok: Holds(check(rows,S.count(data),inside,n))) ->
  Total(L.report(S.word(token),X.saved(a),True{},L.lookup(data,rows,inside,B.extend(31n,32n,n)),X.saved(reason))):
  match inside:
    case False{}:
      Empty.absurd(Total(L.report(S.word(token),X.saved(a),True{},L.lookup(data,rows,False{},B.extend(31n,32n,n)),X.saved(reason))),
        T.yes(S.bit(False{}),ok))
    case True{}:
      +p = B.extend(31n,32n,n)
      +b = T.answer(data,rows,p)
      valid = T.safe(Cmp.is_lt(Z.compare(p,0n)),Cmp.is_ge(Z.compare(p,S.rows(rows))),Nat.is_lt(p,S.rows(rows)),
        S.row_at(rows,p),S.count(data),ok)
      first = S.concat(L.intro(),X.fragment(a))
      middle = S.concat(S.concat(first,L.parameter()),X.fragment(b))
      %Equal.sym(S.Value,S.part(T.expected(data,rows,p)),X.saved(b),X.checked(data,rows,p,valid)) :
        Total(L.report(S.word(token),X.saved(a),True{},_,X.saved(reason)))
      (event(token,middle,reason),{==})

def optional(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +extra: Bool, +inside: Bool, +n: Nat,
             +token: Nat, +a: S.Atom, +reason: S.Atom,
             ok: Holds(S.choose(S.bit(extra),check(rows,S.count(data),inside,n),S.bit(True{})))) ->
  Total(L.report(S.word(token),X.saved(a),extra,L.lookup(data,rows,inside,B.extend(31n,32n,n)),X.saved(reason))):
  match extra:
    case False{}: (event(token,S.concat(L.intro(),X.fragment(a)),reason),{==})
    case True{}: with_parameter(data,rows,inside,n,token,a,reason,ok)

def approved(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +inside: Bool, +token: Nat, +extra: Bool,
             +found: Bool, +p: Nat, +reason: List<&2,Nat>,
             allowed: Yes(inside) & (Yes(T.valid(data,rows,token)) &
               Holds(S.choose(S.bit(extra),check(rows,S.count(data),found,p),S.bit(True{}))))) ->
  Total(L.message(data,rows,inside,token,extra,found,B.extend(31n,32n,p),reason)):
  (exists,other) = allowed
  (valid,tail) = other
  +param = B.extend(31n,32n,p)
  +a = T.answer(data,rows,token)
  +b = L.lookup(data,rows,found,param)
  +c : S.Atom = S.View{0n,S.count(reason),reason}
  %Equal.sym(Bool,inside,True{},exists) : Total(L.message(data,rows,_,token,extra,found,param,reason))
  %Equal.sym(S.Value,S.part(T.expected(data,rows,token)),X.saved(a),X.checked(data,rows,token,valid)) :
    Total(L.report(S.word(token),_,extra,b,S.part(S.view(reason))))
  %Equal.sym(S.Value,S.part(S.view(reason)),X.saved(c),X.whole(reason)) :
    Total(L.report(S.word(token),X.saved(a),extra,b,_))
  optional(data,rows,extra,found,p,token,a,c,tail)

def Safety.total(data,rows,nodes,i,j,reason,ok):
  +data = data
  +rows = rows
  +nodes = nodes
  +i = i
  +j = j
  +reason = reason
  +inside = Nat.is_lt(i,S.rows(nodes))
  +found = Nat.is_lt(j,S.rows(nodes))
  +extra = Cmp.is_ge(Z.compare(j,0n))
  +n = S.cell(S.row_at(nodes,i),3n)
  +p = S.cell(S.row_at(nodes,j),3n)
  +token = B.extend(31n,32n,n)
  +param = B.extend(31n,32n,p)
  rest = S.choose(S.bit(extra),check(rows,S.count(data),found,p),S.bit(True{}))
  %Equal.sym(S.Value,Model.run(data,rows,nodes,i,j,reason),L.message(data,rows,inside,token,extra,found,param,reason),
    L.text(data,rows,nodes,i,j,reason)) : Total(_)
  approved(data,rows,inside,token,extra,found,p,reason,checked(data,rows,inside,n,rest,ok))

def Safety.satisfiable():
  ([65n],[[0n,0n,1n]],[[0n,0n,0n,0n]],0n,0n,[66n],{==})
