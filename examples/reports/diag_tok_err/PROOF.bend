import Base
import ./Bounds.bend as A
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def L.text(data,rows,token,left,i,right):
  +data = data
  +rows = rows
  +i = i
  +token = token
  +left = left
  +right = right
  %T.branches(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))),
    data,S.row_at(rows,i),Nat.is_lt(i,S.rows(rows))) :
    {Model.run(data,rows,token,left,i,right) == L.message(token,left,_,right) : S.Value}
  {==}

def own(n: Nat) -> A.Truth(Nat.is_le(n,n)):
  match n:
    case 0n: Unit{}
    case 1n+i: own(i)

def out_of_bounds(a: Bool, ok: A.Truth(Bool.and(a,False{}))) -> Empty:
  match a:
    case True{}: ok
    case False{}: ok

def bounds(lo: Nat, hi: Nat, end: Nat, ok: A.Truth(Bool.and(Nat.is_le(lo,hi),Nat.is_le(hi,end)))) ->
  A.Truth(Nat.is_le(Nat.add(lo,Nat.sub(hi,lo)),end)):
  match lo hi end:
    case 0n 0n _: ok
    case 0n 1n+h e: ok
    case 1n+l 0n _: match ok:
    case 1n+l 1n+h 0n: out_of_bounds(Nat.is_le(l,h),ok)
    case 1n+l 1n+h 1n+e: bounds(l,h,e,ok)

def fragment(v: S.Atom) -> List<&2,Nat>:
  match v:
    case S.View{off,n,data}: S.take_bytes(n,S.drop_bytes(off,data))
    case _: Nil{}

def saved(v: S.Atom) -> S.Value:
  S.Good{S.Buffer{Nil{},fragment(v)}}

def copy_if(ok: Bool, v: S.Value, yes: A.Truth(ok)) ->
  {S.within(ok,v) == v : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match yes:

def copy(+off: Nat,+n: Nat,+data: List<&2,Nat>,yes: A.Truth(Nat.is_le(Nat.add(off,n),S.count(data)))) ->
  {S.part(S.Good{S.View{off,n,data}}) == saved(S.View{off,n,data}) : S.Value}:
  copy_if(Nat.is_le(Nat.add(off,n),S.count(data)),saved(S.View{off,n,data}),yes)

def Copied(+v: S.Atom) -> Type:
  {S.part(S.Good{v}) == saved(v) : S.Value}

def permitted(+missing: Bool, inside: Bool, +data: List<&2,Nat>, +row: List<&2,Nat>,
              ok: A.Truth(Bool.or(missing,Bool.and(inside,T.fits(row,S.count(data)))))) ->
  Copied(Bool.pick(S.Atom,missing,S.View{0n,0n,Nil{}},T.span(data,row))):
  match missing inside:
    case True{} _: {==}
    case False{} True{}:
      copy(T.start(row),Nat.sub(T.stop(row),T.start(row)),data,bounds(T.start(row),T.stop(row),S.count(data),ok))
    case False{} False{}: match ok:

def answer(token: Nat, a: S.Atom, b: S.Atom, c: S.Atom) -> S.Atom:
  +xs = S.joined(Nil{},S.concat(S.concat(fragment(a),fragment(b)),fragment(c)))
  S.Pair{S.Pair{S.Word{token},S.View{0n,S.count(xs),xs}},S.Bit{True{}}}

def sent(+token: Nat, +a: S.Atom, +b: S.Atom, +c: S.Atom,
         x: Copied(a), y: Copied(b), z: Copied(c)) ->
  {L.report(token,S.part(S.Good{a}),S.part(S.Good{b}),S.part(S.Good{c})) == S.Good{answer(token,a,b,c)} : S.Value}:
  +v : S.Value = S.Good{answer(token,a,b,c)}
  %Equal.sym(S.Value,S.part(S.Good{a}),saved(a),x) :
    {L.report(token,_,S.part(S.Good{b}),S.part(S.Good{c})) == v : S.Value}
  %Equal.sym(S.Value,S.part(S.Good{b}),saved(b),y) :
    {L.report(token,saved(a),_,S.part(S.Good{c})) == v : S.Value}
  %Equal.sym(S.Value,S.part(S.Good{c}),saved(c),z) :
    {L.report(token,saved(a),saved(b),_) == v : S.Value}
  {==}

def Safety.total(data,rows,token,left,i,right,ok):
  +data = data
  +rows = rows
  +token = token
  +left = left
  +i = i
  +right = right
  +v = T.answer(data,rows,i)
  +a : S.Atom = S.View{0n,S.count(left),left}
  +c : S.Atom = S.View{0n,S.count(right),right}
  +out = answer(token,a,v,c)
  +yes = T.safe(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))),Nat.is_lt(i,S.rows(rows)),
    S.row_at(rows,i),S.count(data),ok)
  valid : A.Truth(T.valid(data,rows,i)) = %Equal.sym(Bool,T.valid(data,rows,i),True{},yes) : A.Truth(_) Unit{}
  good = permitted(T.missing(i,S.rows(rows)),Nat.is_lt(i,S.rows(rows)),data,S.row_at(rows,i),valid)
  (out, %Equal.sym(S.Value,Model.run(data,rows,token,left,i,right),L.message(token,left,T.expected(data,rows,i),right),
          L.text(data,rows,token,left,i,right)) : {_ == S.Good{out} : S.Value}
        %Equal.sym(Bool,T.valid(data,rows,i),True{},yes) :
          {L.message(token,left,S.within(_,S.Good{v}),right) == S.Good{out} : S.Value}
        sent(token,a,v,c,copy(0n,S.count(left),left,own(S.count(left))),good,copy(0n,S.count(right),right,own(S.count(right)))))

def Safety.satisfiable():
  ([111n,107n],[[0n,1n,2n]],7n,[96n],0n,[96n],{==})
