import Base
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TextCopy.bend as X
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

def answer(token: Nat, a: S.Atom, b: S.Atom, c: S.Atom) -> S.Atom:
  +xs = S.joined(Nil{},S.concat(S.concat(X.fragment(a),X.fragment(b)),X.fragment(c)))
  S.Pair{S.Pair{S.Word{token},S.View{0n,S.count(xs),xs}},S.Bit{True{}}}

def sent(+token: Nat, +a: S.Atom, +b: S.Atom, +c: S.Atom,
         x: X.Copied(a), z: X.Copied(c)) ->
  {L.report(token,S.part(S.Good{a}),X.saved(b),S.part(S.Good{c})) == S.Good{answer(token,a,b,c)} : S.Value}:
  +v : S.Value = S.Good{answer(token,a,b,c)}
  %Equal.sym(S.Value,S.part(S.Good{a}),X.saved(a),x) :
    {L.report(token,_,X.saved(b),S.part(S.Good{c})) == v : S.Value}
  %Equal.sym(S.Value,S.part(S.Good{c}),X.saved(c),z) :
    {L.report(token,X.saved(a),X.saved(b),_) == v : S.Value}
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
  (out, %Equal.sym(S.Value,Model.run(data,rows,token,left,i,right),L.message(token,left,T.expected(data,rows,i),right),
          L.text(data,rows,token,left,i,right)) : {_ == S.Good{out} : S.Value}
        %Equal.sym(S.Value,S.part(T.expected(data,rows,i)),X.saved(v),X.checked(data,rows,i,yes)) :
          {L.report(token,S.part(S.view(left)),_,S.part(S.view(right))) == S.Good{out} : S.Value}
        sent(token,a,v,c,X.whole(left),X.whole(right)))

def Safety.satisfiable():
  ([111n,107n],[[0n,1n,2n]],7n,[96n],0n,[96n],{==})
