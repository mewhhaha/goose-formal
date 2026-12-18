import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./NumericRange.bend as NR

def hit(+a: Bool,+i: Nat,+x: Nat,+rest: S.Value,ih: {rest == S.word(x) : S.Value}) ->
  {S.choose(S.bit(a),S.word(i),rest) == S.word(Bool.pick(Nat,a,i,x)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: ih

def four(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+i: Nat,+id: Nat) ->
  {S.choose(S.bit(a),S.word(i),S.choose(S.bit(b),S.word(1n+i),
   S.choose(S.bit(c),S.word(2n+i),S.choose(S.bit(d),S.word(3n+i),S.word(id))))) ==
   S.word(Bool.pick(Nat,a,i,Bool.pick(Nat,b,1n+i,Bool.pick(Nat,c,2n+i,Bool.pick(Nat,d,3n+i,id))))) : S.Value}:
  +x = S.choose(S.bit(d),S.word(3n+i),S.word(id))
  +y = S.choose(S.bit(c),S.word(2n+i),x)
  +s = Bool.pick(Nat,d,3n+i,id)
  +t = Bool.pick(Nat,c,2n+i,s)
  hit(a,i,Bool.pick(Nat,b,1n+i,t),S.choose(S.bit(b),S.word(1n+i),y),
    hit(b,1n+i,t,y,hit(c,2n+i,s,x,hit(d,3n+i,id,S.word(id),{==}))))

# Reaching this branch requires ty > 11 and an existing ty row.
# Both four-entry banks and the final loop test then fit.
def bank(+xs: List<&2,List<&2,Nat>>,+id: Nat,+w: Nat,+flag: Bool,fit: Z.Below(11n,S.rows(xs))) ->
  {NR.scan(1n+S.rows(xs),xs,id,w,Bool.pick(Nat,flag,6n,2n),Bool.pick(Nat,flag,6n,2n),S.Exact{}) ==
   S.word(NR.find(4n,xs,id,w,Bool.pick(Nat,flag,6n,2n))) : S.Value}:
  match xs:
    case Nil{}: match fit:
    case x0 <> Nil{}: match fit:
    case x0 <> x1 <> Nil{}: match fit:
    case x0 <> x1 <> x2 <> Nil{}: match fit:
    case x0 <> x1 <> x2 <> x3 <> Nil{}: match fit:
    case x0 <> x1 <> x2 <> x3 <> x4 <> Nil{}: match fit:
    case x0 <> x1 <> x2 <> x3 <> x4 <> x5 <> Nil{}: match fit:
    case x0 <> x1 <> x2 <> x3 <> x4 <> x5 <> x6 <> Nil{}: match fit:
    case x0 <> x1 <> x2 <> x3 <> x4 <> x5 <> x6 <> x7 <> Nil{}: match fit:
    case x0 <> x1 <> x2 <> x3 <> x4 <> x5 <> x6 <> x7 <> x8 <> Nil{}: match fit:
    case +a <> +b <> +c <> +d <> +e <> +f <> +g <> +h <> +j <> +k <> +t:
      match flag:
        case True{}:
          four(Nat.is_eq(S.cell(g,2n),w),Nat.is_eq(S.cell(h,2n),w),
            Nat.is_eq(S.cell(j,2n),w),Nat.is_eq(S.cell(k,2n),w),6n,id)
        case False{}:
          four(Nat.is_eq(S.cell(c,2n),w),Nat.is_eq(S.cell(d,2n),w),
            Nat.is_eq(S.cell(e,2n),w),Nat.is_eq(S.cell(f,2n),w),2n,id)
