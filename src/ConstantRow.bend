import Base
import ./Semantics.bend as S

# A pair with zero lets a stored constant keep its compact form. The
# row is the same as after a write of the number itself.
def same(+xs: List<&2,List<&2,Nat>>, i: Nat, +c: Nat, +v: S.Atom) ->
  {S.set_constant(xs,i,c,v) == S.set_row(xs,i,c,S.compact_word(v)) : S.Value}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case +h <> +t 1n+ +n:
      %same(t,n,c,v) : {S.prepend_row(h,S.set_constant(t,n,c,v)) == S.prepend_row(h,_) : S.Value}
      {==}

def kept(-P: S.Value -> Type, +xs: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +v: S.Atom,
         some: P(S.set_row(xs,i,c,S.compact_word(v)))) -> P(S.set_constant(xs,i,c,v)):
  %Equal.sym(S.Value,S.set_constant(xs,i,c,v),S.set_row(xs,i,c,S.compact_word(v)),same(xs,i,c,v)) : P(_)
  some

# Whatever holds for a fault and for every row write holds for the write
# of any pair.
def pair(-P: S.Value -> Type, +xs: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, p: S.Atom, q: S.Atom,
         none: P(S.Fault{}), some: @+x:Nat -> P(S.set_row(xs,i,c,x))) -> P(S.set_word(xs,i,c,S.Good{S.Pair{p,q}})):
  match p q:
    case S.Bit{_} _: none
    case S.Power{_} _: none
    case S.Int{_,_} _: none
    case S.Float{_,_} _: none
    case S.View{_,_,_} _: none
    case S.Pair{_,_} _: none
    case S.Buffer{_,_} _: none
    case S.Table{_} _: none
    case S.Row{_} _: none
    case S.PendingRow{_} _: none
    case S.EmptyRecord{} _: none
    case S.Field{_,_,_} _: none
    case S.Word{_} _: none
    case S.Flags{+x} S.Word{0n}: kept(P,xs,i,c,S.Flags{x},some(S.compact_word(S.Flags{x})))
    case S.Flags{+x} S.Word{1n+_}: none
    case S.Flags{+x} S.Bit{_}: none
    case S.Flags{+x} S.Limit{_,_}: none
    case S.Flags{+x} S.Power{_}: none
    case S.Flags{+x} S.Flags{_}: none
    case S.Flags{+x} S.Int{_,_}: none
    case S.Flags{+x} S.Float{_,_}: none
    case S.Flags{+x} S.View{_,_,_}: none
    case S.Flags{+x} S.Pair{_,_}: none
    case S.Flags{+x} S.Buffer{_,_}: none
    case S.Flags{+x} S.Table{_}: none
    case S.Flags{+x} S.Row{_}: none
    case S.Flags{+x} S.PendingRow{_}: none
    case S.Flags{+x} S.EmptyRecord{}: none
    case S.Flags{+x} S.Field{_,_,_}: none
    case S.Limit{+s,+x} S.Word{0n}: kept(P,xs,i,c,S.Limit{s,x},some(S.compact_word(S.Limit{s,x})))
    case S.Limit{+s,+x} S.Word{1n+_}: none
    case S.Limit{+s,+x} S.Bit{_}: none
    case S.Limit{+s,+x} S.Limit{_,_}: none
    case S.Limit{+s,+x} S.Power{_}: none
    case S.Limit{+s,+x} S.Flags{_}: none
    case S.Limit{+s,+x} S.Int{_,_}: none
    case S.Limit{+s,+x} S.Float{_,_}: none
    case S.Limit{+s,+x} S.View{_,_,_}: none
    case S.Limit{+s,+x} S.Pair{_,_}: none
    case S.Limit{+s,+x} S.Buffer{_,_}: none
    case S.Limit{+s,+x} S.Table{_}: none
    case S.Limit{+s,+x} S.Row{_}: none
    case S.Limit{+s,+x} S.PendingRow{_}: none
    case S.Limit{+s,+x} S.EmptyRecord{}: none
    case S.Limit{+s,+x} S.Field{_,_,_}: none
