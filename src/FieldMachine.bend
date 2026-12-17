import Base
import ./ByteClass.bend as D
import ./FieldMemo.bend as F
import ./PackedMemo.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S

# Compare the setter reached from a scan with the paired source
# result, including a failed bounds check and a frozen early exit.
def edited(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, old: Nat, +v: Bool) -> S.Value:
  S.Good{D.keep(xs,S.replaced(ys,i,23n,P.combine(old,0n,P.payload(v))),v)}

def write(+o: Cmp, +hit: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          old: Nat, tag: Nat, +v: Bool) -> S.Value:
  Q.load(1n,o,S.choose(S.bit(hit),Q.load(0n,o,edited(xs,ys,i,old,v)),
    Q.load(0n,o,edited(xs,ys,i,P.left(tag,16n),v))))

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, f: Bool, +v: Bool) -> S.Value:
  +old = D.cell(ys,i,23n)
  +tag = S.sum(64n,i,1n)
  S.choose(S.bit(Bool.not(f)),
    write(Nat.cmp(i,S.rows(ys)),Nat.is_eq(S.signed_shift(old,16n),tag),xs,ys,i,old,tag,v),
    S.Good{D.keep(xs,ys,v)})

def update(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +old: Nat, +v: Bool,
           ok: {Nat.cmp(i,S.rows(ys)) == LT{} : Cmp}) ->
  {edited(xs,ys,i,old,v) == P.pair(v,F.assign(xs,ys,i,S.word(old),P.payload(v))) : S.Value}:
  +n = P.combine(old,0n,P.payload(v))
  fits : {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} = %Equal.sym(Cmp,Nat.cmp(i,S.rows(ys)),LT{},ok) :
    {Cmp.is_lt(_) == True{} : Bool} {==}
  %Equal.sym(S.Value,F.store(xs,ys,i,n),S.Good{D.record(xs,S.replaced(ys,i,23n,n))},F.publish(xs,ys,i,n,fits)) :
    {edited(xs,ys,i,old,v) == P.pair(v,_) : S.Value}
  {==}

def choose(+hit: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
           +old: Nat, +tag: Nat, +v: Bool, ok: {Nat.cmp(i,S.rows(ys)) == LT{} : Cmp}) ->
  {write(LT{},hit,xs,ys,i,old,tag,v) ==
   P.pair(v,S.bind(S.choose(S.bit(Bool.not(hit)),S.word(P.left(tag,16n)),S.word(old)),
     +base => F.assign(xs,ys,i,base,P.payload(v)))) : S.Value}:
  match hit:
    case True{}: update(xs,ys,i,old,v,ok)
    case False{}: update(xs,ys,i,P.left(tag,16n),v,ok)

def checked(+o: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
            +old: Nat, +tag: Nat, +v: Bool, ok: {Nat.cmp(i,S.rows(ys)) == o : Cmp}) ->
  {write(o,Nat.is_eq(S.signed_shift(old,16n),tag),xs,ys,i,old,tag,v) ==
   P.pair(v,F.save(xs,ys,i,S.within(Cmp.is_lt(o),S.word(old)),S.word(tag),P.payload(v))) : S.Value}:
  match o:
    case LT{}: choose(Nat.is_eq(S.signed_shift(old,16n),tag),xs,ys,i,old,tag,v,ok)
    case EQ{}: {==}
    case GT{}: {==}

def execution(+f: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Bool, +m: Nat) ->
  {machine(xs,ys,i,f,v) == F.source(xs,ys,i,f,v,False{},S.Modulo{m}) : S.Value}:
  match f:
    case True{}: {==}
    case False{}: checked(Nat.cmp(i,S.rows(ys)),xs,ys,i,D.cell(ys,i,23n),S.sum(64n,i,1n),v,{==})
