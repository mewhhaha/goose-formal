import Base
import ./PROOF.bend as User
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Target.bend as Target
import ./Semantics.bend as S
import ./Signed.bend as Z

def put_field(+bounds: Cmp, +sign: Cmp, +symbol: Nat, field: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),
    S.choose(S.bit(Cmp.is_lt(bounds)),S.Good{L.path(symbol,S.Word{field})},S.Fault{}),
    S.Good{L.path(symbol,S.Limit{True{},0n})})

def choose(+bounds: Cmp,+sign: Cmp,i: Nat,owner: Nat,+field: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(bounds)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(bounds)),S.choose(S.bit(Cmp.is_ge(sign)),
      put_field(bounds,sign,owner,field),put_field(bounds,sign,i,field)),S.Fault{}))

def selected(+sign: Cmp,+i: Nat,+owner: Nat,+field: Nat) ->
  {choose(LT{},sign,i,owner,field) ==
    S.Good{L.result(Cmp.is_lt(sign),i,owner,field)} : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def checked(+bounds: Cmp,+sign: Cmp,+i: Nat,+owner: Nat,+field: Nat) ->
  {choose(bounds,sign,i,owner,field) ==
    S.within(Cmp.is_lt(bounds),S.Good{L.result(Cmp.is_lt(sign),i,owner,field)}) : S.Value}:
  match bounds:
    case LT{}: selected(sign,i,owner,field)
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(xs,x,y,f,i,r,s,d,h,m):
  +x = x
  +y = y
  +f = f
  +xs = xs
  +i = i
  +row = S.row_at(xs,i)
  +owner = S.cell(row,12n)
  +col = S.cell(row,13n)
  +sign = Z.compare(owner,0n)
  +bound = Nat.cmp(i,S.rows(xs))
  +answer = S.within(Cmp.is_lt(bound),S.Good{L.chosen(xs,i)})
  +body = Model.run(xs,x,y,f,i)
  Equal.trans(S.Value,choose(bound,sign,i,owner,col),answer,body,checked(bound,sign,i,owner,col),
    Equal.sym(S.Value,body,answer,L.resolve(xs,x,y,f,i)))
