import Base

# Same-spelled declarations in lexical priority order, innermost first.
# A local becomes visible after its initializer. The scope end is exclusive.
type Interval is Data:
  Span{start: Nat, end: Nat}

def live(scope: Interval, +use: Nat) -> Bool:
  match scope:
    case Span{lo,hi}: Bool.and(Nat.is_le(lo,use),Nat.is_lt(use,hi))

# The source searches from the most recent binding outwards. The checked
# reference instead reads one slot directly. Values can change between uses.
def lookup(scopes: List<&2,Interval>, +use: Nat, values: List<&2,Nat>) -> Maybe<&2,Nat>:
  match scopes values:
    case Nil{} _: None{}
    case scope <> rest Nil{}: None{}
    case scope <> rest x <> xs:
      Bool.pick(Maybe<&2,Nat>,live(scope,use),Some{x},lookup(rest,use,xs))

def slot(index: Nat, values: List<&2,Nat>) -> Maybe<&2,Nat>:
  match index values:
    case _ Nil{}: None{}
    case 0n x <> xs: Some{x}
    case 1n+i x <> xs: slot(i,xs)

def valid(scopes: List<&2,Interval>, +use: Nat, index: Nat) -> Bool:
  match scopes index:
    case Nil{} _: False{}
    case scope <> rest 0n: live(scope,use)
    case scope <> rest 1n+i: Bool.and(Bool.not(live(scope,use)),valid(rest,use,i))

def impossible(-T: Type, wrong: {True{} == False{} : Bool}) -> T:
  Empty.absurd(T,%wrong : Bool.pick(Type,_,Unit,Empty) Unit{})

def later(+here: Bool, +ok: Bool, p: {True{} == Bool.and(Bool.not(here),ok) : Bool}) ->
  {False{} == here : Bool} & {True{} == ok : Bool}:
  match here:
    case True{}: impossible({False{} == True{} : Bool} & {True{} == ok : Bool},p)
    case False{}: ({==},p)

def skip(+here: Bool, +ok: Bool, +x: Nat, +tail: Maybe<&2,Nat>, +answer: Maybe<&2,Nat>,
         p: {False{} == here : Bool} & {True{} == ok : Bool},
         next: {True{} == ok : Bool} -> {tail == answer : Maybe<&2,Nat>}) ->
  {Bool.pick(Maybe<&2,Nat>,here,Some{x},tail) == answer : Maybe<&2,Nat>}:
  (miss,rest) = p
  %miss : {Bool.pick(Maybe<&2,Nat>,_,Some{x},tail) == answer : Maybe<&2,Nat>}
  next(rest)

def read(+scopes: List<&2,Interval>, +use: Nat, +index: Nat, +values: List<&2,Nat>,
         ok: {True{} == valid(scopes,use,index) : Bool}) ->
  {lookup(scopes,use,values) == slot(index,values) : Maybe<&2,Nat>}:
  match scopes index values:
    case Nil{} +i +vs: impossible({None{} == slot(i,vs) : Maybe<&2,Nat>},ok)
    case scope <> rest _ Nil{}: {==}
    case +scope <> +rest 0n +x <> +xs:
      %ok : {Bool.pick(Maybe<&2,Nat>,_,Some{x},lookup(rest,use,xs)) == Some{x} : Maybe<&2,Nat>}
      {==}
    case +scope <> +rest 1n+ +i +x <> +xs:
      +here = live(scope,use)
      +more = valid(rest,use,i)
      skip(here,more,x,lookup(rest,use,xs),slot(i,xs),later(here,more,ok),
        p => read(rest,use,i,xs,p))

def Resolved(+scopes: List<&2,Interval>, +use: Nat, +index: Nat) -> Type:
  {True{} == valid(scopes,use,index) : Bool} &
    (@+values:List<&2,Nat> -> {lookup(scopes,use,values) == slot(index,values) : Maybe<&2,Nat>})

def checked(+scopes: List<&2,Interval>, +use: Nat, +index: Nat,
            +ok: {True{} == valid(scopes,use,index) : Bool}) -> Resolved(scopes,use,index):
  (ok,+values => read(scopes,use,index,values,ok))
