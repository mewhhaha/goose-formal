import Base
import ./Binding.bend as B

# Ranks are positions in a dependency-first schedule. A module only
# has access to the prefix before its own turn. Values model arbitrary
# immutable module identities, not the effects of initializers.
def earlier(+here: Nat, deps: List<&2,Nat>) -> Bool:
  match deps:
    case Nil{}: True{}
    case d <> ds: Bool.and(Nat.is_lt(d,here),earlier(here,ds))

def prefix(here: Nat, values: List<&2,Nat>) -> List<&2,Nat>:
  match here values:
    case 0n _: []
    case 1n+_ Nil{}: []
    case 1n+h x <> xs: x <> prefix(h,xs)

def names(deps: List<&2,Nat>, +values: List<&2,Nat>) -> List<&2,Maybe<&2,Nat>>:
  match deps:
    case Nil{}: []
    case d <> ds: B.slot(d,values) <> names(ds,values)

def available(+here: Nat, +d: Nat, +values: List<&2,Nat>, ok: {True{} == Nat.is_lt(d,here) : Bool}) ->
  {B.slot(d,prefix(here,values)) == B.slot(d,values) : Maybe<&2,Nat>}:
  match here d values:
    case 0n 0n +vs: B.impossible({B.slot(0n,[]) == B.slot(0n,vs) : Maybe<&2,Nat>},ok)
    case 0n 1n+ +i +vs: B.impossible({B.slot(1n+i,[]) == B.slot(1n+i,vs) : Maybe<&2,Nat>},ok)
    case 1n+_ _ Nil{}: {==}
    case 1n+_ 0n _ <> _: {==}
    case 1n+ +h 1n+ +i _ <> +xs: available(h,i,xs,ok)

def split(+b: Bool, +c: Bool, ok: {True{} == Bool.and(b,c) : Bool}) ->
  {True{} == b : Bool} & {True{} == c : Bool}:
  match b:
    case True{}: ({==},ok)
    case False{}: B.impossible({True{} == False{} : Bool} & {True{} == c : Bool},ok)

def combine(+here: Nat, +d: Nat, +ds: List<&2,Nat>, +values: List<&2,Nat>,
            both: {True{} == Nat.is_lt(d,here) : Bool} & {True{} == earlier(here,ds) : Bool},
            rest: {True{} == earlier(here,ds) : Bool} ->
              {names(ds,prefix(here,values)) == names(ds,values) : List<&2,Maybe<&2,Nat>>}) ->
  {names(d <> ds,prefix(here,values)) == names(d <> ds,values) : List<&2,Maybe<&2,Nat>>}:
  (head,tail) = both
  %available(here,d,values,head) : {B.slot(d,prefix(here,values)) <> names(ds,prefix(here,values)) == _ <> names(ds,values) : List<&2,Maybe<&2,Nat>>}
  %rest(tail) : {B.slot(d,prefix(here,values)) <> names(ds,prefix(here,values)) == B.slot(d,prefix(here,values)) <> _ : List<&2,Maybe<&2,Nat>>}
  {==}

def stable(+here: Nat, +deps: List<&2,Nat>, +values: List<&2,Nat>,
           ok: {True{} == earlier(here,deps) : Bool}) ->
  {names(deps,prefix(here,values)) == names(deps,values) : List<&2,Maybe<&2,Nat>>}:
  match deps:
    case Nil{}: {==}
    case +d <> +ds:
      combine(here,d,ds,values,split(Nat.is_lt(d,here),earlier(here,ds),ok),
        p => stable(here,ds,values,p))

def Ready(+here: Nat, +deps: List<&2,Nat>) -> Type:
  {True{} == earlier(here,deps) : Bool} &
  (@+vs:List<&2,Nat> -> {names(deps,prefix(here,vs)) == names(deps,vs) : List<&2,Maybe<&2,Nat>>})

def checked(+here: Nat, +deps: List<&2,Nat>, +ok: {True{} == earlier(here,deps) : Bool}) ->
  Ready(here,deps):
  (ok,+vs => stable(here,deps,vs,ok))
