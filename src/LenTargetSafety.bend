import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./LenTarget.bend as Spec
import ./LenTargetSource.bend as N
import ./ArrayPathSafety.bend as P

# The entry condition over the decisions of the function. Each call
# needs its own condition only where it is reached.
def both(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},x,y)

def entry(kind: Bool, +sym: Cmp, flag: S.Value, index: S.Value, first: Bool, single: S.Value, other: Bool, one: S.Value, name: S.Value, two: S.Value) -> S.Value:
  +yes = S.bit(True{})
  call = S.choose(single,one,yes)
  member = S.choose(both(S.bit(other),S.bit(Cmp.is_lt(sym))),S.choose(name,two,S.bit(False{})),yes)
  S.choose(both(S.bit(kind),S.bit(Cmp.is_ge(sym))),S.choose(both(both(flag,index),S.bit(first)),call,yes),member)

# Both parts of a condition that holds.
def both_hold(p: S.Value, +q: S.Value, ok: P.Holds(S.choose(p,q,S.bit(False{})))) -> P.Holds(p) & P.Holds(q):
  match p:
    case S.Good{S.Bit{True{}}}: ({==},ok)
    case S.Good{S.Bit{False{}}}: Empty.absurd(P.Holds(S.bit(False{})) & P.Holds(q),T.yes(S.bit(False{}),ok))
    case S.Fault{}: Empty.absurd(P.Holds(S.Fault{}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Limit{+a,+b}}: Empty.absurd(P.Holds(S.Good{S.Limit{a,b}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Power{+a}}: Empty.absurd(P.Holds(S.Good{S.Power{a}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Flags{+a}}: Empty.absurd(P.Holds(S.Good{S.Flags{a}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Int{+a,+b}}: Empty.absurd(P.Holds(S.Good{S.Int{a,b}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Float{+a,+b}}: Empty.absurd(P.Holds(S.Good{S.Float{a,b}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.View{+a,+b,+c}}: Empty.absurd(P.Holds(S.Good{S.View{a,b,c}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Pair{+a,+b}}: Empty.absurd(P.Holds(S.Good{S.Pair{a,b}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Buffer{+a,+b}}: Empty.absurd(P.Holds(S.Good{S.Buffer{a,b}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Table{+a}}: Empty.absurd(P.Holds(S.Good{S.Table{a}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Row{+a}}: Empty.absurd(P.Holds(S.Good{S.Row{a}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.PendingRow{+a}}: Empty.absurd(P.Holds(S.Good{S.PendingRow{a}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.EmptyRecord{}}: Empty.absurd(P.Holds(S.Good{S.EmptyRecord{}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Field{+a,+b,+c}}: Empty.absurd(P.Holds(S.Good{S.Field{a,b,c}}) & P.Holds(q),T.yes(S.Fault{},ok))
    case S.Good{S.Word{+a}}: Empty.absurd(P.Holds(S.Good{S.Word{a}}) & P.Holds(q),T.yes(S.Fault{},ok))

def open(+v: S.Value, +x: S.Value, ok: P.Holds(v)) -> {S.choose(v,x,S.Fault{}) == x : S.Value}:
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : {S.choose(_,x,S.Fault{}) == x : S.Value}
  {==}

def picked(+same: Bool, +hit: S.Value, +no: S.Value, one: P.Total(hit), none: P.Total(no)) -> P.Total(S.choose(S.bit(same),hit,no)):
  match same:
    case True{}: one
    case False{}: none

def chosen(+valid: Bool, +same: Bool, +hit: S.Value, +no: S.Value, +name: S.Value, +two: S.Value, held: P.Holds(name) & P.Holds(two),
           text: P.Holds(name) -> {valid == True{} : Bool}, path: P.Holds(two) -> P.Total(hit), none: P.Total(no)) ->
  P.Total(S.choose(S.within(valid,S.bit(same)),hit,no)):
  (x,y) = held
  %Equal.sym(Bool,valid,True{},text(x)) : P.Total(S.choose(S.within(_,S.bit(same)),hit,no))
  picked(same,hit,no,path(y),none)

# The member part has a result where the token and path conditions hold.
def member(+other: Bool, +neg: Bool, +valid: Bool, +same: Bool, +name: S.Value, +two: S.Value, +hit: S.Value, +no: S.Value,
           ok: P.Holds(S.choose(both(S.bit(other),S.bit(neg)),S.choose(name,two,S.bit(False{})),S.bit(True{}))),
           text: P.Holds(name) -> {valid == True{} : Bool}, path: P.Holds(two) -> P.Total(hit), none: P.Total(no)) ->
  P.Total(Bool.pick(S.Value,Bool.and(other,neg),S.choose(S.within(valid,S.bit(same)),hit,no),no)):
  match other neg:
    case False{} _: none
    case True{} False{}: none
    case True{} True{}: chosen(valid,same,hit,no,name,two,both_hold(name,two,ok),text,path,none)

def plain(+other: Bool, +valid: Bool, +same: Bool, +hit: S.Value, +no: S.Value, none: P.Total(no)) ->
  P.Total(Bool.pick(S.Value,Bool.and(other,False{}),S.choose(S.within(valid,S.bit(same)),hit,no),no)):
  match other:
    case True{}: none
    case False{}: none

# The function has a result where the entry condition holds.
def total(+kind: Bool, +sym: Cmp, +have: Bool, +flag: Bool, +index: Bool, +first: Bool, +stored: Bool, +single: Bool, +other: Bool, +valid: Bool, +same: Bool,
          +one: S.Value, +name: S.Value, +two: S.Value, +hit: S.Value, +next: S.Value, +no: S.Value,
          ok: P.Holds(entry(kind,sym,S.within(have,S.bit(flag)),S.within(have,S.bit(index)),first,S.within(stored,S.bit(single)),other,one,name,two)),
          call: P.Holds(one) -> P.Total(hit), text: P.Holds(name) -> {valid == True{} : Bool}, path: P.Holds(two) -> P.Total(next), none: P.Total(no)) ->
  P.Total(Spec.called(kind,Cmp.is_ge(sym),have,flag,index,first,stored,single,hit,
    Bool.pick(S.Value,Bool.and(other,Cmp.is_lt(sym)),S.choose(S.within(valid,S.bit(same)),next,no),no))):
  match kind sym have flag index first stored single:
    case False{} _ _ _ _ _ _ _: member(other,Cmp.is_lt(sym),valid,same,name,two,next,no,ok,text,path,none)
    case True{} LT{} _ _ _ _ _ _: member(other,True{},valid,same,name,two,next,no,ok,text,path,none)
    case True{} EQ{} False{} _ _ _ _ _: P.fault(S.Fault{},ok)
    case True{} EQ{} True{} False{} _ _ _ _: plain(other,valid,same,next,no,none)
    case True{} EQ{} True{} True{} False{} _ _ _: plain(other,valid,same,next,no,none)
    case True{} EQ{} True{} True{} True{} False{} _ _: plain(other,valid,same,next,no,none)
    case True{} EQ{} True{} True{} True{} True{} False{} _: P.fault(S.Fault{},ok)
    case True{} EQ{} True{} True{} True{} True{} True{} False{}: plain(other,valid,same,next,no,none)
    case True{} EQ{} True{} True{} True{} True{} True{} True{}: call(ok)
    case True{} GT{} False{} _ _ _ _ _: P.fault(S.Fault{},ok)
    case True{} GT{} True{} False{} _ _ _ _: plain(other,valid,same,next,no,none)
    case True{} GT{} True{} True{} False{} _ _ _: plain(other,valid,same,next,no,none)
    case True{} GT{} True{} True{} True{} False{} _ _: plain(other,valid,same,next,no,none)
    case True{} GT{} True{} True{} True{} True{} False{} _: P.fault(S.Fault{},ok)
    case True{} GT{} True{} True{} True{} True{} True{} False{}: plain(other,valid,same,next,no,none)
    case True{} GT{} True{} True{} True{} True{} True{} True{}: call(ok)

def kept(+same: S.Value, +name: S.Value, +two: S.Value, +hit: S.Value, +no: S.Value, held: P.Holds(name) & P.Holds(two)) ->
  {S.choose(S.choose(name,same,S.Fault{}),S.choose(two,hit,S.Fault{}),no) == S.choose(same,hit,no) : S.Value}:
  (x,y) = held
  %Equal.sym(S.Value,name,S.bit(True{}),x) : {S.choose(S.choose(_,same,S.Fault{}),S.choose(two,hit,S.Fault{}),no) == S.choose(same,hit,no) : S.Value}
  %Equal.sym(S.Value,two,S.bit(True{}),y) : {S.choose(same,S.choose(_,hit,S.Fault{}),no) == S.choose(same,hit,no) : S.Value}
  {==}

# A test before each call changes nothing where the entry condition holds.
def tested(+other: Bool, +neg: Bool, +same: S.Value, +name: S.Value, +two: S.Value, +hit: S.Value, +no: S.Value,
           ok: P.Holds(S.choose(both(S.bit(other),S.bit(neg)),S.choose(name,two,S.bit(False{})),S.bit(True{})))) ->
  {S.choose(both(both(S.bit(other),S.bit(neg)),S.choose(name,same,S.Fault{})),S.choose(two,hit,S.Fault{}),no) ==
   S.choose(both(both(S.bit(other),S.bit(neg)),same),hit,no) : S.Value}:
  match other neg:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: kept(same,name,two,hit,no,both_hold(name,two,ok))

def unreached(+other: Bool, +same: S.Value, +name: S.Value, +two: S.Value, +hit: S.Value, +no: S.Value) ->
  {S.choose(both(both(S.bit(other),S.bit(False{})),S.choose(name,same,S.Fault{})),S.choose(two,hit,S.Fault{}),no) ==
   S.choose(both(both(S.bit(other),S.bit(False{})),same),hit,no) : S.Value}:
  match other:
    case True{}: {==}
    case False{}: {==}

def checked(+kind: Bool, +sym: Cmp, +have: Bool, +flag: Bool, +index: Bool, +first: Bool, +stored: Bool, +single: Bool, +other: Bool, +same: S.Value,
            +one: S.Value, +name: S.Value, +two: S.Value, +hit: S.Value, +next: S.Value, +no: S.Value,
            ok: P.Holds(entry(kind,sym,S.within(have,S.bit(flag)),S.within(have,S.bit(index)),first,S.within(stored,S.bit(single)),other,one,name,two))) ->
  {N.tests(kind,sym,S.within(have,S.bit(flag)),S.within(have,S.bit(index)),first,S.within(stored,S.bit(single)),S.choose(one,hit,S.Fault{}),
     S.choose(both(both(S.bit(other),S.bit(Cmp.is_lt(sym))),S.choose(name,same,S.Fault{})),S.choose(two,next,S.Fault{}),no)) ==
   N.tests(kind,sym,S.within(have,S.bit(flag)),S.within(have,S.bit(index)),first,S.within(stored,S.bit(single)),hit,
     S.choose(both(both(S.bit(other),S.bit(Cmp.is_lt(sym))),same),next,no)) : S.Value}:
  match kind sym have flag index first stored single:
    case False{} _ _ _ _ _ _ _: tested(other,Cmp.is_lt(sym),same,name,two,next,no,ok)
    case True{} LT{} _ _ _ _ _ _: tested(other,True{},same,name,two,next,no,ok)
    case True{} EQ{} False{} _ _ _ _ _: {==}
    case True{} EQ{} True{} False{} _ _ _ _: unreached(other,same,name,two,next,no)
    case True{} EQ{} True{} True{} False{} _ _ _: unreached(other,same,name,two,next,no)
    case True{} EQ{} True{} True{} True{} False{} _ _: unreached(other,same,name,two,next,no)
    case True{} EQ{} True{} True{} True{} True{} False{} _: {==}
    case True{} EQ{} True{} True{} True{} True{} True{} False{}: unreached(other,same,name,two,next,no)
    case True{} EQ{} True{} True{} True{} True{} True{} True{}: open(one,hit,ok)
    case True{} GT{} False{} _ _ _ _ _: {==}
    case True{} GT{} True{} False{} _ _ _ _: unreached(other,same,name,two,next,no)
    case True{} GT{} True{} True{} False{} _ _ _: unreached(other,same,name,two,next,no)
    case True{} GT{} True{} True{} True{} False{} _ _: unreached(other,same,name,two,next,no)
    case True{} GT{} True{} True{} True{} True{} False{} _: {==}
    case True{} GT{} True{} True{} True{} True{} True{} False{}: unreached(other,same,name,two,next,no)
    case True{} GT{} True{} True{} True{} True{} True{} True{}: open(one,hit,ok)
