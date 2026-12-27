import Base
import ./Semantics.bend as S
import ./StorageTypeText.bend as Text

# The compiler inlines cc_relative_cell twice. Five distinct sets of
# registers can reach the second copy. Each has the same five exits.
type Paths is Data:
  From{negative: S.Value, small: S.Value, integer: S.Value, other: S.Value, past: S.Value}

def negative(group: Paths) -> S.Value:
  match group:
    case From{value,_,_,_,_}: value

def small(group: Paths) -> S.Value:
  match group:
    case From{_,value,_,_,_}: value

def integer(group: Paths) -> S.Value:
  match group:
    case From{_,_,value,_,_}: value

def other(group: Paths) -> S.Value:
  match group:
    case From{_,_,_,value,_}: value

def past(group: Paths) -> S.Value:
  match group:
    case From{_,_,_,_,value}: value

def branch(t: Bool,l: S.Value,r: S.Value) -> S.Value:
  S.choose(S.bit(t),l,r)

# A table read checks the unsigned bound even after both signed
# comparisons. Keep those possible traps until the comparisons agree.
def load(+c: Cmp,v: S.Value) -> S.Value:
  branch(Cmp.is_ge(c),S.Fault{},branch(Cmp.is_lt(c),v,S.Fault{}))

def again(a: Cmp,b: Cmp,+c: Cmp,kind: Bool,nonnegative: Bool,+group: Paths) -> S.Value:
  branch(Cmp.is_lt(a),negative(group),
    branch(Bool.not(Cmp.is_ge(b)),
      branch(Cmp.is_lt(c),
        branch(kind,load(c,branch(Bool.not(nonnegative),small(group),load(c,integer(group)))),other(group)),
        S.Fault{}),
      past(group)))

def run(+a: Cmp,+b: Cmp,+c: Cmp,+kind: Bool,+nonnegative: Bool,zero: Bool,
        first: Paths,sized: Paths,short: Paths,plain: Paths,last: Paths,variable: S.Value) -> S.Value:
  branch(Cmp.is_lt(a),again(a,b,c,kind,nonnegative,first),
    branch(Bool.not(Cmp.is_ge(b)),
      branch(Cmp.is_lt(c),
        branch(kind,load(c,
          branch(nonnegative,load(c,branch(Bool.not(zero),again(a,b,c,kind,nonnegative,sized),variable)),
            again(a,b,c,kind,nonnegative,short))),
          again(a,b,c,kind,nonnegative,plain)),
        S.Fault{}),
      again(a,b,c,kind,nonnegative,last)))

def selected(a: Cmp,b: Cmp,kind: Bool,nonnegative: Bool,zero: Bool,pre: List<&2,Nat>,i: Nat,n: Nat) -> S.Value:
  +valid = Bool.and(Cmp.is_ge(a),Cmp.is_lt(b))
  +relative = Bool.and(valid,Bool.and(kind,nonnegative))
  S.Good{S.Buffer{pre,Text.output(relative,zero,i,n)}}

# Under the two signed guards all subsequent loads at this index succeed.
def active(+kind: Bool,+nonnegative: Bool,+zero: Bool,
           +pre: List<&2,Nat>,+i: Nat,+n: Nat,
           +first: Paths,+sized: Paths,+short: Paths,+plain: Paths,+last: Paths,
           low: {negative(first) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           specific: {integer(sized) == S.Good{S.Buffer{pre,Text.integer(n)}} : S.Value},
           below: {small(short) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           normal: {other(plain) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           high: {past(last) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value}) ->
  {run(EQ{},LT{},LT{},kind,nonnegative,zero,first,sized,short,plain,last,S.Good{S.Buffer{pre,Text.variable()}}) ==
   selected(EQ{},LT{},kind,nonnegative,zero,pre,i,n) : S.Value}:
  match kind nonnegative zero:
    case False{} _ _: normal
    case True{} False{} _: below
    case True{} True{} True{}: {==}
    case True{} True{} False{}: specific

def within(+c: Cmp,+kind: Bool,+nonnegative: Bool,+zero: Bool,
           +pre: List<&2,Nat>,+i: Nat,+n: Nat,
           +first: Paths,+sized: Paths,+short: Paths,+plain: Paths,+last: Paths,
           live: {c == LT{} : Cmp},
           low: {negative(first) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           specific: {integer(sized) == S.Good{S.Buffer{pre,Text.integer(n)}} : S.Value},
           below: {small(short) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           normal: {other(plain) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           high: {past(last) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value}) ->
  {run(EQ{},LT{},c,kind,nonnegative,zero,first,sized,short,plain,last,S.Good{S.Buffer{pre,Text.variable()}}) ==
   selected(EQ{},LT{},kind,nonnegative,zero,pre,i,n) : S.Value}:
  %Equal.sym(Cmp,c,LT{},live) :
    {run(EQ{},LT{},_,kind,nonnegative,zero,first,sized,short,plain,last,S.Good{S.Buffer{pre,Text.variable()}}) ==
   selected(EQ{},LT{},kind,nonnegative,zero,pre,i,n) : S.Value}
  active(kind,nonnegative,zero,pre,i,n,first,sized,short,plain,last,low,specific,below,normal,high)

def choose(+a: Cmp,+b: Cmp,+c: Cmp,+kind: Bool,+nonnegative: Bool,+zero: Bool,
           +pre: List<&2,Nat>,+i: Nat,+n: Nat,
           +first: Paths,+sized: Paths,+short: Paths,+plain: Paths,+last: Paths,
           live: Text.readable(a,b,c),
           low: {negative(first) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           specific: {integer(sized) == S.Good{S.Buffer{pre,Text.integer(n)}} : S.Value},
           below: {small(short) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           normal: {other(plain) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value},
           high: {past(last) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value}) ->
  {run(a,b,c,kind,nonnegative,zero,first,sized,short,plain,last,S.Good{S.Buffer{pre,Text.variable()}}) ==
   selected(a,b,kind,nonnegative,zero,pre,i,n) : S.Value}:
  match a b:
    case LT{} _: low
    case EQ{} EQ{}: high
    case EQ{} GT{}: high
    case GT{} EQ{}: high
    case GT{} GT{}: high
    case EQ{} LT{}: within(c,kind,nonnegative,zero,pre,i,n,first,sized,short,plain,last,live,low,specific,below,normal,high)
    case GT{} LT{}: within(c,kind,nonnegative,zero,pre,i,n,first,sized,short,plain,last,live,low,specific,below,normal,high)
