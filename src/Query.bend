import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B

# A test on one row can combine ordinary facts (such as an index's
# sign) with comparisons that first have to read a table cell.
type Test is Data:
  Given{b: Bool}
  EqualTo{field: Nat, value: Nat}
  Differs{field: Nat, value: Nat}
  Negative{field: Nat}
  Nonnegative{field: Nat}
  # Width is index + 1 + remaining high bits for an ordinary mask.
  # An i64 power too large for a literal uses its compact encoding.
  BitAt{field: Nat, index: Nat, extra: Nat}
  HighBit{field: Nat, index: Nat}
  Clear{field: Nat, width: Nat, mask: Nat}
  Both{left: Test, right: Test}
  Either{left: Test, right: Test}

def seen(n: Nat, +k: Nat, extra: Nat) -> Bool:
  Nat.is_ne(B.masked(Nat.add(k,1n+extra),n,Z.weight(k)),0n)

def high_seen(n: Nat, k: Nat) -> Bool:
  Nat.is_ne(B.single(k,n),0n)

def matches(t: Test) -> Bool:
  match t:
    case Given{b}:
      b
    case EqualTo{n, k}:
      Nat.is_eq(n,k)
    case Differs{n, k}:
      Nat.is_ne(n,k)
    case Negative{n}:
      Cmp.is_lt(Z.compare(n,0n))
    case BitAt{n,k,extra}:
      B.test(k,n)
    case HighBit{n,k}:
      B.test(k,n)
    case Clear{n,bits,mask}:
      Nat.is_eq(B.masked(bits,n,mask),0n)
    case Nonnegative{n}:
      Cmp.is_ge(Z.compare(n,0n))
    case Both{a, b}:
      Bool.and(matches(a), matches(b))
    case Either{a, b}:
      Bool.or(matches(a), matches(b))

# Compositional Goose meaning. A read outside the table faults only
# when its test is actually evaluated.
def source(t: Test, +inside: Bool, +p: S.Policy) -> S.Value:
  match t:
    case Given{b}:
      S.bit(b)
    case EqualTo{n, k}:
      S.binary(S.Eq{}, p, S.within(inside, S.word(n)), S.word(k))
    case Differs{n, k}:
      S.binary(S.Ne{}, p, S.within(inside, S.word(n)), S.word(k))
    case Negative{n}:
      S.binary(S.SignedLt{}, p, S.within(inside, S.word(n)), S.word(0n))
    case BitAt{n,+k,extra}:
      S.binary(S.Ne{},p,S.binary(S.BitAnd{Nat.add(k,1n+extra)},p,
        S.within(inside,S.word(n)),S.word(Z.weight(k))),S.word(0n))
    case HighBit{n,k}:
      S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,
        S.within(inside,S.word(n)),S.power(k)),S.word(0n))
    case Clear{n,bits,mask}:
      S.binary(S.Eq{},p,S.binary(S.BitAnd{bits},p,
        S.within(inside,S.word(n)),S.word(mask)),S.word(0n))
    case Nonnegative{n}:
      S.binary(S.SignedGe{}, p, S.within(inside, S.word(n)), S.word(0n))
    case Both{a, b}:
      S.binary(S.And{}, p, source(a,inside,p), source(b,inside,p))
    case Either{a, b}:
      S.binary(S.Or{}, p, source(a,inside,p), source(b,inside,p))

def conjunction(x: Bool, y: Bool) ->
  {S.binary(S.And{}, S.Exact{}, S.bit(x), S.bit(y)) == S.bit(Bool.and(x,y)) : S.Value}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def disjunction(x: Bool, y: Bool) ->
  {S.binary(S.Or{}, S.Exact{}, S.bit(x), S.bit(y)) == S.bit(Bool.or(x,y)) : S.Value}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def present(t: Test) -> {source(t,True{},S.Exact{}) == S.bit(matches(t)) : S.Value}:
  match t:
    case Given{b}:
      {==}
    case EqualTo{n, k}:
      {==}
    case Differs{n, k}:
      {==}
    case Negative{n}:
      {==}
    case BitAt{+n,+k,+extra}:
      %Equal.sym(Bool,seen(n,k,extra),B.test(k,n),B.masked_bit(k,extra,n)) :
        {S.bit(_) == S.bit(B.test(k,n)) : S.Value}
      {==}
    case HighBit{+n,+k}:
      %Equal.sym(Bool,high_seen(n,k),B.test(k,n),B.present(B.test(k,n),k)) :
        {S.bit(_) == S.bit(B.test(k,n)) : S.Value}
      {==}
    case Clear{n,bits,mask}:
      {==}
    case Nonnegative{n}:
      {==}
    case Both{+a, +b}:
      %Equal.sym(S.Value, source(a,True{},S.Exact{}), S.bit(matches(a)), present(a)) :
        {S.binary(S.And{}, S.Exact{}, _, source(b,True{},S.Exact{})) == S.bit(matches(Both{a,b})) : S.Value}
      %Equal.sym(S.Value, source(b,True{},S.Exact{}), S.bit(matches(b)), present(b)) :
        {S.binary(S.And{}, S.Exact{}, S.bit(matches(a)), _) == S.bit(matches(Both{a,b})) : S.Value}
      conjunction(matches(a), matches(b))
    case Either{+a, +b}:
      %Equal.sym(S.Value, source(a,True{},S.Exact{}), S.bit(matches(a)), present(a)) :
        {S.binary(S.Or{}, S.Exact{}, _, source(b,True{},S.Exact{})) == S.bit(matches(Either{a,b})) : S.Value}
      %Equal.sym(S.Value, source(b,True{},S.Exact{}), S.bit(matches(b)), present(b)) :
        {S.binary(S.Or{}, S.Exact{}, S.bit(matches(a)), _) == S.bit(matches(Either{a,b})) : S.Value}
      disjunction(matches(a), matches(b))

def allowed(order: Cmp, inside: Bool) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)), S.bit(True{}), S.bit(inside))

def flag(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}:
      b
    case _:
      False{}

def permitted(t: Test, +inside: Bool, ok: {S.bit(inside) == S.bit(True{}) : S.Value}) ->
  {S.predicate(source(t,inside,S.Exact{})) == Some{matches(t)} : Maybe<&2, Bool>}:
  %Equal.sym(S.Value, S.bit(inside), S.bit(True{}), ok) :
    {S.predicate(source(t,flag(_),S.Exact{})) == Some{matches(t)} : Maybe<&2, Bool>}
  %Equal.sym(S.Value, source(t,True{},S.Exact{}), S.bit(matches(t)), present(t)) :
    {S.predicate(_) == Some{matches(t)} : Maybe<&2, Bool>}
  {==}

# The Wasm interpreter observes a branch for every short-circuit test,
# with the remaining program distributed into each branch.
type Rest is Data:
  Finish{}
  Negate{}
  ContinueWith{yes: S.Value, no: S.Value}
  Inverted{zero: S.Value, nonzero: S.Value}

def resume(x: S.Value, k: Rest) -> S.Value:
  match k:
    case Finish{}:
      x
    case Negate{}:
      S.invert(x)
    case ContinueWith{yes,no}:
      S.choose(x, yes, no)
    case Inverted{zero,nonzero}:
      S.choose(S.invert(x),zero,nonzero)

# An optimizer may omit repeated checks after an access to the
# same row. This schedule can account for any prefix of explicit
# checks. The memory model still checks the address at every load.
def after(t: Test, checks: Nat) -> Nat:
  match t:
    case Given{b}:
      checks
    case Both{a,b}:
      after(b,after(a,checks))
    case Either{a,b}:
      after(b,after(a,checks))
    case _:
      Nat.sub(checks,1n)

def load(checks: Nat, +order: Cmp, result: S.Value) -> S.Value:
  match checks:
    case 0n:
      S.choose(S.bit(Cmp.is_lt(order)), result, S.Fault{})
    case 1n+n:
      S.choose(S.bit(Cmp.is_ge(order)), S.Fault{}, S.choose(S.bit(Cmp.is_lt(order)), result, S.Fault{}))

def control(t: Test, +order: Cmp, +checks: Nat, +k: Rest) -> S.Value:
  match t:
    case Given{b}:
      resume(S.bit(b), k)
    case EqualTo{n, v}:
      load(checks,order,resume(S.bit(Nat.is_eq(n,v)), k))
    case Differs{n, v}:
      load(checks,order,resume(S.bit(Nat.is_ne(n,v)), k))
    case Negative{n}:
      load(checks,order,resume(S.bit(Cmp.is_lt(Z.compare(n,0n))), k))
    case BitAt{n,i,extra}:
      load(checks,order,resume(S.bit(seen(n,i,extra)), k))
    case HighBit{n,i}:
      load(checks,order,resume(S.bit(high_seen(n,i)), k))
    case Clear{n,bits,mask}:
      load(checks,order,resume(S.bit(Nat.is_eq(B.masked(bits,n,mask),0n)), k))
    case Nonnegative{n}:
      load(checks,order,resume(S.bit(Cmp.is_ge(Z.compare(n,0n))), k))
    case Both{+a,b}:
      control(a,order,checks,ContinueWith{control(b,order,after(a,checks),k), resume(S.bit(False{}),k)})
    case Either{+a,b}:
      control(a,order,checks,ContinueWith{resume(S.bit(True{}),k), control(b,order,after(a,checks),k)})

# A three-way result keeps a failed read distinct from false.
def wrapped(b: Maybe<&2,Bool>) -> S.Value:
  match b:
    case Some{x}:
      S.bit(x)
    case None{}:
      S.Fault{}

def needed(inside: Bool, value: Bool) -> Maybe<&2,Bool>:
  match inside:
    case True{}:
      Some{value}
    case False{}:
      None{}

def join(conj: Bool, x: Maybe<&2,Bool>, y: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match x:
    case None{}:
      None{}
    case Some{True{}}:
      Bool.pick(Maybe<&2,Bool>, conj, y, Some{True{}})
    case Some{False{}}:
      Bool.pick(Maybe<&2,Bool>, conj, Some{False{}}, y)

def outcome(t: Test, +inside: Bool) -> Maybe<&2,Bool>:
  match t:
    case Given{b}:
      Some{b}
    case EqualTo{n,v}:
      needed(inside,Nat.is_eq(n,v))
    case Differs{n,v}:
      needed(inside,Nat.is_ne(n,v))
    case Negative{n}:
      needed(inside,Cmp.is_lt(Z.compare(n,0n)))
    case BitAt{n,k,extra}:
      needed(inside,seen(n,k,extra))
    case HighBit{n,k}:
      needed(inside,high_seen(n,k))
    case Clear{n,bits,mask}:
      needed(inside,Nat.is_eq(B.masked(bits,n,mask),0n))
    case Nonnegative{n}:
      needed(inside,Cmp.is_ge(Z.compare(n,0n)))
    case Both{a,b}:
      join(True{},outcome(a,inside),outcome(b,inside))
    case Either{a,b}:
      join(False{},outcome(a,inside),outcome(b,inside))

def normal(conj: Bool, +x: Maybe<&2,Bool>, +y: Maybe<&2,Bool>, p: S.Policy) ->
  {S.binary(Bool.pick(S.Op,conj,S.And{},S.Or{}),p,wrapped(x),wrapped(y)) ==
    wrapped(join(conj,x,y)) : S.Value}:
  match conj x:
    case _ None{}:
      {==}
    case True{} Some{True{}}:
      {==}
    case True{} Some{False{}}:
      {==}
    case False{} Some{True{}}:
      {==}
    case False{} Some{False{}}:
      {==}

def normalized(t: Test, +inside: Bool, +p: S.Policy) ->
  {source(t,inside,p) == wrapped(outcome(t,inside)) : S.Value}:
  match t:
    case Given{b}:
      {==}
    case EqualTo{n,v}:
      match inside:
        case True{}:
          {==}
        case False{}:
          {==}
    case Differs{n,v}:
      match inside:
        case True{}:
          {==}
        case False{}:
          {==}
    case Negative{n}:
      match inside:
        case True{}:
          {==}
        case False{}:
          {==}
    case BitAt{n,k,extra}:
      match inside:
        case True{}:
          {==}
        case False{}:
          {==}
    case HighBit{n,k}:
      match inside:
        case True{}:
          {==}
        case False{}:
          {==}
    case Clear{n,bits,mask}:
      match inside:
        case True{}:
          {==}
        case False{}:
          {==}
    case Nonnegative{n}:
      match inside:
        case True{}:
          {==}
        case False{}:
          {==}
    case Both{+a,+b}:
      %Equal.sym(S.Value,source(a,inside,p),wrapped(outcome(a,inside)),normalized(a,inside,p)) :
        {S.binary(S.And{},p,_,source(b,inside,p)) == wrapped(outcome(Both{a,b},inside)) : S.Value}
      %Equal.sym(S.Value,source(b,inside,p),wrapped(outcome(b,inside)),normalized(b,inside,p)) :
        {S.binary(S.And{},p,wrapped(outcome(a,inside)),_) == wrapped(outcome(Both{a,b},inside)) : S.Value}
      normal(True{},outcome(a,inside),outcome(b,inside),p)
    case Either{+a,+b}:
      %Equal.sym(S.Value,source(a,inside,p),wrapped(outcome(a,inside)),normalized(a,inside,p)) :
        {S.binary(S.Or{},p,_,source(b,inside,p)) == wrapped(outcome(Either{a,b},inside)) : S.Value}
      %Equal.sym(S.Value,source(b,inside,p),wrapped(outcome(b,inside)),normalized(b,inside,p)) :
        {S.binary(S.Or{},p,wrapped(outcome(a,inside)),_) == wrapped(outcome(Either{a,b},inside)) : S.Value}
      normal(False{},outcome(a,inside),outcome(b,inside),p)

def distribute(+conj: Bool, +x: Maybe<&2,Bool>, +y: Maybe<&2,Bool>, +k: Rest) ->
  {resume(wrapped(x), Bool.pick(Rest,conj,
    ContinueWith{resume(wrapped(y),k),resume(S.bit(False{}),k)},
    ContinueWith{resume(S.bit(True{}),k),resume(wrapped(y),k)})) ==
    resume(wrapped(join(conj,x,y)),k) : S.Value}:
  match conj x k:
    case True{} Some{True{}} _:
      {==}
    case True{} Some{False{}} _:
      {==}
    case True{} None{} Finish{}:
      {==}
    case True{} None{} Negate{}:
      {==}
    case True{} None{} ContinueWith{_,_}:
      {==}
    case True{} None{} Inverted{_,_}:
      {==}
    case False{} Some{True{}} _:
      {==}
    case False{} Some{False{}} _:
      {==}
    case False{} None{} Finish{}:
      {==}
    case False{} None{} Negate{}:
      {==}
    case False{} None{} ContinueWith{_,_}:
      {==}
    case False{} None{} Inverted{_,_}:
      {==}

def loaded(+checks: Nat, +order: Cmp, +k: Rest, +b: Bool) ->
  {load(checks,order,resume(S.bit(b),k)) ==
    resume(wrapped(needed(Cmp.is_lt(order),b)),k) : S.Value}:
  match checks order k:
    case 0n LT{} _:
      {==}
    case 0n EQ{} Finish{}:
      {==}
    case 0n EQ{} Negate{}:
      {==}
    case 0n EQ{} ContinueWith{_,_}:
      {==}
    case 0n EQ{} Inverted{_,_}:
      {==}
    case 0n GT{} Finish{}:
      {==}
    case 0n GT{} Negate{}:
      {==}
    case 0n GT{} ContinueWith{_,_}:
      {==}
    case 0n GT{} Inverted{_,_}:
      {==}
    case 1n+i LT{} _:
      {==}
    case 1n+i EQ{} Finish{}:
      {==}
    case 1n+i EQ{} Negate{}:
      {==}
    case 1n+i EQ{} ContinueWith{_,_}:
      {==}
    case 1n+i EQ{} Inverted{_,_}:
      {==}
    case 1n+i GT{} Finish{}:
      {==}
    case 1n+i GT{} Negate{}:
      {==}
    case 1n+i GT{} ContinueWith{_,_}:
      {==}
    case 1n+i GT{} Inverted{_,_}:
      {==}

def evaluated(t: Test, +order: Cmp, +checks: Nat, +k: Rest) ->
  {control(t,order,checks,k) == resume(wrapped(outcome(t,Cmp.is_lt(order))),k) : S.Value}:
  match t:
    case Given{b}:
      {==}
    case EqualTo{n,v}:
      loaded(checks,order,k,Nat.is_eq(n,v))
    case Differs{n,v}:
      loaded(checks,order,k,Nat.is_ne(n,v))
    case Negative{n}:
      loaded(checks,order,k,Cmp.is_lt(Z.compare(n,0n)))
    case BitAt{n,i,extra}:
      loaded(checks,order,k,seen(n,i,extra))
    case HighBit{n,i}:
      loaded(checks,order,k,high_seen(n,i))
    case Clear{n,bits,mask}:
      loaded(checks,order,k,Nat.is_eq(B.masked(bits,n,mask),0n))
    case Nonnegative{n}:
      loaded(checks,order,k,Cmp.is_ge(Z.compare(n,0n)))
    case Both{+a,+b}:
      +inside = Cmp.is_lt(order)
      %Equal.sym(S.Value,control(b,order,after(a,checks),k),resume(wrapped(outcome(b,inside)),k),evaluated(b,order,after(a,checks),k)) :
        {control(a,order,checks,ContinueWith{_,resume(S.bit(False{}),k)}) ==
          resume(wrapped(outcome(Both{a,b},inside)),k) : S.Value}
      +next : Rest = ContinueWith{resume(wrapped(outcome(b,inside)),k),resume(S.bit(False{}),k)}
      Equal.trans(S.Value,control(a,order,checks,next),resume(wrapped(outcome(a,inside)),next),
        resume(wrapped(outcome(Both{a,b},inside)),k),evaluated(a,order,checks,next),
        distribute(True{},outcome(a,inside),outcome(b,inside),k))
    case Either{+a,+b}:
      +inside = Cmp.is_lt(order)
      %Equal.sym(S.Value,control(b,order,after(a,checks),k),resume(wrapped(outcome(b,inside)),k),evaluated(b,order,after(a,checks),k)) :
        {control(a,order,checks,ContinueWith{resume(S.bit(True{}),k),_}) ==
          resume(wrapped(outcome(Either{a,b},inside)),k) : S.Value}
      +next : Rest = ContinueWith{resume(S.bit(True{}),k),resume(wrapped(outcome(b,inside)),k)}
      Equal.trans(S.Value,control(a,order,checks,next),resume(wrapped(outcome(a,inside)),next),
        resume(wrapped(outcome(Either{a,b},inside)),k),evaluated(a,order,checks,next),
        distribute(False{},outcome(a,inside),outcome(b,inside),k))

def resumed(+t: Test, +order: Cmp, +checks: Nat, +rest: Rest, +p: S.Policy) ->
  {control(t,order,checks,rest) == resume(source(t,Cmp.is_lt(order),p),rest) : S.Value}:
  +inside = Cmp.is_lt(order)
  %Equal.sym(S.Value,source(t,inside,p),wrapped(outcome(t,inside)),normalized(t,inside,p)) :
    {control(t,order,checks,rest) == resume(_,rest) : S.Value}
  evaluated(t,order,checks,rest)

def compiled(+t: Test, +order: Cmp, +checks: Nat, +p: S.Policy) ->
  {control(t,order,checks,Finish{}) == source(t,Cmp.is_lt(order),p) : S.Value}:
  resumed(t,order,checks,Finish{},p)

def stopped(+rest: Rest) -> {S.Fault{} == resume(S.Fault{},rest) : S.Value}:
  match rest:
    case Finish{}:
      {==}
    case Negate{}:
      {==}
    case ContinueWith{_,_}:
      {==}
    case Inverted{_,_}:
      {==}

# Comparisons do not use the arithmetic policy. Reuse an exact
# classification under the wrapping policy of compiled callers.
def present_as(+t: Test, +p: S.Policy) ->
  {source(t,True{},p) == S.bit(matches(t)) : S.Value}:
  %Equal.sym(S.Value,source(t,True{},p),wrapped(outcome(t,True{})),normalized(t,True{},p)) :
    {_ == S.bit(matches(t)) : S.Value}
  %normalized(t,True{},S.Exact{}) : {_ == S.bit(matches(t)) : S.Value}
  present(t)

# eqz followed by br_if selects the opposite continuation. Invalid
# conditions, including a failed earlier load, still fault.
def uninvert(+x: S.Value, +yes: S.Value, +no: S.Value) ->
  {resume(x,Inverted{no,yes}) == S.choose(x,yes,no) : S.Value}:
  match x:
    case S.Good{S.Bit{True{}}}:
      {==}
    case S.Good{S.Bit{False{}}}:
      {==}
    case S.Good{S.Word{w}}:
      {==}
    case S.Good{S.Int{w,n}}:
      {==}
    case S.Good{S.Float{w,n}}:
      {==}
    case S.Good{S.Limit{sign,n}}:
      {==}
    case S.Good{S.Power{n}}:
      {==}
    case S.Good{S.Flags{n}}:
      {==}
    case S.Good{S.Table{rows}}:
      {==}
    case S.Good{S.Row{cells}}:
      {==}
    case S.Good{S.PendingRow{cells}}:
      {==}
    case S.Good{S.EmptyRecord{}}:
      {==}
    case S.Good{S.Field{key,value,rest}}:
      {==}
    case S.Good{S.Buffer{start,xs}}:
      {==}
    case S.Good{S.View{i,j,d}}:
      {==}
    case S.Good{S.Pair{x,y}}:
      {==}
    case S.Fault{}:
      {==}

# For pure predicates all leaves are already available. No row check
# remains, and an optional final negation distributes into every exit.
def decision(+t: Test) ->
  {S.predicate(source(t,True{},S.Exact{})) == Some{matches(t)} : Maybe<&2,Bool>}:
  permitted(t,True{},{==})

def negative_decision(+t: Test) ->
  {S.predicate(S.invert(source(t,True{},S.Exact{}))) == Some{Bool.not(matches(t))} : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,source(t,True{},S.Exact{}),S.bit(matches(t)),present(t)) :
    {S.predicate(S.invert(_)) == Some{Bool.not(matches(t))} : Maybe<&2,Bool>}
  {==}
