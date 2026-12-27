import Base
import ./ArrayArgsText.bend as Text
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The compiled cc_prefix returns a word, which the caller saves in
# local 3. All other caller locals and the writer state survive the call.
def put(ls: W.Locals,st: W.State,n: Nat) -> W.Flow:
  W.Run{W.SetAt{3n,W.Long{n},ls},W.EmptyStack{},st}

def limited(other: Bool,c: Cmp,s: Cmp,+ls: W.Locals,+st: W.State,n: Nat) -> W.Flow:
  +zero = put(ls,st,0n)
  Bool.pick(W.Flow,other,zero,Bool.pick(W.Flow,Cmp.is_ge(c),
    Bool.pick(W.Flow,Cmp.is_le(s),put(ls,st,1n),put(ls,st,n)),zero))

def branch(variable: Bool,other: Bool,c: Cmp,+s: Cmp,+ls: W.Locals,+st: W.State,+n: Nat) -> W.Flow:
  +fallback = limited(other,c,s,ls,st,n)
  Bool.pick(W.Flow,Bool.not(variable),fallback,Bool.pick(W.Flow,Cmp.is_le(s),fallback,put(ls,st,n)))

def positive(+s: Cmp,+ls: W.Locals,+st: W.State,+n: Nat) ->
  {Bool.pick(W.Flow,Cmp.is_le(s),put(ls,st,1n),put(ls,st,n)) ==
    put(ls,st,Bool.pick(Nat,Cmp.is_gt(s),n,1n)) : W.Flow}:
  match s:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def fallback(+other: Bool,+c: Cmp,+s: Cmp,+ls: W.Locals,+st: W.State,+n: Nat) ->
  {limited(other,c,s,ls,st,n) == put(ls,st,Text.width(False{},other,Cmp.is_lt(c),Cmp.is_gt(s),n)) : W.Flow}:
  match other c:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: positive(s,ls,st,n)
    case False{} GT{}: positive(s,ls,st,n)

def checked(+variable: Bool,+other: Bool,+c: Cmp,+s: Cmp,+ls: W.Locals,+st: W.State,+n: Nat) ->
  {branch(variable,other,c,s,ls,st,n) ==
    put(ls,st,Text.width(variable,other,Cmp.is_lt(c),Cmp.is_gt(s),n)) : W.Flow}:
  match variable s:
    case False{} _: fallback(other,c,s,ls,st,n)
    case True{} LT{}: fallback(other,c,LT{},ls,st,n)
    case True{} EQ{}: fallback(other,c,EQ{},ls,st,n)
    case True{} GT{}: {==}

def access(+order: Cmp,live: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(order),live,W.Trap{}))

def prefix(+order: Cmp,+stored: Nat,count: Nat,+n: Nat,ls: W.Locals,st: W.State) -> W.Flow:
  access(order,branch(Nat.is_eq(stored,1n),Nat.is_ne(stored,2n),
    Z.compare(count,0n),Z.compare(n,0n),ls,st,n))

def passed(+order: Cmp,+stored: Nat,+count: Nat,+n: Nat,+ls: W.Locals,+st: W.State,
           valid: {order == LT{} : Cmp}) ->
  {prefix(order,stored,count,n,ls,st) == put(ls,st,Text.prefix(stored,count,n)) : W.Flow}:
  %Equal.sym(Cmp,order,LT{},valid) :
    {prefix(_,stored,count,n,ls,st) == put(ls,st,Text.prefix(stored,count,n)) : W.Flow}
  checked(Nat.is_eq(stored,1n),Nat.is_ne(stored,2n),Z.compare(count,0n),Z.compare(n,0n),ls,st,n)
