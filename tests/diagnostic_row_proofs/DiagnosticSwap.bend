import Base
import ./Wasm.bend as W
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Bits.bend as X
import ./Signed.bend as Z
import ./Fragments.bend as T
import ./DiagnosticCode.bend as Q
import ./DiagnosticAgreement.bend as A
import ./DiagnosticByte.bend as B
import ./DiagnosticLower.bend as L
import ./DiagnosticLoad.bend as R
import ./DiagnosticCandidate.bend as P

# In the fourth case fold the caller keeps the current byte live below
# the byte read from b[j-2]. Check all 34 instructions up to the update
# as a single piece, including the two dimension tests.
def locals(i: Nat,j: Nat,a: Nat,b: Nat,c: Nat,p: Nat,xs: List<&2,Nat>,ls: W.Locals) -> W.Locals:
  +prior : W.Locals = W.SetAt{29n,W.Small{b},W.SetAt{30n,W.Small{c},ls}}
  +row : W.Locals = W.SetAt{9n,W.Long{i},W.SetAt{28n,W.Small{a},prior}}
  B.args(B.PriorB{},j,p,xs,row)

def observed(i: Nat,j: Nat,a: Nat,b: Nat,c: Nat,p: Nat,xs: List<&2,Nat>,ls: W.Locals,rows: W.WordSpans,m: Nat) -> S.Value:
  +start : W.Flow = W.Run{locals(i,j,a,b,c,p,xs,ls),W.EmptyStack{},B.state(rows)}
  A.eligible(W.limited_in(Q.select(Q.transpose(),0n,34n),start,m,10n,3120n))

def both(a: Nat,b: Nat,c: Nat,d: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_ne(a,d)),S.bit(False{}),S.choose(S.bit(Nat.is_ne(b,c)),S.bit(False{}),S.bit(True{})))

def fold(+a: Nat,+b: Nat,+c: Nat,+x: Nat) -> S.Value:
  +ordinary = both(a,b,c,x)
  +lower = both(a,b,c,X.low(8n,S.sum(32n,x,32n)))
  S.choose(S.bit(Nat.is_lt(x,65n)),ordinary,S.choose(S.bit(Nat.is_gt(x,90n)),ordinary,lower))

def read(+j: Nat,+xs: List<&2,Nat>,a: Nat,b: Nat,c: Nat) -> S.Value:
  +size = S.count(xs)
  +ok = S.choose(S.bit(Nat.is_lt(j,size)),fold(a,b,c,W.byte(xs,j)),S.Fault{})
  S.choose(S.bit(Nat.is_ge(j,size)),S.Fault{},ok)

def check(i: Cmp,j: Cmp,yes: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_le(i)),S.bit(False{}),S.choose(S.bit(Cmp.is_le(j)),S.bit(False{}),yes))

def path(+i: Nat,+j: Nat,+a: Nat,+b: Nat,+c: Nat,p: Nat,+xs: List<&2,Nat>,ls: W.Locals,rows: W.WordSpans,m: Nat) ->
  {observed(i,j,a,b,c,p,xs,ls,rows,m) ==
   check(Z.compare(i,1n),Z.compare(2n+j,1n),read(P.slot(R.Prev2{},j),xs,a,b,c)) : S.Value}: {==}

def same(+x: Bool,+y: Bool) ->
  {S.choose(S.bit(Bool.not(x)),S.bit(False{}),S.choose(S.bit(Bool.not(y)),S.bit(False{}),S.bit(True{}))) ==
   S.choose(S.bit(x),S.bit(y),S.bit(False{})) : S.Value}:
  match x y:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def select(first: Bool,second: Bool,+a: Nat,+b: Nat,+c: Nat,+x: Nat,+y: Nat) ->
  {S.choose(S.bit(first),both(a,b,c,x),S.choose(S.bit(second),both(a,b,c,x),both(a,b,c,y))) ==
   A.pair(a,b,c,S.word(Bool.pick(Nat,first,x,Bool.pick(Nat,second,x,y)))) : S.Value}:
  match first second:
    case True{} _: same(Nat.is_eq(a,x),Nat.is_eq(b,c))
    case False{} True{}: same(Nat.is_eq(a,x),Nat.is_eq(b,c))
    case False{} False{}: same(Nat.is_eq(a,y),Nat.is_eq(b,c))

def folded(+a: Nat,+b: Nat,+c: Nat,+x: Nat,+m: Nat) ->
  {fold(a,b,c,x) == A.pair(a,b,c,L.folded(x,m)) : S.Value}:
  %Equal.sym(S.Value,L.folded(x,m),S.word(A.folded(x)),A.byte(x,m)) :
    {fold(a,b,c,x) == A.pair(a,b,c,_) : S.Value}
  select(Nat.is_lt(x,65n),Nat.is_gt(x,90n),a,b,c,x,X.low(8n,S.sum(32n,x,32n)))

def index(+j: Nat,+xs: List<&2,Nat>,+a: Nat,+b: Nat,+c: Nat,+m: Nat,
          +fit: {Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {read(P.slot(R.Prev2{},j),xs,a,b,c) == A.pair(a,b,c,L.folded(W.byte(xs,j),m)) : S.Value}:
  +size = S.count(xs)
  +x = W.byte(xs,j)
  +answer = A.pair(a,b,c,L.folded(x,m))
  %Equal.sym(Nat,P.slot(R.Prev2{},j),j,P.predecessor(R.Prev2{},j)) :
    {read(_,xs,a,b,c) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_ge(j,size),False{},B.below(j,size,fit)) :
    {S.choose(S.bit(_),S.Fault{},S.choose(S.bit(Nat.is_lt(j,size)),fold(a,b,c,x),S.Fault{})) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,size),True{},fit) :
    {S.choose(S.bit(_),fold(a,b,c,x),S.Fault{}) == answer : S.Value}
  folded(a,b,c,x,m)

def env(i: Nat,j: Nat,a: Nat,b: Nat,c: Nat,xs: List<&2,Nat>) -> G.Env:
  G.Bind{10n,S.word(i),G.Bind{12n,S.word(a),G.Bind{13n,S.word(b),G.Bind{15n,S.word(c),B.env(B.PriorB{},j,xs)}}}}

def guard(i: Cmp,j: Cmp,a: Nat,b: Nat,c: Nat,x: S.Value,+m: Nat) -> S.Value:
  +gate = S.binary(S.And{},S.Modulo{m},S.bit(Cmp.is_gt(i)),S.bit(Cmp.is_gt(j)))
  +compare = S.binary(S.And{},S.Modulo{m},gate,S.binary(S.Eq{},S.Modulo{m},S.word(a),x))
  S.binary(S.And{},S.Modulo{m},compare,S.bit(Nat.is_eq(b,c)))

def dimensions(+i: Cmp,+j: Cmp,+a: Nat,+b: Nat,+c: Nat,+x: S.Value,m: Nat) ->
  {check(i,j,A.pair(a,b,c,x)) == guard(i,j,a,b,c,x,m) : S.Value}:
  match i j:
    case LT{} _: {==}
    case EQ{} _: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def older(+i: Nat,+j: Nat,+a: Nat,+b: Nat,+c: Nat,+xs: List<&2,Nat>,+m: Nat,
          +fit: {Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {G.eval(T.guard(),env(i,j,a,b,c,xs),S.Modulo{m}) ==
   guard(Z.compare(i,1n),Z.compare(2n+j,1n),a,b,c,L.folded(W.byte(xs,j),m),m) : S.Value}:
  +scope = env(i,j,a,b,c,xs)
  +u = Z.compare(i,1n)
  +v = Z.compare(2n+j,1n)
  +actual = guard(u,v,a,b,c,L.folded(W.byte(xs,j),m),m)
  %Equal.sym(Nat,P.slot(R.Prev2{},j),j,P.predecessor(R.Prev2{},j)) :
    {guard(u,v,a,b,c,B.call(B.byte(_,xs),scope,m),m) == actual : S.Value}
  %Equal.sym(S.Value,B.byte(j,xs),S.word(W.byte(xs,j)),B.get(j,xs,fit)) :
    {guard(u,v,a,b,c,B.call(_,scope,m),m) == actual : S.Value}
  {==}

def crossing(+i: Nat,+j: Nat,+a: Nat,+b: Nat,+c: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+rows: W.WordSpans,
             +m: Nat,+fit: {Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {observed(i,j,a,b,c,p,xs,ls,rows,m) == G.eval(T.guard(),env(i,j,a,b,c,xs),S.Modulo{m}) : S.Value}:
  +u = Z.compare(i,1n)
  +v = Z.compare(2n+j,1n)
  +input = observed(i,j,a,b,c,p,xs,ls,rows,m)
  +source = G.eval(T.guard(),env(i,j,a,b,c,xs),S.Modulo{m})
  +selected = read(P.slot(R.Prev2{},j),xs,a,b,c)
  +x = L.folded(W.byte(xs,j),m)
  %Equal.sym(S.Value,input,check(u,v,selected),path(i,j,a,b,c,p,xs,ls,rows,m)) :
    {_ == source : S.Value}
  %Equal.sym(S.Value,source,guard(u,v,a,b,c,x,m),older(i,j,a,b,c,xs,m,fit)) :
    {check(u,v,selected) == _ : S.Value}
  %Equal.sym(S.Value,selected,A.pair(a,b,c,x),index(j,xs,a,b,c,m,fit)) :
    {check(u,v,_) == guard(u,v,a,b,c,x,m) : S.Value}
  dimensions(u,v,a,b,c,x,m)

# Without a predecessor the read must be bypassed. Omit the pointer
# and all byte locals entirely from these two initial environments.
def unavailable(i: Nat,j: Nat,rows: W.WordSpans,m: Nat) -> S.Value:
  +ls : W.Locals = W.SetAt{9n,W.Long{i},W.SetAt{13n,W.Long{j},W.BaseLocals{}}}
  +start : W.Flow = W.Run{ls,W.EmptyStack{},B.state(rows)}
  A.eligible(W.limited_in(Q.select(Q.transpose(),0n,34n),start,m,10n,3120n))

def first_row(j: Nat,rows: W.WordSpans,+m: Nat) ->
  {unavailable(1n,j,rows,m) == G.eval(T.guard(),G.Bind{10n,S.word(1n),G.EmptyEnv{}},S.Modulo{m}) : S.Value}: {==}

def first_column(rows: W.WordSpans,+m: Nat) ->
  {unavailable(2n,1n,rows,m) ==
   G.eval(T.guard(),G.Bind{10n,S.word(2n),G.Bind{14n,S.word(1n),G.EmptyEnv{}}},S.Modulo{m}) : S.Value}: {==}
