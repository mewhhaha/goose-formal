import Base
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./NodeLinks.bend as J
import ./NodeProjection.bend as P
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as R
import ./Token.bend as T

# Preserve the order of the let bindings. A failed type lookup must
# propagate even when the unary branch ignores the selected operator.
def tree(checks: Bool) -> G.Expr:
  Bool.pick(G.Expr,checks,K.enforce(C.tree(),R.rules()),C.tree())

def consume(expr: G.Expr, inputs: G.Env, mode: S.Policy, value: S.Value) -> S.Value:
  match expr:
    case G.Block{G.Let{_,_,G.Let{slot,_,tail}}}:
      S.bind(value,+a => G.execute(tail,G.Bind{slot,a,inputs},mode))
    case _: S.Fault{}

def body(xs: List<&2,List<&2,Nat>>, types: List<&2,List<&2,Nat>>, op: Nat, l: Nat, r: Nat, field: Nat, t: Nat,
         mode: S.Policy, checks: Bool, value: S.Value) -> S.Value:
  consume(tree(checks),C.inputs(xs,types,op,l,r,field,t),mode,value)

def more(types: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{5n,S.Table{types},S.EmptyRecord{}}

def select(eq: Bool, inside: Bool, k: Nat, op: Nat) -> S.Value:
  item = S.within(inside,S.word(k))
  ref = S.choose(S.bit(eq),S.binary(S.Eq{},S.Exact{},item,S.word(7n)),S.bit(False{}))
  S.choose(ref,S.word(19n),S.word(op))

def choice(flag: Bool, +op: Nat) ->
  {S.choose(S.bit(flag),S.word(19n),S.word(op)) == S.word(Bool.pick(Nat,flag,19n,op)) : S.Value}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def operator(+eq: Bool, +inside: Bool, +k: Nat, +op: Nat) ->
  {select(eq,inside,k,op) ==
   S.within(Bool.or(Bool.not(eq),inside),S.word(Bool.pick(Nat,Bool.and(eq,Nat.is_eq(k,7n)),19n,op))) : S.Value}:
  match eq inside:
    case True{} True{}: choice(Nat.is_eq(k,7n),op)
    case True{} False{}: {==}
    case False{} _: {==}

def one(mode: S.Policy, l: Nat) -> List<&2,N.Edit>:
  [N.Write{7n,S.cast32(mode,S.word(l))},N.Write{0n,S.word(22n)}]

def two(+mode: S.Policy, a: Nat, l: Nat, r: Nat) -> List<&2,N.Edit>:
  [N.Write{7n,S.cast32(mode,S.word(l))},N.Write{8n,S.cast32(mode,S.word(r))},N.Write{0n,S.word(a)}]

def needs(t: Nat, l: Nat, r: Nat) -> S.Value:
  pair = S.choose(S.bit(N.valid(l)),S.bit(N.valid(r)),S.bit(False{}))
  S.choose(S.bit(N.valid(t)),pair,S.bit(False{}))

def branch(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool,
           neg: Bool, a: Nat, +l: Nat, +r: Nat, +t: Nat) -> S.Value:
  S.choose(S.bit(neg),
    P.begin(xs,extra,one(mode,l),P.create(xs,mode,checks,18n,t)),
    P.check(checks,needs(t,l,r),P.begin(xs,extra,two(mode,a,l,r),P.create(xs,mode,checks,19n,t))))

def set_unary(+xs: List<&2,List<&2,Nat>>, +t: Nat, +l: Nat, +x: S.Value,
              lv: {x == S.word(B.low(32n,l)) : S.Value}) ->
  {N.run(xs,N.empty(18n,t),[N.Write{7n,x},N.Write{0n,S.word(22n)}]) ==
   N.result(xs,L.unary(t,l,22n)) : S.Value}:
  +first = L.unary(t,l,0n)
  +last = L.unary(t,l,22n)
  +op : N.Edit = N.Write{0n,S.word(22n)}
  %Equal.sym(S.Value,N.run(xs,N.empty(18n,t),[N.Write{7n,x},op]),N.run(xs,first,[op]),
    N.step(xs,N.empty(18n,t),first,7n,x,B.low(32n,l),[op],lv,{==})) :
    {_ == N.result(xs,last) : S.Value}
  N.step(xs,first,last,0n,S.word(22n),22n,Nil{},{==},{==})

def unary(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool, +l: Nat, +t: Nat,
          ct: J.cast(mode,t), cl: J.cast(mode,l), ok: P.accepted(checks,S.bit(N.valid(t)))) ->
  {P.begin(xs,extra,one(mode,l),P.create(xs,mode,checks,18n,t)) == N.result(xs,L.unary(t,l,22n)) : S.Value}:
  +empty = N.empty(18n,t)
  +changes = one(mode,l)
  +row = L.unary(t,l,22n)
  %Equal.sym(S.Value,P.create(xs,mode,checks,18n,t),N.result(xs,empty),P.initial(xs,mode,checks,18n,t,ct,ok)) :
    {P.begin(xs,extra,changes,_) == N.result(xs,row) : S.Value}
  Equal.trans(S.Value,P.begin(xs,extra,changes,N.result(xs,empty)),N.run(xs,empty,changes),N.result(xs,row),
    P.detach(xs,extra,empty,changes),set_unary(xs,t,l,S.cast32(mode,S.word(l)),cl))

def binary(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool,
           +a: Nat, +l: Nat, +r: Nat, +t: Nat,
           ct: J.cast(mode,t), cl: J.cast(mode,l), cr: J.cast(mode,r), ok: P.accepted(checks,S.bit(N.valid(t))),
           allow: P.accepted(checks,needs(t,l,r))) ->
  {P.check(checks,needs(t,l,r),P.begin(xs,extra,two(mode,a,l,r),P.create(xs,mode,checks,19n,t))) ==
   N.result(xs,N.binary(t,a,l,N.low(r))) : S.Value}:
  +row = N.binary(t,a,l,N.low(r))
  +empty = N.empty(19n,t)
  +changes = two(mode,a,l,r)
  +call = P.create(xs,mode,checks,19n,t)
  %Equal.sym(S.Value,P.allow(checks,needs(t,l,r)),S.bit(True{}),allow) :
    {S.choose(_,P.begin(xs,extra,changes,call),S.Fault{}) == N.result(xs,row) : S.Value}
  %Equal.sym(S.Value,call,N.result(xs,empty),P.initial(xs,mode,checks,19n,t,ct,ok)) :
    {P.begin(xs,extra,changes,_) == N.result(xs,row) : S.Value}
  Equal.trans(S.Value,P.begin(xs,extra,changes,N.result(xs,empty)),N.run(xs,empty,changes),N.result(xs,row),
    P.detach(xs,extra,empty,changes),N.set_binary(xs,a,l,r,t,S.cast32(mode,S.word(l)),S.cast32(mode,S.word(r)),cl,cr))

def rights(neg: Bool, r: Nat) -> S.Value:
  S.choose(S.bit(neg),S.bit(True{}),S.bit(N.valid(r)))

def safe(neg: Bool, t: Nat, l: Nat, r: Nat) -> S.Value:
  pair = S.choose(S.bit(N.valid(l)),rights(neg,r),S.bit(False{}))
  S.choose(S.bit(N.valid(t)),pair,S.bit(False{}))

def finish(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +checks: Bool, +neg: Bool,
                +a: Nat, +l: Nat, +r: Nat, +t: Nat,
                ct: N.fits(t), cl: N.fits(l), cr: {rights(neg,r) == S.bit(True{}) : S.Value},
                tk: P.accepted(checks,S.bit(N.valid(t))), ok: {safe(neg,t,l,r) == S.bit(True{}) : S.Value}) ->
  {branch(xs,extra,S.Exact{},checks,neg,a,l,r,t) ==
   N.result(xs,Bool.pick(List<&2,S.Cell>,neg,L.unary(t,l,22n),N.binary(t,a,l,N.low(r)))) : S.Value}:
  match neg:
    case True{}:
      unary(xs,extra,S.Exact{},checks,l,t,N.cast(t,ct),N.cast(l,cl),tk)
    case False{}:
      binary(xs,extra,S.Exact{},checks,a,l,r,t,N.cast(t,ct),N.cast(l,cl),N.cast(r,cr),tk,
        P.valid(checks,needs(t,l,r),ok))

def constructed(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +checks: Bool, +neg: Bool,
                +a: Nat, +l: Nat, +r: Nat, +t: Nat,
                +ok: {safe(neg,t,l,r) == S.bit(True{}) : S.Value}) ->
  {branch(xs,extra,S.Exact{},checks,neg,a,l,r,t) ==
   N.result(xs,Bool.pick(List<&2,S.Cell>,neg,L.unary(t,l,22n),N.binary(t,a,l,N.low(r)))) : S.Value}:
  +pair = S.choose(S.bit(N.valid(l)),rights(neg,r),S.bit(False{}))
  +ct = N.left(N.valid(t),pair,ok)
  +both = N.right(N.valid(t),pair,ok)
  cl = N.left(N.valid(l),rights(neg,r),both)
  cr = N.right(N.valid(l),rights(neg,r),both)
  tk = P.valid(checks,S.bit(N.valid(t)),ct)
  finish(xs,extra,checks,neg,a,l,r,t,ct,cl,cr,tk,ok)

def gate(+eq: Bool, +inside: Bool, t: Nat, l: Nat, +r: Nat) -> S.Value:
  test = S.choose(S.bit(Bool.not(eq)),S.bit(True{}),S.bit(inside))
  S.binary(S.And{},S.Exact{},test,safe(Cmp.is_lt(Z.compare(r,0n)),t,l,r))

def permit(+eq: Bool, +inside: Bool, +t: Nat, +l: Nat, +r: Nat,
           ok: {gate(eq,inside,t,l,r) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(Bool.or(Bool.not(eq),inside)),safe(Cmp.is_lt(Z.compare(r,0n)),t,l,r),S.bit(False{})) ==
   S.bit(True{}) : S.Value}:
  match eq:
    case True{}: ok
    case False{}: ok

def verified(+xs: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +op: Nat, +l: Nat, +r: Nat,
             +field: Nat, +t: Nat, +eq: Bool, +inside: Bool, +k: Nat, +checks: Bool,
             ok: {gate(eq,inside,t,l,r) == S.bit(True{}) : S.Value},
             taken: @+a:Nat -> {body(xs,types,op,l,r,field,t,S.Exact{},checks,S.word(a)) ==
               branch(xs,more(types),S.Exact{},checks,Cmp.is_lt(Z.compare(r,0n)),a,l,r,t) : S.Value}) ->
  {body(xs,types,op,l,r,field,t,S.Exact{},checks,select(eq,inside,k,op)) ==
   N.result(xs,L.row(Bool.pick(Nat,Bool.and(eq,Nat.is_eq(k,7n)),19n,op),l,r,t)) : S.Value}:
  +a = Bool.pick(Nat,Bool.and(eq,Nat.is_eq(k,7n)),19n,op)
  +out = N.result(xs,L.row(a,l,r,t))
  +enabled = Bool.or(Bool.not(eq),inside)
  +neg = Cmp.is_lt(Z.compare(r,0n))
  +perm = permit(eq,inside,t,l,r,ok)
  valid = N.left(enabled,safe(neg,t,l,r),perm)
  args = N.right(enabled,safe(neg,t,l,r),perm)
  %Equal.sym(S.Value,select(eq,inside,k,op),S.within(enabled,S.word(a)),operator(eq,inside,k,op)) :
    {body(xs,types,op,l,r,field,t,S.Exact{},checks,_) == out : S.Value}
  %Equal.sym(S.Value,S.within(enabled,S.word(a)),S.word(a),N.accept(enabled,a,T.yes(S.bit(enabled),valid))) :
    {body(xs,types,op,l,r,field,t,S.Exact{},checks,_) == out : S.Value}
  Equal.trans(S.Value,body(xs,types,op,l,r,field,t,S.Exact{},checks,S.word(a)),
    branch(xs,more(types),S.Exact{},checks,neg,a,l,r,t),out,taken(a),
    constructed(xs,more(types),checks,neg,a,l,r,t,args))

def L.leaf(xs,types,op,l,r,field,t,ok):
  +op = op
  +types = types
  +field = field
  verified(xs,types,op,l,r,field,t,Nat.is_eq(op,37n),Nat.is_lt(field,S.rows(types)),L.kind(types,field),
    False{},ok,+a => {==})

def Safety.total(xs,types,op,l,r,field,t,ok):
  +xs = xs
  +types = types
  +op = op
  +l = l
  +r = r
  +field = field
  +t = t
  (N.answer(xs,L.row(L.actual(op,L.kind(types,field)),l,r,t)),L.leaf(xs,types,op,l,r,field,t,ok))

def Safety.satisfiable():
  (Nil{},(Nil{},(0n,(1n,(0n,(0n,(2n,{==})))))))

def Safety.calls(xs,types,op,l,r,field,t,ok):
  +xs = xs
  +types = types
  +op = op
  +l = l
  +r = r
  +field = field
  +t = t
  +ok = ok
  +eq = Nat.is_eq(op,37n)
  +inside = Nat.is_lt(field,S.rows(types))
  +k = L.kind(types,field)
  +value = select(eq,inside,k,op)
  +out = N.result(xs,L.row(L.actual(op,k),l,r,t))
  Equal.trans(S.Value,body(xs,types,op,l,r,field,t,S.Exact{},True{},value),out,
    body(xs,types,op,l,r,field,t,S.Exact{},False{},value),
    verified(xs,types,op,l,r,field,t,eq,inside,k,True{},ok,+a => {==}),
    Equal.sym(S.Value,body(xs,types,op,l,r,field,t,S.Exact{},False{},value),out,L.leaf(xs,types,op,l,r,field,t,ok)))
