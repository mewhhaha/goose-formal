import Base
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

# Keep the token read separate from the two node constructors. The
# checked variant inserts the independently declared call contracts.
def tree(checks: Bool) -> G.Expr:
  Bool.pick(G.Expr,checks,K.enforce(C.tree(),R.rules()),C.tree())

def consume(expr: G.Expr, inputs: G.Env, mode: S.Policy, value: S.Value) -> S.Value:
  match expr:
    case G.Block{G.Let{slot,_,tail}}:
      S.bind(value,+t => G.execute(tail,G.Bind{slot,t,inputs},mode))
    case _: S.Fault{}

def body(xs: List<&2,List<&2,Nat>>, syms: List<&2,List<&2,Nat>>, tok: Nat, sym: Nat, field: Nat,
         mode: S.Policy, checks: Bool, value: S.Value) -> S.Value:
  consume(tree(checks),C.inputs(xs,syms,tok,sym,field),mode,value)

def more(syms: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{11n,S.Table{syms},S.EmptyRecord{}}

def edits(+mode: S.Policy, t: Nat, sym: Nat) -> List<&2,N.Edit>:
  [N.Write{11n,S.cast32(mode,S.word(sym))},N.Write{13n,S.word(1n)},N.Write{0n,S.word(t)}]

def identifier(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool, +t: Nat, +sym: Nat) -> S.Value:
  valid = S.choose(S.bit(N.valid(t)),S.bit(N.valid(sym)),S.bit(False{}))
  P.check(checks,valid,P.begin(xs,extra,edits(mode,t,sym),P.create(xs,mode,checks,17n,t)))

def join(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool, +field: Nat, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),P.owner(S.Table{xs},extra),4n),+p =>
      S.bind(S.first(out),+id =>
        S.bind(J.create(p,21n,S.cast32(mode,S.word(field)),P.allow(checks,S.bit(N.valid(field)))),+node =>
          S.chain(S.update(S.second(node),p,4n),+q => S.bind(S.first(node),+i =>
            N.edits([N.Write{7n,S.cast32(mode,id)}],i,q)))))))

def frame(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool, +t: Nat, +sym: Nat, +field: Nat) -> S.Value:
  join(xs,extra,mode,checks,field,identifier(xs,extra,mode,checks,t,sym))

def needs(t: Nat, sym: Nat) -> S.Value:
  S.choose(S.bit(N.valid(t)),S.bit(N.valid(sym)),S.bit(False{}))

def first(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool, +t: Nat, +sym: Nat,
          ct: J.cast(mode,t), cs: J.cast(mode,sym), na: P.accepted(checks,S.bit(N.valid(t))),
          ia: P.accepted(checks,needs(t,sym))) ->
  {identifier(xs,extra,mode,checks,t,sym) == N.result(xs,L.ident(t,sym)) : S.Value}:
  +id = L.ident(t,sym)
  +empty = N.empty(17n,t)
  +changes = edits(mode,t,sym)
  +call = P.create(xs,mode,checks,17n,t)
  %Equal.sym(S.Value,P.allow(checks,needs(t,sym)),S.bit(True{}),ia) :
    {S.choose(_,P.begin(xs,extra,changes,call),S.Fault{}) == N.result(xs,id) : S.Value}
  %Equal.sym(S.Value,call,N.result(xs,empty),P.initial(xs,mode,checks,17n,t,ct,na)) :
    {P.begin(xs,extra,changes,_) == N.result(xs,id) : S.Value}
  Equal.trans(S.Value,P.begin(xs,extra,changes,N.result(xs,empty)),N.run(xs,empty,changes),N.result(xs,id),
    P.detach(xs,extra,empty,changes),N.set_variable(xs,t,sym,S.cast32(mode,S.word(sym)),cs))

def second(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool, +field: Nat, +index: Nat,
           cf: J.cast(mode,field), ci: J.cast(mode,index), fa: P.accepted(checks,S.bit(N.valid(field)))) ->
  {P.begin(xs,extra,[N.Write{7n,S.cast32(mode,S.word(index))}],P.create(xs,mode,checks,21n,field)) ==
   N.result(xs,L.member(field,index)) : S.Value}:
  +empty = N.empty(21n,field)
  +v = S.cast32(mode,S.word(index))
  +changes : List<&2,N.Edit> = [N.Write{7n,v}]
  +row = L.member(field,index)
  %Equal.sym(S.Value,P.create(xs,mode,checks,21n,field),N.result(xs,empty),
    P.initial(xs,mode,checks,21n,field,cf,fa)) :
    {P.begin(xs,extra,changes,_) == N.result(xs,row) : S.Value}
  Equal.trans(S.Value,P.begin(xs,extra,changes,N.result(xs,empty)),N.run(xs,empty,changes),N.result(xs,row),
    P.detach(xs,extra,empty,changes),N.step(xs,empty,row,7n,v,B.low(32n,index),Nil{},ci,{==}))

def built(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +mode: S.Policy, +checks: Bool,
          +t: Nat, +sym: Nat, +field: Nat, ct: J.cast(mode,t), cs: J.cast(mode,sym),
          cf: J.cast(mode,field), ci: J.cast(mode,S.rows(xs)), na: P.accepted(checks,S.bit(N.valid(t))),
          ia: P.accepted(checks,needs(t,sym)), fa: P.accepted(checks,S.bit(N.valid(field)))) ->
  {frame(xs,extra,mode,checks,t,sym,field) == S.Good{L.answer(xs,t,sym,field)} : S.Value}:
  +id = L.ident(t,sym)
  +ys = S.extend_cells(xs,id)
  +i = S.rows(xs)
  +row = L.member(field,i)
  %Equal.sym(S.Value,identifier(xs,extra,mode,checks,t,sym),N.result(xs,id),
    first(xs,extra,mode,checks,t,sym,ct,cs,na,ia)) :
    {join(xs,extra,mode,checks,field,_) == S.Good{L.answer(xs,t,sym,field)} : S.Value}
  %J.length(xs,id) :
    {join(xs,extra,mode,checks,field,N.result(xs,id)) ==
     S.Good{S.Pair{S.Word{_},S.Table{S.extend_cells(ys,row)}}} : S.Value}
  second(ys,extra,mode,checks,field,i,cf,ci,fa)

def active(+a: Bool, +b: Bool, first: {S.bit(a) == S.bit(True{}) : S.Value},
           second: {S.bit(b) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,S.bit(a),S.bit(True{}),first) :
    {S.choose(_,S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}
  second

def entry(+ok: Bool, t: Nat, sym: Nat, field: Nat, id: Nat) -> S.Value:
  S.choose(S.bit(ok),J.checks(t,sym,field,id),S.bit(False{}))

def established(+xs: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +tok: Nat, +sym: Nat, +field: Nat, +t: Nat,
             +ok: Bool, +checks: Bool, access: {S.bit(ok) == S.bit(True{}) : S.Value},
             +ct: {S.bit(N.valid(t)) == S.bit(True{}) : S.Value},
             +cs: {S.bit(N.valid(sym)) == S.bit(True{}) : S.Value},
             +cf: {S.bit(N.valid(field)) == S.bit(True{}) : S.Value}, ci: N.fits(S.rows(xs)),
             taken: {body(xs,syms,tok,sym,field,S.Exact{},checks,S.word(t)) ==
                     frame(xs,more(syms),S.Exact{},checks,t,sym,field) : S.Value}) ->
  {body(xs,syms,tok,sym,field,S.Exact{},checks,S.within(ok,S.word(t))) == S.Good{L.answer(xs,t,sym,field)} : S.Value}:
  +i = S.rows(xs)
  %Equal.sym(S.Value,S.within(ok,S.word(t)),S.word(t),N.accept(ok,t,T.yes(S.bit(ok),access))) :
    {body(xs,syms,tok,sym,field,S.Exact{},checks,_) == S.Good{L.answer(xs,t,sym,field)} : S.Value}
  Equal.trans(S.Value,body(xs,syms,tok,sym,field,S.Exact{},checks,S.word(t)),
    frame(xs,more(syms),S.Exact{},checks,t,sym,field),S.Good{L.answer(xs,t,sym,field)},taken,
    built(xs,more(syms),S.Exact{},checks,t,sym,field,N.cast(t,ct),N.cast(sym,cs),N.cast(field,cf),N.cast(i,ci),
      P.valid(checks,S.bit(N.valid(t)),ct),P.valid(checks,needs(t,sym),active(N.valid(t),N.valid(sym),ct,cs)),
      P.valid(checks,S.bit(N.valid(field)),cf)))

def admitted(+xs: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +tok: Nat, +sym: Nat, +field: Nat, +t: Nat,
             +ok: Bool, +checks: Bool, access: {S.bit(ok) == S.bit(True{}) : S.Value},
             permissions: N.fits(t) & N.fits(sym) & N.fits(field) & N.fits(S.rows(xs)),
             taken: {body(xs,syms,tok,sym,field,S.Exact{},checks,S.word(t)) ==
                     frame(xs,more(syms),S.Exact{},checks,t,sym,field) : S.Value}) ->
  {body(xs,syms,tok,sym,field,S.Exact{},checks,S.within(ok,S.word(t))) == S.Good{L.answer(xs,t,sym,field)} : S.Value}:
  (ct,others) = permissions
  (cs,pair) = others
  (cf,ci) = pair
  established(xs,syms,tok,sym,field,t,ok,checks,access,ct,cs,cf,ci,taken)

def verified(+xs: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +tok: Nat, +sym: Nat, +field: Nat, +t: Nat,
             +ok: Bool, +checks: Bool, +allowed: {entry(ok,t,sym,field,S.rows(xs)) == S.bit(True{}) : S.Value},
             taken: {body(xs,syms,tok,sym,field,S.Exact{},checks,S.word(t)) ==
                     frame(xs,more(syms),S.Exact{},checks,t,sym,field) : S.Value}) ->
  {body(xs,syms,tok,sym,field,S.Exact{},checks,S.within(ok,S.word(t))) == S.Good{L.answer(xs,t,sym,field)} : S.Value}:
  +i = S.rows(xs)
  +rest = J.checks(t,sym,field,i)
  access = N.left(ok,rest,allowed)
  admitted(xs,syms,tok,sym,field,t,ok,checks,access,J.bounds(t,sym,field,i,N.right(ok,rest,allowed)),taken)

def guard(+v: Bool, +t: Nat, +sym: Nat, +field: Nat, +i: Nat) -> S.Value:
  +token = S.within(v,S.word(t))
  fit = S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),token)),token)
  rest = S.choose(S.bit(N.valid(sym)),S.choose(S.bit(N.valid(field)),S.bit(N.valid(i)),S.bit(False{})),S.bit(False{}))
  S.choose(S.bit(v),S.binary(S.And{},S.Exact{},fit,rest),S.bit(False{}))

def permission(+v: Bool, +t: Nat, +sym: Nat, +field: Nat, +i: Nat,
               proof: {guard(v,t,sym,field,i) == S.bit(True{}) : S.Value}) ->
  {entry(v,t,sym,field,i) == S.bit(True{}) : S.Value}:
  match v:
    case True{}: proof
    case False{}: proof

def L.frame_field(xs,syms,tok,sym,field,ok):
  +syms = syms
  +sym = sym
  +xs = xs
  +field = field
  +v = Nat.is_lt(sym,S.rows(syms))
  +t = L.name(syms,sym)
  verified(xs,syms,tok,sym,field,t,v,False{},permission(v,t,sym,field,S.rows(xs),ok),{==})

def Safety.total(xs,syms,tok,sym,field,ok):
  +xs = xs
  +syms = syms
  +sym = sym
  +field = field
  (L.answer(xs,L.name(syms,sym),sym,field),L.frame_field(xs,syms,tok,sym,field,ok))

def Safety.satisfiable():
  (Nil{},([[4n]],(0n,(0n,(7n,{==})))))

def Safety.calls(xs,syms,tok,sym,field,ok):
  +xs = xs
  +syms = syms
  +tok = tok
  +sym = sym
  +field = field
  +ok = ok
  +t = L.name(syms,sym)
  +v = Nat.is_lt(sym,S.rows(syms))
  +val = S.within(v,S.word(t))
  Equal.trans(S.Value,body(xs,syms,tok,sym,field,S.Exact{},True{},val),S.Good{L.answer(xs,t,sym,field)},
    body(xs,syms,tok,sym,field,S.Exact{},False{},val),verified(xs,syms,tok,sym,field,t,v,True{},permission(v,t,sym,field,S.rows(xs),ok),{==}),
    Equal.sym(S.Value,body(xs,syms,tok,sym,field,S.Exact{},False{},val),S.Good{L.answer(xs,t,sym,field)},
      L.frame_field(xs,syms,tok,sym,field,ok)))
