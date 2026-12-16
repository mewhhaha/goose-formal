import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./NodeWrites.bend as N
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety

# A second constructor runs before the first row receives its left link.
# Preserve the second row, including its distinct name token.
def both(xs: List<&2,List<&2,Nat>>, a: List<&2,S.Cell>, b: List<&2,S.Cell>) -> List<&2,List<&2,Nat>>:
  S.extend_cells(S.extend_cells(xs,a),b)

def earlier(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>, +v: Nat) ->
  {S.set_row(both(xs,a,b),S.rows(xs),7n,v) == S.table(both(xs,N.put(a,7n,v),b)) : S.Value}:
  match xs:
    case Nil{}:
      %N.stored(a,7n,v) :
        {S.table([S.set_cell(S.materialize(a),7n,v),S.materialize(b)]) ==
         S.table([_,S.materialize(b)]) : S.Value}
      {==}
    case +h <> +t:
      %earlier(t,a,b,v) :
        {S.prepend_row(h,S.set_row(both(t,a,b),S.rows(t),7n,v)) == S.prepend_row(h,_) : S.Value}
      {==}

def link(+i: S.Value, +p: S.Value, v: S.Value) -> S.Value:
  N.edits([N.Write{7n,v}],i,p)

def second(+i: S.Value, p: S.Value, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),p,4n),+q => link(i,q,S.cast32(S.Exact{},S.first(out)))))

def first(xs: List<&2,List<&2,Nat>>, base: Nat, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),S.put(4n,S.table(xs),S.blank()),4n),+p =>
      S.bind(S.first(out),+i => second(i,p,M.callee1(p,S.word(base))))))

def length(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>) ->
  {S.rows(S.extend_cells(xs,a)) == 1n+S.rows(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      %length(t,a) : {1n+S.rows(S.extend_cells(t,a)) == 1n+_ : Nat}
      {==}

def linked(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, b: List<&2,S.Cell>, index: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{both(xs,N.put(a,7n,B.low(32n,index)),b)}}}

def commit(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>, +i: Nat) ->
  {link(S.word(S.rows(xs)),S.put(4n,S.table(both(xs,a,b)),S.blank()),S.word(B.low(32n,i))) ==
   linked(xs,a,b,i) : S.Value}:
  +p = S.put(4n,S.table(both(xs,a,b)),S.blank())
  +v = B.low(32n,i)
  %Equal.sym(S.Value,S.set_row(both(xs,a,b),S.rows(xs),7n,v),S.table(both(xs,N.put(a,7n,v),b)),earlier(xs,a,b,v)) :
    {S.chain(S.update(_,p,4n),+q => S.apply(~S.pair,S.word(S.rows(xs)),S.member(q,4n))) ==
     linked(xs,a,b,i) : S.Value}
  {==}

def tokens(+base: Nat, +field: Nat, +i: Nat,
           +ok: {S.choose(S.bit(N.valid(field)),
             S.choose(S.bit(N.valid(base)),S.bit(N.valid(i)),S.bit(False{})),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  N.fits(base) & N.fits(field) & N.fits(i):
  +rest = S.choose(S.bit(N.valid(base)),S.bit(N.valid(i)),S.bit(False{}))
  +both_ok = N.right(N.valid(field),rest,ok)
  (N.left(N.valid(base),S.bit(N.valid(i)),both_ok),
   (N.left(N.valid(field),rest,ok),N.right(N.valid(base),S.bit(N.valid(i)),both_ok)))

def checked(+xs: List<&2,List<&2,Nat>>, +base: Nat, +field: Nat,
            conditions: N.fits(base) & N.fits(field) & N.fits(1n+S.rows(xs))) ->
  {M.run(xs,base,field) == S.Good{L.answer(xs,base,field)} : S.Value}:
  (b_ok,rest) = conditions
  (f_ok,i_ok) = rest
  +a = N.empty(21n,field)
  +b = N.empty(17n,base)
  +ys = S.extend_cells(xs,a)
  +i : Nat = 1n+S.rows(xs)
  +p = S.put(4n,S.table(both(xs,a,b)),S.blank())
  %Equal.sym(S.Value,M.callee0(S.put(4n,S.table(xs),S.blank()),S.word(21n),S.word(field)),
             N.result(xs,a),N.initial(xs,21n,field,f_ok)) :
    {first(xs,base,_) == linked(xs,a,b,i) : S.Value}
  %Equal.sym(S.Value,M.callee1(N.owner(xs,a),S.word(base)),N.result(ys,b),N.initial(ys,17n,base,b_ok)) :
    {second(S.word(S.rows(xs)),N.owner(xs,a),_) == linked(xs,a,b,i) : S.Value}
  %Equal.sym(Nat,S.rows(ys),i,length(xs,a)) :
    {link(S.word(S.rows(xs)),p,N.narrow(_)) == linked(xs,a,b,i) : S.Value}
  %Equal.sym(S.Value,N.narrow(i),S.word(B.low(32n,i)),N.cast(i,i_ok)) :
    {link(S.word(S.rows(xs)),p,_) == linked(xs,a,b,i) : S.Value}
  commit(xs,a,b,i)

def L.member(xs,base,field,ok):
  +xs = xs
  +base = base
  +field = field
  checked(xs,base,field,tokens(base,field,1n+S.rows(xs),ok))

def Safety.total(xs,base,field,ok):
  +xs = xs
  +base = base
  +field = field
  (L.answer(xs,base,field),L.member(xs,base,field,ok))

def Safety.satisfiable():
  (Nil{},(3n,(5n,{==})))

# Each guard is applied after binding the receiver. The identifier
# wrapper and its nested new_node call check the same token.
def identifier(+p: S.Value, base: Nat, +b: S.Value) -> S.Value:
  +table = S.member(p,4n)
  +i = S.length(table)
  call = S.seq(i,S.apply(~S.pair,i,S.apply(~S.push_row,table,N.payload(S.word(17n),N.narrow(base)))))
  S.seq(p,S.choose(b,S.seq(p,S.choose(b,call,S.Fault{})),S.Fault{}))

def guarded(+xs: List<&2,List<&2,Nat>>, base: Nat, field: Nat, +b: S.Value, f: S.Value) -> S.Value:
  +owner = S.put(4n,S.table(xs),S.blank())
  call = S.choose(f,M.callee0(owner,S.word(21n),S.word(field)),S.Fault{})
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),owner,4n),+p =>
      S.bind(S.first(out),+i => second(i,p,identifier(p,base,b)))))

def calls(+xs: List<&2,List<&2,Nat>>, +base: Nat, +field: Nat,
          conditions: N.fits(base) & N.fits(field) & N.fits(1n+S.rows(xs))) ->
  {guarded(xs,base,field,S.bit(N.valid(base)),S.bit(N.valid(field))) == M.run(xs,base,field) : S.Value}:
  (b_ok,rest) = conditions
  (f_ok,i_ok) = rest
  %Equal.sym(S.Value,S.bit(N.valid(field)),S.bit(True{}),f_ok) :
    {guarded(xs,base,field,S.bit(N.valid(base)),_) == M.run(xs,base,field) : S.Value}
  %Equal.sym(S.Value,S.bit(N.valid(base)),S.bit(True{}),b_ok) :
    {guarded(xs,base,field,_,S.bit(True{})) == M.run(xs,base,field) : S.Value}
  {==}

def Safety.calls(xs,base,field,ok):
  +xs = xs
  +base = base
  +field = field
  calls(xs,base,field,tokens(base,field,1n+S.rows(xs),ok))
