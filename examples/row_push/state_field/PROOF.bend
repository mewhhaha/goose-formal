import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./NodeWrites.bend as N
import ./NodeLinks.bend as A
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety

# Carry each saved index across the next parse_node call. The column
# update uses the new receiver and the preceding node's index.
def last(+p: S.Value, previous: S.Value, token: S.Value, mode: S.Policy, guard: S.Value) -> S.Value:
  S.bind(A.create(p,21n,token,guard),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.bind(S.first(out),+i => N.edits([N.Write{7n,S.cast32(mode,previous)}],i,q))))

def middle(+p: S.Value, previous: S.Value, coro: S.Value, field: S.Value,
           +mode: S.Policy, g: S.Value, h: S.Value) -> S.Value:
  S.bind(A.create(p,21n,coro,g),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.bind(S.first(out),+i =>
        S.chain(A.write(q,i,7n,S.cast32(mode,previous)),+r => last(r,i,field,mode,h)))))

def run(xs: List<&2,List<&2,Nat>>, frame: Nat, token: S.Value, coro: S.Value, field: S.Value,
        mode: S.Policy, f: S.Value, g: S.Value, h: S.Value) -> S.Value:
  +p = A.owner(xs)
  S.bind(A.create(p,17n,token,f),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.bind(S.first(out),+i =>
        S.chain(A.write(q,i,0n,S.word(frame)),+r =>
          S.chain(A.write(r,i,13n,S.word(1n)),+s => middle(s,i,coro,field,mode,g,h))))))

def last_result(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>,
                +field: Nat, +mode: S.Policy, ok: A.cast(mode,1n+S.rows(xs))) ->
  {last(A.owner(A.both(xs,a,b)),S.word(S.rows(S.extend_cells(xs,a))),S.word(B.low(32n,field)),mode,S.bit(True{})) ==
   S.Good{S.Pair{S.Word{2n+S.rows(xs)},S.Table{S.extend_cells(A.both(xs,a,b),L.member(field,1n+S.rows(xs)))}}} : S.Value}:
  +ys = S.extend_cells(xs,a)
  +zs = A.both(xs,a,b)
  +i : Nat = 1n+S.rows(xs)
  +cell = L.member(field,i)
  +call = last(A.owner(zs),S.word(S.rows(ys)),S.word(B.low(32n,field)),mode,S.bit(True{}))
  %A.length(xs,a) :
    {call == S.Good{S.Pair{S.Word{1n+_},S.Table{S.extend_cells(zs,cell)}}} : S.Value}
  %A.length(ys,b) :
    {call == S.Good{S.Pair{S.Word{_},S.Table{S.extend_cells(zs,cell)}}} : S.Value}
  N.step(zs,N.empty(21n,field),cell,7n,S.cast32(mode,S.word(S.rows(ys))),B.low(32n,i),Nil{},
    A.index(xs,a,mode,ok),{==})

# Relate symbolic cells before materializing the default i32 sentinels.
def revised(+xs: List<&2,List<&2,Nat>>, +old: List<&2,S.Cell>, +next: List<&2,S.Cell>,
            +c: Nat, +v: Nat, ok: {N.put(old,c,v) == next : List<&2,S.Cell>}) ->
  {S.set_row(S.extend_cells(xs,old),S.rows(xs),c,v) == S.table(S.extend_cells(xs,next)) : S.Value}:
  %ok : {S.set_row(S.extend_cells(xs,old),S.rows(xs),c,v) == S.table(S.extend_cells(xs,_)) : S.Value}
  N.revised(xs,old,N.put(old,c,v),c,v,N.stored(old,c,v))

def members(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +coro: Nat, +field: Nat, +mode: S.Policy,
            iv: A.cast(mode,S.rows(xs)), jv: A.cast(mode,1n+S.rows(xs))) ->
  {middle(N.owner(xs,a),S.word(S.rows(xs)),S.word(B.low(32n,coro)),S.word(B.low(32n,field)),
          mode,S.bit(True{}),S.bit(True{})) == S.Good{L.rows(xs,a,coro,field)} : S.Value}:
  +ys = S.extend_cells(xs,a)
  +i = S.rows(xs)
  +b = L.member(coro,i)
  +old = N.empty(21n,coro)
  +v = B.low(32n,i)
  A.follow(S.extend_cells(ys,old),S.extend_cells(ys,b),S.rows(ys),7n,S.cast32(mode,S.word(i)),v,
    +p => last(p,S.word(S.rows(ys)),S.word(B.low(32n,field)),mode,S.bit(True{})),
    S.Good{L.rows(xs,a,coro,field)},iv,revised(ys,old,b,7n,v,{==}),
    last_result(xs,a,b,field,mode,jv))

def compute(+xs: List<&2,List<&2,Nat>>, +frame: Nat, +coro: Nat, +field: Nat, +mode: S.Policy,
            fv: A.cast(mode,frame), cv: A.cast(mode,coro), tv: A.cast(mode,field),
            iv: A.cast(mode,S.rows(xs)), jv: A.cast(mode,1n+S.rows(xs))) ->
  {run(xs,frame,S.cast32(mode,S.word(frame)),S.cast32(mode,S.word(coro)),S.cast32(mode,S.word(field)),
       mode,S.bit(True{}),S.bit(True{}),S.bit(True{})) == S.Good{L.answer(xs,frame,coro,field)} : S.Value}:
  +yes = S.bit(True{})
  +goal : S.Value = S.Good{L.answer(xs,frame,coro,field)}
  +f = S.word(B.low(32n,frame))
  +c = S.word(B.low(32n,coro))
  +t = S.word(B.low(32n,field))
  +old = N.empty(17n,frame)
  +mid = N.literal(17n,frame,frame)
  +i = S.rows(xs)
  %Equal.sym(S.Value,S.cast32(mode,S.word(frame)),f,fv) :
    {run(xs,frame,_,S.cast32(mode,S.word(coro)),S.cast32(mode,S.word(field)),mode,yes,yes,yes) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(mode,S.word(coro)),c,cv) :
    {run(xs,frame,f,_,S.cast32(mode,S.word(field)),mode,yes,yes,yes) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(mode,S.word(field)),t,tv) :
    {run(xs,frame,f,c,_,mode,yes,yes,yes) == goal : S.Value}
  A.follow(S.extend_cells(xs,old),S.extend_cells(xs,mid),i,0n,S.word(frame),frame,
    +p => S.chain(A.write(p,S.word(i),13n,S.word(1n)),+q => middle(q,S.word(i),c,t,mode,yes,yes)),
    goal,{==},revised(xs,old,mid,0n,frame,{==}),
    A.follow(S.extend_cells(xs,mid),S.extend_cells(xs,L.name(frame)),i,13n,S.word(1n),1n,
      +p => middle(p,S.word(i),c,t,mode,yes,yes),goal,{==},
      revised(xs,mid,L.name(frame),13n,1n,{==}),members(xs,L.name(frame),coro,field,mode,iv,jv)))

# base_tok is unused. Only the three stored tokens and the two links
# need range conditions. The returned index remains an i64.
def bounds(+frame: Nat, +coro: Nat, +field: Nat, +i: Nat,
           +ok: {S.choose(S.bit(N.valid(frame)),A.checks(coro,field,i,1n+i),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  N.fits(frame) & N.fits(coro) & N.fits(field) & N.fits(i) & N.fits(1n+i):
  +rest = A.checks(coro,field,i,1n+i)
  (N.left(N.valid(frame),rest,ok),A.bounds(coro,field,i,1n+i,N.right(N.valid(frame),rest,ok)))

def checked(+xs: List<&2,List<&2,Nat>>, base: Nat, +frame: Nat, +coro: Nat, +field: Nat,
            ok: N.fits(frame) & N.fits(coro) & N.fits(field) & N.fits(S.rows(xs)) & N.fits(1n+S.rows(xs))) ->
  {M.run(xs,base,frame,coro,field) == S.Good{L.answer(xs,frame,coro,field)} : S.Value}:
  (fv,rest) = ok
  (cv,more) = rest
  (tv,links) = more
  (iv,jv) = links
  compute(xs,frame,coro,field,S.Exact{},N.cast(frame,fv),N.cast(coro,cv),N.cast(field,tv),
    N.cast(S.rows(xs),iv),N.cast(1n+S.rows(xs),jv))

def L.state_field(xs,base,frame,coro,field,ok):
  +xs = xs
  +frame = frame
  +coro = coro
  +field = field
  checked(xs,base,frame,coro,field,bounds(frame,coro,field,S.rows(xs),ok))

def Safety.total(xs,base,frame,coro,field,ok):
  +xs = xs
  +frame = frame
  +coro = coro
  +field = field
  (L.answer(xs,frame,coro,field),L.state_field(xs,base,frame,coro,field,ok))

def Safety.satisfiable():
  (Nil{},(0n,(1n,(2n,(3n,{==})))))

def calls(+xs: List<&2,List<&2,Nat>>, +base: Nat, +frame: Nat, +coro: Nat, +field: Nat,
          ok: N.fits(frame) & N.fits(coro) & N.fits(field) & N.fits(S.rows(xs)) & N.fits(1n+S.rows(xs))) ->
  {run(xs,frame,N.narrow(frame),N.narrow(coro),N.narrow(field),S.Exact{},
       S.bit(N.valid(frame)),S.bit(N.valid(coro)),S.bit(N.valid(field))) == M.run(xs,base,frame,coro,field) : S.Value}:
  (fv,rest) = ok
  (cv,more) = rest
  (tv,links) = more
  +yes = S.bit(True{})
  +f = N.narrow(frame)
  +c = N.narrow(coro)
  +t = N.narrow(field)
  +goal = M.run(xs,base,frame,coro,field)
  %Equal.sym(S.Value,S.bit(N.valid(frame)),yes,fv) :
    {run(xs,frame,f,c,t,S.Exact{},_,S.bit(N.valid(coro)),S.bit(N.valid(field))) == goal : S.Value}
  %Equal.sym(S.Value,S.bit(N.valid(coro)),yes,cv) :
    {run(xs,frame,f,c,t,S.Exact{},yes,_,S.bit(N.valid(field))) == goal : S.Value}
  %Equal.sym(S.Value,S.bit(N.valid(field)),yes,tv) :
    {run(xs,frame,f,c,t,S.Exact{},yes,yes,_) == goal : S.Value}
  {==}

def Safety.calls(xs,base,frame,coro,field,ok):
  +xs = xs
  +frame = frame
  +coro = coro
  +field = field
  calls(xs,base,frame,coro,field,bounds(frame,coro,field,S.rows(xs),ok))
