import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./NodeWrites.bend as N
import ./NodeLinks.bend as A
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety

# Keep the operation_type call and its inner new_node guard separate.
def typed(+p: S.Value, ty: S.Value, token: S.Value, g: S.Value, h: S.Value) -> S.Value:
  call = A.create(p,38n,token,g)
  body = S.bind(call,+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.bind(S.first(out),+i => N.edits([N.Write{10n,ty}],i,q))))
  S.seq(p,S.choose(h,body,S.Fault{}))

def flag(bits: Nat, +i: S.Value, p: S.Value) -> S.Value:
  N.edits([N.Write{1n,S.power(bits)}],i,p)

def link(bits: Nat, mode: S.Policy, +i: S.Value, p: S.Value, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.chain(A.write(q,i,8n,S.cast32(mode,S.first(out))),+r => flag(bits,i,r))))

def run(xs: List<&2,List<&2,Nat>>, v: S.Value, ty: S.Value, +t: S.Value,
        mode: S.Policy, +g: S.Value, h: S.Value) -> S.Value:
  +p = A.owner(xs)
  S.bind(A.create(p,45n,t,g),+out =>
    S.chain(S.update(S.second(out),p,4n),+q =>
      S.bind(S.first(out),+i =>
        S.chain(A.write(q,i,7n,v),+r => link(34n,mode,i,r,typed(r,ty,t,g,h))))))

def done(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>, +next: List<&2,S.Cell>,
         +bits: Nat, ok: {S.set_cell(S.materialize(a),1n,Z.weight(bits)) == S.materialize(next) : List<&2,Nat>}) ->
  {N.edits([N.Write{1n,S.power(bits)}],S.word(S.rows(xs)),A.owner(A.both(xs,a,b))) ==
   S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{A.both(xs,next,b)}}} : S.Value}:
  +ys = A.both(xs,next,b)
  A.follow(A.both(xs,a,b),ys,S.rows(xs),1n,S.word(Z.weight(bits)),Z.weight(bits),
    +p => S.apply(~S.pair,S.word(S.rows(xs)),S.member(p,4n)),
    S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{ys}}},{==},A.two(xs,a,b,1n,Z.weight(bits),next,ok),{==})

def nested(+xs: List<&2,List<&2,Nat>>, +ty: Nat, +t: Nat) ->
  {typed(A.owner(xs),S.word(B.low(32n,ty)),S.word(B.low(32n,t)),S.bit(True{}),S.bit(True{})) ==
   N.result(xs,N.typed(ty,t)) : S.Value}:
  N.step(xs,N.empty(38n,t),N.typed(ty,t),10n,S.word(B.low(32n,ty)),B.low(32n,ty),Nil{},{==},{==})

def after_left(bits: Nat, +xs: List<&2,List<&2,Nat>>, value: Nat, ty: Nat, +t: Nat, mode: S.Policy) -> S.Value:
  +p = N.owner(xs,N.put(N.empty(45n,t),7n,B.low(32n,value)))
  link(bits,mode,S.word(S.rows(xs)),p,typed(p,S.word(B.low(32n,ty)),S.word(B.low(32n,t)),S.bit(True{}),S.bit(True{})))

def mark(+xs: List<&2,List<&2,Nat>>, +tail: List<&2,S.Cell>, +b: List<&2,S.Cell>, +bits: Nat) ->
  {N.edits([N.Write{1n,S.power(bits)}],S.word(S.rows(xs)),
     A.owner(A.both(xs,S.Scalar{0n} <> S.Scalar{0n} <> tail,b))) ==
   S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{A.both(xs,S.Scalar{0n} <> S.PowerCell{bits} <> tail,b)}}} : S.Value}:
  done(xs,S.Scalar{0n} <> S.Scalar{0n} <> tail,b,S.Scalar{0n} <> S.PowerCell{bits} <> tail,bits,{==})

def finish(+bits: Nat, +xs: List<&2,List<&2,Nat>>, +value: Nat, +ty: Nat, +t: Nat, +mode: S.Policy,
           iv: A.cast(mode,1n+S.rows(xs))) ->
  {after_left(bits,xs,value,ty,t,mode) == S.Good{L.marked(xs,value,ty,t,bits)} : S.Value}:
  +a = N.put(N.empty(45n,t),7n,B.low(32n,value))
  +ys = S.extend_cells(xs,a)
  +i = S.word(S.rows(xs))
  +v = B.low(32n,1n+S.rows(xs))
  +r = N.put(a,8n,v)
  +row = N.typed(ty,t)
  +goal : S.Value = S.Good{L.marked(xs,value,ty,t,bits)}
  %Equal.sym(S.Value,typed(A.owner(ys),S.word(B.low(32n,ty)),S.word(B.low(32n,t)),S.bit(True{}),S.bit(True{})),
             N.result(ys,row),nested(ys,ty,t)) :
    {link(bits,mode,i,A.owner(ys),_) == goal : S.Value}
  A.follow(A.both(xs,a,row),A.both(xs,r,row),S.rows(xs),8n,S.cast32(mode,S.word(S.rows(ys))),v,
    +p => flag(bits,i,p),goal,A.index(xs,a,mode,iv),A.two(xs,a,row,8n,v,r,N.stored(a,8n,v)),
    mark(xs,L.fields(value,t,1n+S.rows(xs)),row,bits))

def compute(+xs: List<&2,List<&2,Nat>>, +v: Nat, +ty: Nat, +t: Nat, +mode: S.Policy,
            tv: A.cast(mode,t), yv: A.cast(mode,ty), vv: A.cast(mode,v), iv: A.cast(mode,1n+S.rows(xs))) ->
  {run(xs,S.cast32(mode,S.word(v)),S.cast32(mode,S.word(ty)),S.cast32(mode,S.word(t)),
       mode,S.bit(True{}),S.bit(True{})) == S.Good{L.answer(xs,v,ty,t)} : S.Value}:
  +yes = S.bit(True{})
  +goal : S.Value = S.Good{L.answer(xs,v,ty,t)}
  +token = S.word(B.low(32n,t))
  +kind = S.word(B.low(32n,ty))
  +a = N.empty(45n,t)
  +left = N.put(a,7n,B.low(32n,v))
  +ys = S.extend_cells(xs,left)
  +i = S.word(S.rows(xs))
  %Equal.sym(S.Value,S.cast32(mode,S.word(t)),token,tv) :
    {run(xs,S.cast32(mode,S.word(v)),S.cast32(mode,S.word(ty)),_,mode,yes,yes) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(mode,S.word(ty)),kind,yv) :
    {run(xs,S.cast32(mode,S.word(v)),_,token,mode,yes,yes) == goal : S.Value}
  A.follow(S.extend_cells(xs,a),ys,S.rows(xs),7n,S.cast32(mode,S.word(v)),B.low(32n,v),
    +p => link(34n,mode,i,p,typed(p,kind,token,yes,yes)),goal,vv,N.revised(xs,a,left,7n,B.low(32n,v),N.stored(a,7n,B.low(32n,v))),
    finish(34n,xs,v,ty,t,mode,iv))

def checked(+xs: List<&2,List<&2,Nat>>, +v: Nat, +ty: Nat, +t: Nat,
            bounds: N.fits(t) & N.fits(ty) & N.fits(v) & N.fits(1n+S.rows(xs))) ->
  {M.run(xs,v,ty,t) == S.Good{L.answer(xs,v,ty,t)} : S.Value}:
  (tv,rest) = bounds
  (yv,last) = rest
  (vv,iv) = last
  compute(xs,v,ty,t,S.Exact{},N.cast(t,tv),N.cast(ty,yv),N.cast(v,vv),N.cast(1n+S.rows(xs),iv))

def L.expansion(xs,v,ty,t,ok):
  +xs = xs
  +v = v
  +ty = ty
  +t = t
  checked(xs,v,ty,t,A.bounds(t,ty,v,1n+S.rows(xs),ok))

def Safety.total(xs,v,ty,t,ok):
  +xs = xs
  +v = v
  +ty = ty
  +t = t
  (L.answer(xs,v,ty,t),L.expansion(xs,v,ty,t,ok))

def Safety.satisfiable():
  (Nil{},(3n,(5n,(7n,{==}))))

def guarded(xs: List<&2,List<&2,Nat>>, v: Nat, ty: Nat, t: Nat, +g: S.Value, h: S.Value) -> S.Value:
  run(xs,N.narrow(v),N.narrow(ty),N.narrow(t),S.Exact{},g,S.choose(g,h,S.bit(False{})))

def calls(+xs: List<&2,List<&2,Nat>>, +v: Nat, +ty: Nat, +t: Nat,
          bounds: N.fits(t) & N.fits(ty) & N.fits(v) & N.fits(1n+S.rows(xs))) ->
  {guarded(xs,v,ty,t,S.bit(N.valid(t)),S.bit(N.valid(ty))) == M.run(xs,v,ty,t) : S.Value}:
  (tv,rest) = bounds
  (yv,last) = rest
  +yes = S.bit(True{})
  +g = S.bit(N.valid(t))
  +h = S.bit(N.valid(ty))
  %Equal.sym(S.Value,g,yes,tv) :
    {guarded(xs,v,ty,t,_,h) == M.run(xs,v,ty,t) : S.Value}
  %Equal.sym(S.Value,h,yes,yv) :
    {guarded(xs,v,ty,t,yes,_) == M.run(xs,v,ty,t) : S.Value}
  {==}

def Safety.calls(xs,v,ty,t,ok):
  +xs = xs
  +v = v
  +ty = ty
  +t = t
  calls(xs,v,ty,t,A.bounds(t,ty,v,1n+S.rows(xs),ok))
