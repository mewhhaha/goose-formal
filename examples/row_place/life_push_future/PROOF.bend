import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./RowPlace.bend as P
import ./Token.bend as Tk
import ./Requires.bend as Req

# The captured expression, with the guard, the comparison and both
# tables as separate arguments.
def body(+off: Bool, +neg: Bool, +order: Cmp, +old: S.Value, +new: S.Value, +fresh: S.Value, +p: S.Policy) -> S.Value:
  S.choose(S.choose(S.bit(off),S.bit(True{}),S.bit(neg)),old,
    P.raised(S.update(S.choose(S.bit(Cmp.is_eq(order)),fresh,new),old,14n),144n,p))

def translation(+xs: List<&2,List<&2,Nat>>, +frame: Nat, +scope: Nat, +off: Bool, +n: Nat, +node: Nat, +loop: Nat, +last: Nat, +seq: Nat, +step: Nat) ->
  {M.run(xs,frame,scope,off,n,node,loop,last,seq,step) == G.eval(C.tree(),C.inputs(xs,frame,scope,off,n,node,loop,last,seq,step),S.Exact{}) : S.Value}:
  +full = Cmp.is_eq(Nat.cmp(n,S.rows(xs)))
  +cells = L.cells(frame,scope,node,loop,last,seq,step)
  +v = S.put_row(xs,n,S.materialize(cells))
  +w = S.table(S.extend_cells(xs,cells))
  +r = L.record(S.table(xs),frame,scope,off,S.word(n))
  +skip = S.choose(S.bit(off),S.bit(True{}),S.bit(L.negative(S.bits64(node))))
  +two = S.choose(S.bit(full),S.update(w,r,14n),S.update(v,r,14n))
  %P.branch(full,w,v,r,14n) :
    {S.choose(skip,r,P.raised(two,144n,S.Exact{})) == S.choose(skip,r,P.raised(_,144n,S.Exact{})) : S.Value}
  {==}

def counted(+t: List<&2,List<&2,Nat>>, +frame: Nat, +scope: Nat, +off: Bool, +n: Nat,
            next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(S.sum(64n,n,1n)) : S.Value}) ->
  {P.raised(L.record(S.table(t),frame,scope,off,S.word(n)),144n,S.Exact{}) == L.record(S.table(t),frame,scope,off,S.word(S.sum(64n,n,1n))) : S.Value}:
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)),S.word(S.sum(64n,n,1n)),next) :
    {S.update(_,L.record(S.table(t),frame,scope,off,S.word(n)),144n) == L.record(S.table(t),frame,scope,off,S.word(S.sum(64n,n,1n))) : S.Value}
  {==}

# A count above the length is excluded, so a row that isn't appended exists.
def written(+order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +frame: Nat, +scope: Nat, +off: Bool, +n: Nat,
            le: {Cmp.is_le(order) == True{} : Bool},
            next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(S.sum(64n,n,1n)) : S.Value}) ->
  {P.raised(S.update(S.choose(S.bit(Cmp.is_eq(order)),S.table(zs),S.within(Cmp.is_lt(order),S.table(ys))),L.record(S.table(xs),frame,scope,off,S.word(n)),14n),144n,S.Exact{}) ==
   L.record(S.table(Bool.pick(List<&2,List<&2,Nat>>,Cmp.is_lt(order),ys,zs)),frame,scope,off,S.word(S.sum(64n,n,1n))) : S.Value}:
  match order:
    case LT{}: counted(ys,frame,scope,off,n,next)
    case EQ{}: counted(zs,frame,scope,off,n,next)
    case GT{}:
      Empty.absurd({P.raised(S.update(S.Fault{},L.record(S.table(xs),frame,scope,off,S.word(n)),14n),144n,S.Exact{}) ==
        L.record(S.table(zs),frame,scope,off,S.word(S.sum(64n,n,1n))) : S.Value},
        Tk.yes(S.bit(False{}),%le : {S.bit(False{}) == S.bit(_) : S.Value} {==}))

def settled(+xs: List<&2,List<&2,Nat>>, +frame: Nat, +scope: Nat, +off: Bool, +n: Nat, +node: Nat, +loop: Nat, +last: Nat, +seq: Nat, +step: Nat, fits: P.Fits(n,S.rows(xs))) ->
  {P.raised(S.update(S.choose(S.bit(Cmp.is_eq(Nat.cmp(n,S.rows(xs)))),S.table(S.extend_cells(xs,L.cells(frame,scope,node,loop,last,seq,step))),
      S.put_row(xs,n,S.materialize(L.cells(frame,scope,node,loop,last,seq,step)))),L.record(S.table(xs),frame,scope,off,S.word(n)),14n),144n,S.Exact{}) ==
   L.record(S.table(P.placed(xs,n,L.cells(frame,scope,node,loop,last,seq,step))),frame,scope,off,S.word(S.sum(64n,n,1n))) : S.Value}:
  (reuse,rest) = fits
  (safe,le) = rest
  +cells = L.cells(frame,scope,node,loop,last,seq,step)
  +row = S.materialize(cells)
  +order = Nat.cmp(n,S.rows(xs))
  +zs = S.extend_cells(xs,cells)
  +ys = P.over(xs,n,row)
  %Equal.sym(S.Value,S.put_row(xs,n,row),S.within(Cmp.is_lt(order),S.table(ys)),P.put(xs,n,S.bits64(node),[frame,scope,S.bits64(loop),S.bits64(last),S.bits64(seq),step])) :
    {P.raised(S.update(S.choose(S.bit(Cmp.is_eq(order)),S.table(zs),_),L.record(S.table(xs),frame,scope,off,S.word(n)),14n),144n,S.Exact{}) ==
     L.record(S.table(Bool.pick(List<&2,List<&2,Nat>>,Cmp.is_lt(order),ys,zs)),frame,scope,off,S.word(S.sum(64n,n,1n))) : S.Value}
  written(order,xs,ys,zs,frame,scope,off,n,le,P.increment(n,safe))

# The guard returns the record as it was.
def stayed(+off: Bool, +neg: Bool, +order: Cmp, +old: S.Value, +new: S.Value, +fresh: S.Value,
           skip: {Bool.or(off,neg) == True{} : Bool}) ->
  {body(off,neg,order,old,new,fresh,S.Exact{}) == old : S.Value}:
  match off neg:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}:
      Empty.absurd({body(False{},False{},order,old,new,fresh,S.Exact{}) == old : S.Value},
        Tk.yes(S.bit(False{}),%skip : {S.bit(False{}) == S.bit(_) : S.Value} {==}))

def went(+off: Bool, +neg: Bool, +order: Cmp, +old: S.Value, +new: S.Value, +fresh: S.Value,
         keep: {Bool.or(off,neg) == False{} : Bool}) ->
  {body(off,neg,order,old,new,fresh,S.Exact{}) ==
   P.raised(S.update(S.choose(S.bit(Cmp.is_eq(order)),fresh,new),old,14n),144n,S.Exact{}) : S.Value}:
  match off neg:
    case False{} False{}: {==}
    case True{} _:
      Empty.absurd({old == P.raised(S.update(S.choose(S.bit(Cmp.is_eq(order)),fresh,new),old,14n),144n,S.Exact{}) : S.Value},
        Tk.yes(S.bit(False{}),%keep : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case False{} True{}:
      Empty.absurd({old == P.raised(S.update(S.choose(S.bit(Cmp.is_eq(order)),fresh,new),old,14n),144n,S.Exact{}) : S.Value},
        Tk.yes(S.bit(False{}),%keep : {S.bit(_) == S.bit(True{}) : S.Value} {==}))

# Past the guard, the entry condition is the one on the count.
def entered(+off: Bool, +neg: Bool, +room: S.Value, keep: {Bool.or(off,neg) == False{} : Bool},
            ok: {S.choose(S.choose(S.bit(off),S.bit(True{}),S.bit(neg)),S.bit(True{}),room) == S.bit(True{}) : S.Value}) ->
  {room == S.bit(True{}) : S.Value}:
  match off neg:
    case False{} False{}: ok
    case True{} _: Empty.absurd({room == S.bit(True{}) : S.Value},Tk.yes(S.bit(False{}),%keep : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case False{} True{}: Empty.absurd({room == S.bit(True{}) : S.Value},Tk.yes(S.bit(False{}),%keep : {S.bit(_) == S.bit(True{}) : S.Value} {==}))

def L.skipped(xs,frame,scope,off,n,node,loop,last,seq,step,skip):
  +xs = xs
  +frame = frame
  +scope = scope
  +off = off
  +n = n
  +node = node
  +loop = loop
  +last = last
  +seq = seq
  +step = step
  %Equal.sym(S.Value,M.run(xs,frame,scope,off,n,node,loop,last,seq,step),G.eval(C.tree(),C.inputs(xs,frame,scope,off,n,node,loop,last,seq,step),S.Exact{}),translation(xs,frame,scope,off,n,node,loop,last,seq,step)) :
    {_ == L.record(S.table(xs),frame,scope,off,S.word(n)) : S.Value}
  stayed(off,L.negative(S.bits64(node)),Nat.cmp(n,S.rows(xs)),L.record(S.table(xs),frame,scope,off,S.word(n)),S.put_row(xs,n,S.materialize(L.cells(frame,scope,node,loop,last,seq,step))),
    S.table(S.extend_cells(xs,L.cells(frame,scope,node,loop,last,seq,step))),skip)

def L.push(xs,frame,scope,off,n,node,loop,last,seq,step,keep,ok):
  +xs = xs
  +frame = frame
  +scope = scope
  +off = off
  +n = n
  +node = node
  +loop = loop
  +last = last
  +seq = seq
  +step = step
  +keep = keep
  +out = L.record(S.table(P.placed(xs,n,L.cells(frame,scope,node,loop,last,seq,step))),frame,scope,off,S.word(S.sum(64n,n,1n)))
  %Equal.sym(S.Value,M.run(xs,frame,scope,off,n,node,loop,last,seq,step),G.eval(C.tree(),C.inputs(xs,frame,scope,off,n,node,loop,last,seq,step),S.Exact{}),translation(xs,frame,scope,off,n,node,loop,last,seq,step)) : {_ == out : S.Value}
  Equal.trans(S.Value,body(off,L.negative(S.bits64(node)),Nat.cmp(n,S.rows(xs)),L.record(S.table(xs),frame,scope,off,S.word(n)),S.put_row(xs,n,S.materialize(L.cells(frame,scope,node,loop,last,seq,step))),
    S.table(S.extend_cells(xs,L.cells(frame,scope,node,loop,last,seq,step))),S.Exact{}),
    P.raised(S.update(S.choose(S.bit(Cmp.is_eq(Nat.cmp(n,S.rows(xs)))),S.table(S.extend_cells(xs,L.cells(frame,scope,node,loop,last,seq,step))),
      S.put_row(xs,n,S.materialize(L.cells(frame,scope,node,loop,last,seq,step)))),L.record(S.table(xs),frame,scope,off,S.word(n)),14n),144n,S.Exact{}),
    out,went(off,L.negative(S.bits64(node)),Nat.cmp(n,S.rows(xs)),L.record(S.table(xs),frame,scope,off,S.word(n)),S.put_row(xs,n,S.materialize(L.cells(frame,scope,node,loop,last,seq,step))),
    S.table(S.extend_cells(xs,L.cells(frame,scope,node,loop,last,seq,step))),keep),
    settled(xs,frame,scope,off,n,node,loop,last,seq,step,P.fits(n,S.rows(xs),entered(off,L.negative(S.bits64(node)),P.room(n,S.rows(xs)),keep,ok))))

def decided(+skip: Bool, +xs: List<&2,List<&2,Nat>>, +frame: Nat, +scope: Nat, +off: Bool, +n: Nat, +node: Nat, +loop: Nat, +last: Nat, +seq: Nat, +step: Nat,
            at: {Bool.or(off,L.negative(S.bits64(node))) == skip : Bool},
            ok: {G.eval(Req.entry(),C.inputs(xs,frame,scope,off,n,node,loop,last,seq,step),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  (&answer:S.Atom -> {M.run(xs,frame,scope,off,n,node,loop,last,seq,step) == S.Good{answer} : S.Value}):
  match skip:
    case True{}: (S.Field{14n,S.Table{xs},S.Field{140n,S.Word{frame},S.Field{141n,S.Word{scope},S.Field{143n,S.Bit{off},S.Field{144n,S.Word{n},S.EmptyRecord{}}}}}},L.skipped(xs,frame,scope,off,n,node,loop,last,seq,step,at))
    case False{}:
      (S.Field{14n,S.Table{P.placed(xs,n,L.cells(frame,scope,node,loop,last,seq,step))},S.Field{140n,S.Word{frame},S.Field{141n,S.Word{scope},S.Field{143n,S.Bit{off},S.Field{144n,S.Word{S.sum(64n,n,1n)},S.EmptyRecord{}}}}}},
       L.push(xs,frame,scope,off,n,node,loop,last,seq,step,at,ok))

def Safety.total(xs,frame,scope,off,n,node,loop,last,seq,step,ok):
  +xs = xs
  +frame = frame
  +scope = scope
  +off = off
  +n = n
  +node = node
  +loop = loop
  +last = last
  +seq = seq
  +step = step
  decided(Bool.or(off,L.negative(S.bits64(node))),xs,frame,scope,off,n,node,loop,last,seq,step,{==},ok)

def Safety.satisfiable():
  ([[1n,2n,3n,4n,5n,6n,7n]],0n,0n,False{},1n,7n,0n,0n,0n,0n,{==})
