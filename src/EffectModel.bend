import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./IntervalSpec.bend as I
import ./IntervalModel.bend as V
import ./EffectSpec.bend as E

# Both walks over arbitrary values. The source (strict) names a value
# before it is used where the model does not.
def read(t: S.Value, i: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,t,S.apply(~S.pair,i,S.word(k)))

# The condition a checked build tests before the search. The set is a
# row of its table, and the run it names is inside the other table.
def fits(+s: S.Value, +t: S.Value, +i: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},i,S.length(s)),S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},V.cell(s,i,1n),S.word(0n)),
    S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.invert(S.binary(S.SignedLt32{},S.Exact{},read(s,i,0n),S.word(0n))),
      S.invert(S.binary(S.SignedLt32{},S.Exact{},read(s,i,1n),S.word(0n)))),
      S.binary(S.Le{},S.Exact{},S.apply(~S.endpoint,V.cell(s,i,0n),V.cell(s,i,1n)),S.length(t)))))

def gate(guarded: Bool, test: S.Value, v: S.Value) -> S.Value:
  match guarded:
    case True{}: S.choose(test,v,S.Fault{})
    case False{}: v

def asked(+g: Bool, +strict: Bool, +n: Nat, +p: S.Policy, +o: S.Value, +s: S.Value, +t: S.Value, +i: S.Value, +x: S.Value) -> S.Value:
  S.seq(o,S.seq(i,S.seq(x,gate(g,fits(s,t,i),V.body(strict,n,p,t,x,V.cell(s,i,0n),V.cell(s,i,1n))))))

def inner(k: Nat, +g: Bool, +strict: Bool, +n: Nat, +p: S.Policy, +o: S.Value, +s: S.Value, +t: S.Value, +cs: S.Value, +v4: S.Value, +v5: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+j:
      +row = S.apply(~S.index,cs,v5)
      +next = S.widen32(S.member(row,18n))
      S.choose(S.binary(S.SignedGe{},S.Exact{},v5,S.word(0n)),S.seq(row,S.choose(S.binary(S.SignedGe{},S.Exact{},
        asked(g,strict,n,p,o,s,t,S.widen32(S.member(row,4n)),S.widen32(v4)),S.word(0n)),S.bit(True{}),S.seq(next,inner(j,g,strict,n,p,o,s,t,cs,v4,next)))),S.bit(False{}))

def outer(k: Nat, +m: Nat, +g: Bool, +strict: Bool, +n: Nat, +p: S.Policy, +o: S.Value, +rs: S.Value, +s: S.Value, +t: S.Value, +cs: S.Value, +fs: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+j:
      +i = S.widen32(v3)
      +v4 = read(t,i,0n)
      +next = read(t,i,4n)
      +rest = S.seq(next,outer(j,m,g,strict,n,p,o,rs,s,t,cs,fs,v2,next))
      +first = read(fs,v2,16n)
      +reply = V.held(strict,first,inner(m,g,strict,n,p,o,s,t,cs,v4,first))
      S.choose(S.binary(S.SignedGe32{},S.Exact{},v3,S.word(0n)),S.seq(v4,S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},v4,S.word(0n)),
        S.binary(S.Eq{},S.Exact{},S.widen32(read(rs,S.widen32(v4),1n)),v2)),V.held(strict,reply,S.choose(reply,S.bit(True{}),rest)),rest)),S.bit(False{}))

def walk(+k: Nat, +m: Nat, +g: Bool, +strict: Bool, +n: Nat, +p: S.Policy, +o: S.Value, +rs: S.Value, +s: S.Value, +t: S.Value, +cs: S.Value, +fs: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  +first = read(s,v1,0n)
  S.seq(first,outer(k,m,g,strict,n,p,o,rs,s,t,cs,fs,v2,first))

def hit(+b: Bool, +v: S.Value, +q: E.Answer(), ok: {v == E.value(q) : S.Value}) ->
  {S.choose(S.bit(b),S.bit(True{}),v) == E.value(Bool.pick(E.Answer(),b,Some{True{}},q)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: ok

def turned(+r: I.Reply, +v: S.Value, +q: E.Answer(), ok: {v == E.value(q) : S.Value}) ->
  {S.choose(S.binary(S.SignedGe{},S.Exact{},I.value(r),S.word(0n)),S.bit(True{}),v) == E.value(E.found(r,q)) : S.Value}:
  match r:
    case I.Broken{}: {==}
    case I.Missing{}: ok
    case I.At{i}: hit(Cmp.is_ge(Z.compare(i,0n)),v,q,ok)

def cell(+more: Bool, +inside: Bool, +row: List<&2,Nat>, +strict: Bool, +n: Nat, +p: S.Policy, +a: S.Atom, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>,
         +root: Nat, +v: S.Value, +q: E.Answer(), ok: {v == E.value(q) : S.Value}) ->
  {S.choose(S.bit(more),S.seq(S.within(inside,S.Good{S.Row{row}}),S.choose(S.binary(S.SignedGe{},S.Exact{},
     V.call(strict,1n+n,p,S.Good{a},S.table(sets),S.table(xs),S.widen32(S.member(S.within(inside,S.Good{S.Row{row}}),4n)),S.widen32(S.word(root))),S.word(0n)),
     S.bit(True{}),S.seq(S.widen32(S.member(S.within(inside,S.Good{S.Row{row}}),18n)),v))),S.bit(False{})) ==
   E.value(Bool.pick(E.Answer(),more,E.need(inside,E.found(I.find(1n+n,p,sets,xs,D.wide(S.cell(row,4n)),D.wide(root)),q)),Some{False{}})) : S.Value}:
  match more inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +set = D.wide(S.cell(row,4n))
      +key = D.wide(root)
      %Equal.sym(S.Value,V.call(strict,1n+n,p,S.Good{a},S.table(sets),S.table(xs),S.word(set),S.word(key)),I.value(I.find(1n+n,p,sets,xs,set,key)),
          V.found(strict,n,p,a,sets,xs,set,key)) :
        {S.choose(S.binary(S.SignedGe{},S.Exact{},_,S.word(0n)),S.bit(True{}),v) == E.value(E.found(I.find(1n+n,p,sets,xs,set,key),q)) : S.Value}
      turned(I.find(1n+n,p,sets,xs,set,key),v,q,ok)

# Where the walk goes next is only read from a row of the table.
def onward(+more: Bool, +inside: Bool, +row: List<&2,Nat>, +c: S.Value, +j: Nat, +strict: Bool, +n: Nat, +p: S.Policy, +o: S.Value, +s: S.Value, +t: S.Value, +cs: S.Value, +v4: S.Value) ->
  {S.choose(S.bit(more),S.seq(S.within(inside,S.Good{S.Row{row}}),S.choose(c,S.bit(True{}),
     S.seq(S.widen32(S.member(S.within(inside,S.Good{S.Row{row}}),18n)),inner(j,False{},strict,n,p,o,s,t,cs,v4,S.widen32(S.member(S.within(inside,S.Good{S.Row{row}}),18n)))))),S.bit(False{})) ==
   S.choose(S.bit(more),S.seq(S.within(inside,S.Good{S.Row{row}}),S.choose(c,S.bit(True{}),
     S.seq(S.widen32(S.member(S.within(inside,S.Good{S.Row{row}}),18n)),inner(j,False{},strict,n,p,o,s,t,cs,v4,S.word(D.wide(S.cell(row,18n))))))),S.bit(False{})) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def cells(k: Nat, +strict: Bool, +n: Nat, +p: S.Policy, +a: S.Atom, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +root: Nat, +i: Nat) ->
  {inner(k,False{},strict,1n+n,p,S.Good{a},S.table(sets),S.table(xs),S.table(cs),S.word(root),S.word(i)) == E.value(E.cells(k,1n+n,p,sets,xs,cs,D.wide(root),i)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +more = Cmp.is_ge(Z.compare(i,0n))
      +inside = Nat.is_lt(i,S.rows(cs))
      +row = S.row_at(cs,i)
      +t = S.table(xs)
      +s = S.table(sets)
      +c = S.binary(S.SignedGe{},S.Exact{},V.call(strict,1n+n,p,S.Good{a},s,t,S.widen32(S.member(S.within(inside,S.Good{S.Row{row}}),4n)),S.widen32(S.word(root))),S.word(0n))
      +there = D.wide(S.cell(row,18n))
      Equal.trans(S.Value,inner(1n+j,False{},strict,1n+n,p,S.Good{a},s,t,S.table(cs),S.word(root),S.word(i)),
        S.choose(S.bit(more),S.seq(S.within(inside,S.Good{S.Row{row}}),S.choose(c,S.bit(True{}),
          S.seq(S.widen32(S.member(S.within(inside,S.Good{S.Row{row}}),18n)),inner(j,False{},strict,1n+n,p,S.Good{a},s,t,S.table(cs),S.word(root),S.word(there))))),S.bit(False{})),
        E.value(E.cells(1n+j,1n+n,p,sets,xs,cs,D.wide(root),i)),
        onward(more,inside,row,c,j,strict,1n+n,p,S.Good{a},s,t,S.table(cs),S.word(root)),
        cell(more,inside,row,strict,n,p,a,sets,xs,root,inner(j,False{},strict,1n+n,p,S.Good{a},s,t,S.table(cs),S.word(root),S.word(there)),
          E.cells(j,1n+n,p,sets,xs,cs,D.wide(root),there),cells(j,strict,n,p,a,sets,xs,cs,root,there)))

# The walk over the cells, started from the frame's first cell.
def started(+inside: Bool, +strict: Bool, +m: Nat, +n: Nat, +p: S.Policy, +a: S.Atom, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
            +root: Nat, +f: Nat) ->
  {V.held(strict,S.within(inside,S.word(f)),inner(1n+m,False{},strict,1n+n,p,S.Good{a},S.table(sets),S.table(xs),S.table(cs),S.word(root),S.within(inside,S.word(f)))) ==
   E.value(E.need(inside,E.cells(1n+m,1n+n,p,sets,xs,cs,D.wide(root),f))) : S.Value}:
  match inside strict:
    case True{} True{}: cells(1n+m,True{},n,p,a,sets,xs,cs,root,f)
    case True{} False{}: cells(1n+m,False{},n,p,a,sets,xs,cs,root,f)
    case False{} True{}: {==}
    case False{} False{}: {==}

def answered(+strict: Bool, +q: E.Answer(), +r: E.Answer()) ->
  {V.held(strict,E.value(q),S.choose(E.value(q),S.bit(True{}),E.value(r))) == E.value(E.either(q,r)) : S.Value}:
  match strict q:
    case True{} None{}: {==}
    case True{} Some{True{}}: {==}
    case True{} Some{False{}}: {==}
    case False{} None{}: {==}
    case False{} Some{True{}}: {==}
    case False{} Some{False{}}: {==}

def decided(+same: Bool, +strict: Bool, +q: E.Answer(), +r: E.Answer()) ->
  {S.choose(S.bit(same),V.held(strict,E.value(q),S.choose(E.value(q),S.bit(True{}),E.value(r))),E.value(r)) ==
   E.value(Bool.pick(E.Answer(),same,E.either(q,r),r)) : S.Value}:
  match same:
    case True{}: answered(strict,q,r)
    case False{}: {==}

def named(+some: Bool, +inside: Bool, +w: Nat, +frame: Nat, +strict: Bool, +q: E.Answer(), +r: E.Answer()) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(some),S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(w))),S.word(frame))),
     V.held(strict,E.value(q),S.choose(E.value(q),S.bit(True{}),E.value(r))),E.value(r)) ==
   E.value(Bool.pick(E.Answer(),some,E.need(inside,Bool.pick(E.Answer(),Nat.is_eq(D.wide(w),frame),E.either(q,r),r)),r)) : S.Value}:
  match some inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: decided(Nat.is_eq(D.wide(w),frame),strict,q,r)

def alone(+more: Bool, +some: Bool, +holds: Bool, +w: Nat, +frame: Nat, +strict: Bool, +q: E.Answer(), +r: E.Answer()) ->
  {S.choose(S.bit(more),S.choose(S.binary(S.And{},S.Exact{},S.bit(some),S.binary(S.Eq{},S.Exact{},S.widen32(S.within(holds,S.word(w))),S.word(frame))),
     V.held(strict,E.value(q),S.choose(E.value(q),S.bit(True{}),E.value(r))),E.value(r)),S.bit(False{})) ==
   E.value(Bool.pick(E.Answer(),more,Bool.pick(E.Answer(),some,E.need(holds,Bool.pick(E.Answer(),Nat.is_eq(D.wide(w),frame),E.either(q,r),r)),r),Some{False{}})) : S.Value}:
  match more:
    case True{}: named(some,holds,w,frame,strict,q,r)
    case False{}: {==}

def alternative(+more: Bool, +root: Nat, +holds: Bool, +w: Nat, +frame: Nat, +strict: Bool, +asked: S.Value, +q: E.Answer(), +rest: S.Value, +r: E.Answer(),
                a: {asked == E.value(q) : S.Value}, b: {rest == E.value(r) : S.Value}) ->
  {S.choose(S.bit(more),S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.word(root),S.word(0n)),
     S.binary(S.Eq{},S.Exact{},S.widen32(S.within(holds,S.word(w))),S.word(frame))),V.held(strict,asked,S.choose(asked,S.bit(True{}),rest)),rest),S.bit(False{})) ==
   E.value(Bool.pick(E.Answer(),more,Bool.pick(E.Answer(),Nat.is_ne(root,0n),E.need(holds,Bool.pick(E.Answer(),Nat.is_eq(D.wide(w),frame),E.either(q,r),r)),r),Some{False{}})) : S.Value}:
  +goal = E.value(Bool.pick(E.Answer(),more,Bool.pick(E.Answer(),Nat.is_ne(root,0n),E.need(holds,Bool.pick(E.Answer(),Nat.is_eq(D.wide(w),frame),E.either(q,r),r)),r),Some{False{}}))
  %Equal.sym(S.Value,asked,E.value(q),a) :
    {S.choose(S.bit(more),S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.word(root),S.word(0n)),
     S.binary(S.Eq{},S.Exact{},S.widen32(S.within(holds,S.word(w))),S.word(frame))),V.held(strict,_,S.choose(_,S.bit(True{}),rest)),rest),S.bit(False{})) == goal : S.Value}
  %Equal.sym(S.Value,rest,E.value(r),b) :
    {S.choose(S.bit(more),S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.word(root),S.word(0n)),
     S.binary(S.Eq{},S.Exact{},S.widen32(S.within(holds,S.word(w))),S.word(frame))),V.held(strict,E.value(q),S.choose(E.value(q),S.bit(True{}),_)),_),S.bit(False{})) == goal : S.Value}
  alone(more,Nat.is_ne(root,0n),holds,w,frame,strict,q,r)

# Outside the table the read of the root fails first.
def outside(+more: Bool, +v: S.Value, +q: E.Answer()) ->
  {S.choose(S.bit(more),S.seq(S.Fault{},v),S.bit(False{})) == E.value(Bool.pick(E.Answer(),more,E.need(False{},q),Some{False{}})) : S.Value}:
  match more:
    case True{}: {==}
    case False{}: {==}

def visited(+strict: Bool, +j: Nat, +m: Nat, +n: Nat, +p: S.Policy, +a: S.Atom, +rs: S.Value, +s: S.Value, +t: S.Value, +cs: S.Value, +fs: S.Value, +frame: Nat, +i: Nat,
            +inside: Bool, +root: Nat, +next: Nat) -> S.Value:
  +v4 = S.within(inside,S.word(root))
  +to = S.within(inside,S.word(next))
  +first = read(fs,S.word(frame),16n)
  +rest = S.seq(to,outer(j,1n+m,False{},strict,1n+n,p,S.Good{a},rs,s,t,cs,fs,S.word(frame),to))
  +asked = V.held(strict,first,inner(1n+m,False{},strict,1n+n,p,S.Good{a},s,t,cs,v4,first))
  S.choose(S.bit(Cmp.is_ge(Z.compare32(i,0n))),S.seq(v4,S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},v4,S.word(0n)),
    S.binary(S.Eq{},S.Exact{},S.widen32(read(rs,S.widen32(v4),1n)),S.word(frame))),V.held(strict,asked,S.choose(asked,S.bit(True{}),rest)),rest)),S.bit(False{}))

def visit(+inside: Bool, +strict: Bool, +j: Nat, +m: Nat, +n: Nat, +p: S.Policy, +a: S.Atom, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>,
          +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +frame: Nat, +i: Nat, +root: Nat, +next: Nat, +r: E.Answer(),
          ok: {outer(j,1n+m,False{},strict,1n+n,p,S.Good{a},S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(frame),S.word(next)) == E.value(r) : S.Value}) ->
  {visited(strict,j,m,n,p,a,S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),frame,i,inside,root,next) ==
   E.value(Bool.pick(E.Answer(),Cmp.is_ge(Z.compare32(i,0n)),E.need(inside,
     Bool.pick(E.Answer(),Nat.is_ne(root,0n),E.need(Nat.is_lt(D.wide(root),S.rows(roots)),
       Bool.pick(E.Answer(),Nat.is_eq(E.wide(roots,D.wide(root),1n),frame),E.either(E.need(Nat.is_lt(frame,S.rows(frames)),
         E.cells(1n+m,1n+n,p,sets,xs,cs,D.wide(root),S.cell(S.row_at(frames,frame),16n))),r),r)),r)),Some{False{}})) : S.Value}:
  match inside:
    case False{}: outside(Cmp.is_ge(Z.compare32(i,0n)),S.Fault{},Some{False{}})
    case True{}:
      +holds = Nat.is_lt(frame,S.rows(frames))
      +f = S.cell(S.row_at(frames,frame),16n)
      +first = S.within(holds,S.word(f))
      +o : S.Value = S.Good{a}
      alternative(Cmp.is_ge(Z.compare32(i,0n)),root,Nat.is_lt(D.wide(root),S.rows(roots)),S.cell(S.row_at(roots,D.wide(root)),1n),frame,strict,
        V.held(strict,first,inner(1n+m,False{},strict,1n+n,p,o,S.table(sets),S.table(xs),S.table(cs),S.word(root),first)),
        E.need(holds,E.cells(1n+m,1n+n,p,sets,xs,cs,D.wide(root),f)),
        outer(j,1n+m,False{},strict,1n+n,p,o,S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(frame),S.word(next)),r,
        started(holds,strict,m,n,p,a,sets,xs,cs,root,f),ok)

def alternatives(k: Nat, +strict: Bool, +m: Nat, +n: Nat, +p: S.Policy, +a: S.Atom, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>,
                 +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +frame: Nat, +i: Nat) ->
  {outer(k,1n+m,False{},strict,1n+n,p,S.Good{a},S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(frame),S.word(i)) ==
   E.value(E.alternatives(k,1n+m,1n+n,p,roots,sets,xs,cs,frames,frame,i)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +row = S.row_at(xs,D.wide(i))
      +next = S.cell(row,4n)
      visit(Nat.is_lt(D.wide(i),S.rows(xs)),strict,j,m,n,p,a,roots,sets,xs,cs,frames,frame,i,S.cell(row,0n),next,
        E.alternatives(j,1n+m,1n+n,p,roots,sets,xs,cs,frames,frame,next),alternatives(j,strict,m,n,p,a,roots,sets,xs,cs,frames,frame,next))

def opened(+inside: Bool, +strict: Bool, +k: Nat, +m: Nat, +n: Nat, +p: S.Policy, +a: S.Atom, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>,
           +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +frame: Nat, +i: Nat) ->
  {S.seq(S.within(inside,S.word(i)),outer(k,1n+m,False{},strict,1n+n,p,S.Good{a},S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(frame),S.within(inside,S.word(i)))) ==
   E.value(E.need(inside,E.alternatives(k,1n+m,1n+n,p,roots,sets,xs,cs,frames,frame,i))) : S.Value}:
  match inside:
    case True{}: alternatives(k,strict,m,n,p,a,roots,sets,xs,cs,frames,frame,i)
    case False{}: {==}

def walked(+strict: Bool, +k: Nat, +m: Nat, +n: Nat, +p: S.Policy, +a: S.Atom, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>,
           +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat) ->
  {walk(k,1n+m,False{},strict,1n+n,p,S.Good{a},S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(place),S.word(frame)) ==
   E.value(E.walk(k,1n+m,1n+n,p,roots,sets,xs,cs,frames,place,frame)) : S.Value}:
  opened(Nat.is_lt(place,S.rows(sets)),strict,k,m,n,p,a,roots,sets,xs,cs,frames,frame,S.cell(S.row_at(sets,place),0n))
