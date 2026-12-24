import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LinkedGuard.bend as K
import ./IntervalModel.bend as W
import ./IntervalTotal.bend as T
import ./IntervalGuard.bend as I
import ./EffectTotal.bend as E
import ./EffectModel.bend as V

# Under the entry condition, the search's own condition holds at each
# call, so testing it changes nothing.
def asked(+n: Nat, +a: S.Atom, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +set: Nat, +key: Nat, ok: {T.entry(sets,xs,set) == True{} : Bool}) ->
  {V.asked(True{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),S.word(set),S.word(key)) ==
   V.asked(False{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),S.word(set),S.word(key)) : S.Value}:
  +row = S.row_at(sets,set)
  +body = V.asked(False{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),S.word(set),S.word(key))
  %Equal.sym(S.Value,V.fits(S.table(sets),S.table(xs),S.word(set)),S.bit(T.entry(sets,xs,set)),I.joined(Nat.is_lt(set,S.rows(sets)),S.cell(row,0n),S.cell(row,1n),S.rows(xs))) :
    {S.choose(_,body,S.Fault{}) == body : S.Value}
  %Equal.sym(Bool,T.entry(sets,xs,set),True{},ok) : {S.choose(S.bit(_),body,S.Fault{}) == body : S.Value}
  {==}

# A walk ends at a negative cursor. Any other cursor is a row.
def agreed(+c: Cmp, +rest: Bool, +a: S.Value, +b: S.Value, ok: {Bool.or(Cmp.is_lt(c),rest) == True{} : Bool}, go: @yes: {rest == True{} : Bool} -> {a == b : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(c)),a,S.bit(False{})) == S.choose(S.bit(Cmp.is_ge(c)),b,S.bit(False{})) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: go(ok)
    case GT{}: go(ok)

def cell(+g: Bool, +j: Nat, +n: Nat, +a: S.Atom, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: S.Value, +root: Nat, +row: S.Value) -> S.Value:
  +o : S.Value = S.Good{a}
  +next = S.widen32(S.member(row,18n))
  S.seq(row,S.choose(S.binary(S.SignedGe{},S.Exact{},V.asked(g,True{},n,S.Exact{},o,S.table(sets),S.table(xs),S.widen32(S.member(row,4n)),S.widen32(S.word(root))),S.word(0n)),S.bit(True{}),
    S.seq(next,V.inner(j,g,True{},n,S.Exact{},o,S.table(sets),S.table(xs),cs,S.word(root),next))))

def opened(+inside: Bool, +r: List<&2,Nat>, +j: Nat, +n: Nat, +a: S.Atom, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: S.Value, +root: Nat,
           yes: {inside == True{} : Bool}, ok: {T.entry(sets,xs,D.wide(S.cell(r,4n))) == True{} : Bool},
           go: {V.inner(j,True{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),cs,S.word(root),S.word(D.wide(S.cell(r,18n)))) ==
                V.inner(j,False{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),cs,S.word(root),S.word(D.wide(S.cell(r,18n)))) : S.Value}) ->
  {cell(True{},j,n,a,sets,xs,cs,root,S.within(inside,S.Good{S.Row{r}})) == cell(False{},j,n,a,sets,xs,cs,root,S.within(inside,S.Good{S.Row{r}})) : S.Value}:
  +row : S.Value = S.Good{S.Row{r}}
  +o : S.Value = S.Good{a}
  +set = D.wide(S.cell(r,4n))
  +key = D.wide(root)
  +there = S.word(D.wide(S.cell(r,18n)))
  +goal = cell(False{},j,n,a,sets,xs,cs,root,row)
  %Equal.sym(Bool,inside,True{},yes) : {cell(True{},j,n,a,sets,xs,cs,root,S.within(_,row)) == cell(False{},j,n,a,sets,xs,cs,root,S.within(_,row)) : S.Value}
  %Equal.sym(S.Value,V.asked(True{},True{},n,S.Exact{},o,S.table(sets),S.table(xs),S.word(set),S.word(key)),
      V.asked(False{},True{},n,S.Exact{},o,S.table(sets),S.table(xs),S.word(set),S.word(key)),asked(n,a,sets,xs,set,key,ok)) :
    {S.choose(S.binary(S.SignedGe{},S.Exact{},_,S.word(0n)),S.bit(True{}),V.inner(j,True{},True{},n,S.Exact{},o,S.table(sets),S.table(xs),cs,S.word(root),there)) == goal : S.Value}
  %Equal.sym(S.Value,V.inner(j,True{},True{},n,S.Exact{},o,S.table(sets),S.table(xs),cs,S.word(root),there),
      V.inner(j,False{},True{},n,S.Exact{},o,S.table(sets),S.table(xs),cs,S.word(root),there),go) :
    {S.choose(S.binary(S.SignedGe{},S.Exact{},V.asked(False{},True{},n,S.Exact{},o,S.table(sets),S.table(xs),S.word(set),S.word(key)),S.word(0n)),S.bit(True{}),_) == goal : S.Value}
  {==}

def cells(k: Nat, +n: Nat, +a: S.Atom, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +root: Nat, +i: Nat,
          +runs: {S.runs(sets,0n,1n,S.rows(xs)) == True{} : Bool}, +ok: {S.linked(k,cs,18n,True{},4n,True{},S.rows(sets),i) == True{} : Bool}) ->
  {V.inner(k,True{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),S.table(cs),S.word(root),S.word(i)) ==
   V.inner(k,False{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),S.table(cs),S.word(root),S.word(i)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +r = S.row_at(cs,i)
      +set = D.wide(S.cell(r,4n))
      +there = D.wide(S.cell(r,18n))
      +inside = Nat.is_lt(i,S.rows(cs))
      +in_set = Nat.is_lt(set,S.rows(sets))
      +onward = S.linked(j,cs,18n,True{},4n,True{},S.rows(sets),there)
      +t = S.table(cs)
      agreed(Z.compare(i,0n),Bool.and(inside,Bool.and(in_set,onward)),cell(True{},j,n,a,sets,xs,t,root,S.within(inside,S.Good{S.Row{r}})),
        cell(False{},j,n,a,sets,xs,t,root,S.within(inside,S.Good{S.Row{r}})),ok,+yes =>
        +both = T.right(inside,Bool.and(in_set,onward),yes)
        +row_ok = T.left(in_set,onward,both)
        opened(inside,r,j,n,a,sets,xs,t,root,T.left(inside,Bool.and(in_set,onward),yes),
          E.both_hold(in_set,T.span(xs,S.cell(S.row_at(sets,set),0n),S.cell(S.row_at(sets,set),1n)),row_ok,E.run_at(sets,xs,set,runs,row_ok)),
          cells(j,n,a,sets,xs,cs,root,there,runs,T.right(in_set,onward,both))))

# One alternative. Its row and the frame are known to be there.
def alternative(+g: Bool, +j: Nat, +m: Nat, +n: Nat, +a: S.Atom, +rs: S.Value, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: S.Value, +fs: S.Value, +frame: Nat,
                +v4: S.Value, +next: S.Value, +first: S.Value) -> S.Value:
  +o : S.Value = S.Good{a}
  +s = S.table(sets)
  +t = S.table(xs)
  +rest = S.seq(next,V.outer(j,m,g,True{},n,S.Exact{},o,rs,s,t,cs,fs,S.word(frame),next))
  +reply = S.seq(first,V.inner(m,g,True{},n,S.Exact{},o,s,t,cs,v4,first))
  S.seq(v4,S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},v4,S.word(0n)),
    S.binary(S.Eq{},S.Exact{},S.widen32(V.read(rs,S.widen32(v4),1n)),S.word(frame))),S.seq(reply,S.choose(reply,S.bit(True{}),rest)),rest))

def entered(+inside: Bool, +seen: Bool, +f: Nat, +root: Nat, +to: Nat, +j: Nat, +m: Nat, +n: Nat, +a: S.Atom, +rs: S.Value, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>,
            +cs: S.Value, +fs: S.Value, +frame: Nat, yes: {inside == True{} : Bool}, there: {seen == True{} : Bool},
            here: {V.inner(m,True{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),cs,S.word(root),S.word(f)) ==
                   V.inner(m,False{},True{},n,S.Exact{},S.Good{a},S.table(sets),S.table(xs),cs,S.word(root),S.word(f)) : S.Value},
            go: {V.outer(j,m,True{},True{},n,S.Exact{},S.Good{a},rs,S.table(sets),S.table(xs),cs,fs,S.word(frame),S.word(to)) ==
                 V.outer(j,m,False{},True{},n,S.Exact{},S.Good{a},rs,S.table(sets),S.table(xs),cs,fs,S.word(frame),S.word(to)) : S.Value}) ->
  {alternative(True{},j,m,n,a,rs,sets,xs,cs,fs,frame,S.within(inside,S.word(root)),S.within(inside,S.word(to)),S.within(seen,S.word(f))) ==
   alternative(False{},j,m,n,a,rs,sets,xs,cs,fs,frame,S.within(inside,S.word(root)),S.within(inside,S.word(to)),S.within(seen,S.word(f))) : S.Value}:
  +o : S.Value = S.Good{a}
  +s = S.table(sets)
  +t = S.table(xs)
  +goal = alternative(False{},j,m,n,a,rs,sets,xs,cs,fs,frame,S.word(root),S.word(to),S.word(f))
  +test = S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.word(root),S.word(0n)),S.binary(S.Eq{},S.Exact{},S.widen32(V.read(rs,S.widen32(S.word(root)),1n)),S.word(frame)))
  +rest = V.outer(j,m,True{},True{},n,S.Exact{},o,rs,s,t,cs,fs,S.word(frame),S.word(to))
  +rest2 = V.outer(j,m,False{},True{},n,S.Exact{},o,rs,s,t,cs,fs,S.word(frame),S.word(to))
  +mine = V.inner(m,True{},True{},n,S.Exact{},o,s,t,cs,S.word(root),S.word(f))
  +mine2 = V.inner(m,False{},True{},n,S.Exact{},o,s,t,cs,S.word(root),S.word(f))
  %Equal.sym(Bool,inside,True{},yes) :
    {alternative(True{},j,m,n,a,rs,sets,xs,cs,fs,frame,S.within(_,S.word(root)),S.within(_,S.word(to)),S.within(seen,S.word(f))) ==
     alternative(False{},j,m,n,a,rs,sets,xs,cs,fs,frame,S.within(_,S.word(root)),S.within(_,S.word(to)),S.within(seen,S.word(f))) : S.Value}
  %Equal.sym(Bool,seen,True{},there) :
    {alternative(True{},j,m,n,a,rs,sets,xs,cs,fs,frame,S.word(root),S.word(to),S.within(_,S.word(f))) ==
     alternative(False{},j,m,n,a,rs,sets,xs,cs,fs,frame,S.word(root),S.word(to),S.within(_,S.word(f))) : S.Value}
  %Equal.sym(S.Value,mine,mine2,here) : {S.choose(test,S.seq(_,S.choose(_,S.bit(True{}),rest)),rest) == goal : S.Value}
  %Equal.sym(S.Value,rest,rest2,go) : {S.choose(test,S.seq(mine2,S.choose(mine2,S.bit(True{}),_)),_) == goal : S.Value}
  {==}

def alternatives(k: Nat, +m: Nat, +n: Nat, +a: S.Atom, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
                 +frames: List<&2,List<&2,Nat>>, +frame: Nat, +i: Nat, +runs: {S.runs(sets,0n,1n,S.rows(xs)) == True{} : Bool},
                 +seen: {Nat.is_lt(frame,S.rows(frames)) == True{} : Bool}, +linked: {S.linked(m,cs,18n,True{},4n,True{},S.rows(sets),S.cell(S.row_at(frames,frame),16n)) == True{} : Bool},
                 +ok: {S.linked(k,xs,4n,True{},0n,True{},S.rows(roots),D.wide(i)) == True{} : Bool}) ->
  {V.outer(k,m,True{},True{},n,S.Exact{},S.Good{a},S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(frame),S.word(i)) ==
   V.outer(k,m,False{},True{},n,S.Exact{},S.Good{a},S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(frame),S.word(i)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +row = S.row_at(xs,D.wide(i))
      +root = S.cell(row,0n)
      +to = S.cell(row,4n)
      +f = S.cell(S.row_at(frames,frame),16n)
      +inside = Nat.is_lt(D.wide(i),S.rows(xs))
      +holds = Nat.is_lt(frame,S.rows(frames))
      +in_roots = Nat.is_lt(D.wide(root),S.rows(roots))
      +onward = S.linked(j,xs,4n,True{},0n,True{},S.rows(roots),D.wide(to))
      +rs = S.table(roots)
      +ct = S.table(cs)
      +fs = S.table(frames)
      agreed(Z.compare32(i,0n),Bool.and(inside,Bool.and(in_roots,onward)),
        alternative(True{},j,m,n,a,rs,sets,xs,ct,fs,frame,S.within(inside,S.word(root)),S.within(inside,S.word(to)),S.within(holds,S.word(f))),
        alternative(False{},j,m,n,a,rs,sets,xs,ct,fs,frame,S.within(inside,S.word(root)),S.within(inside,S.word(to)),S.within(holds,S.word(f))),
        (%Equal.sym(Cmp,Z.compare32(i,0n),Z.compare(D.wide(i),0n),K.zero(i)) : {Bool.or(Cmp.is_lt(_),Bool.and(inside,Bool.and(in_roots,onward))) == True{} : Bool} ok),+yes =>
        entered(inside,holds,f,root,to,j,m,n,a,rs,sets,xs,ct,fs,frame,T.left(inside,Bool.and(in_roots,onward),yes),seen,
          cells(m,n,a,sets,xs,cs,root,f,runs,linked),
          alternatives(j,m,n,a,roots,sets,xs,cs,frames,frame,to,runs,seen,linked,T.right(in_roots,onward,T.right(inside,Bool.and(in_roots,onward),yes)))))

def begun(+inside: Bool, +i: Nat, +k: Nat, +m: Nat, +n: Nat, +a: S.Atom, +rs: S.Value, +s: S.Value, +t: S.Value, +cs: S.Value, +fs: S.Value, +frame: Nat, yes: {inside == True{} : Bool},
          go: {V.outer(k,m,True{},True{},n,S.Exact{},S.Good{a},rs,s,t,cs,fs,S.word(frame),S.word(i)) == V.outer(k,m,False{},True{},n,S.Exact{},S.Good{a},rs,s,t,cs,fs,S.word(frame),S.word(i)) : S.Value}) ->
  {S.seq(S.within(inside,S.word(i)),V.outer(k,m,True{},True{},n,S.Exact{},S.Good{a},rs,s,t,cs,fs,S.word(frame),S.within(inside,S.word(i)))) ==
   S.seq(S.within(inside,S.word(i)),V.outer(k,m,False{},True{},n,S.Exact{},S.Good{a},rs,s,t,cs,fs,S.word(frame),S.within(inside,S.word(i)))) : S.Value}:
  %Equal.sym(Bool,inside,True{},yes) :
    {S.seq(S.within(_,S.word(i)),V.outer(k,m,True{},True{},n,S.Exact{},S.Good{a},rs,s,t,cs,fs,S.word(frame),S.within(_,S.word(i)))) ==
     S.seq(S.within(_,S.word(i)),V.outer(k,m,False{},True{},n,S.Exact{},S.Good{a},rs,s,t,cs,fs,S.word(frame),S.within(_,S.word(i)))) : S.Value}
  go

def walked(+n: Nat, +a: S.Atom, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
           +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat, +ok: {E.entry(roots,sets,xs,cs,frames,place,frame) == True{} : Bool}) ->
  {V.walk(1n+S.rows(xs),1n+S.rows(cs),True{},True{},n,S.Exact{},S.Good{a},S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(place),S.word(frame)) ==
   V.walk(1n+S.rows(xs),1n+S.rows(cs),False{},True{},n,S.Exact{},S.Good{a},S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),S.word(place),S.word(frame)) : S.Value}:
  +k : Nat = 1n+S.rows(xs)
  +m : Nat = 1n+S.rows(cs)
  +i = S.cell(S.row_at(sets,place),0n)
  +x = Nat.is_lt(place,S.rows(sets))
  +b = Nat.is_lt(frame,S.rows(frames))
  +c = S.linked(k,xs,4n,True{},0n,True{},S.rows(roots),D.wide(i))
  +d = S.linked(m,cs,18n,True{},4n,True{},S.rows(sets),S.cell(S.row_at(frames,frame),16n))
  +e = S.runs(sets,0n,1n,S.rows(xs))
  +ab = T.left(Bool.and(x,b),Bool.and(c,Bool.and(d,e)),ok)
  +cde = T.right(Bool.and(x,b),Bool.and(c,Bool.and(d,e)),ok)
  +de = T.right(c,Bool.and(d,e),cde)
  begun(x,i,k,m,n,a,S.table(roots),S.table(sets),S.table(xs),S.table(cs),S.table(frames),frame,T.left(x,b,ab),
    alternatives(k,m,n,a,roots,sets,xs,cs,frames,frame,i,T.right(d,e,de),T.right(x,b,ab),T.left(d,e,de),T.left(c,Bool.and(d,e),cde)))
