import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Contracts.bend as K
import ./Capture.bend as C
import ./Model.bend as M
import ./Cursor32.bend as D
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./IntervalTotal.bend as T
import ./EffectSpec.bend as E
import ./EffectModel.bend as V
import ./EffectSource.bend as X
import ./EffectAnswer.bend as N
import ./EffectTotal.bend as F
import ./EffectGuard.bend as H

def Laws.recursive(roots,sets,xs,cs,frames,place,frame):
  N.exact(roots,sets,xs,cs,frames,place,frame)

def translation(+roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat) ->
  {M.run(roots,sets,xs,cs,frames,place,frame) == S.predicate(G.eval(C.tree(),C.inputs(roots,sets,xs,cs,frames,place,frame),S.Exact{})) : Maybe<&2,Bool>}:
  +r = E.result(S.Exact{},roots,sets,xs,cs,frames,place,frame)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(roots,sets,xs,cs,frames,place,frame),S.Exact{}),E.value(r),N.source(roots,sets,xs,cs,frames,place,frame,S.Exact{})) :
    {M.run(roots,sets,xs,cs,frames,place,frame) == S.predicate(_) : Maybe<&2,Bool>}
  %Equal.sym(E.Answer(),M.run(roots,sets,xs,cs,frames,place,frame),r,N.exact(roots,sets,xs,cs,frames,place,frame)) : {_ == S.predicate(E.value(r)) : Maybe<&2,Bool>}
  Equal.sym(E.Answer(),S.predicate(E.value(r)),r,N.observed(r))

def flat(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool) ->
  {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.binary(S.And{},S.Exact{},S.bit(c),S.binary(S.And{},S.Exact{},S.bit(d),S.bit(e)))) ==
   S.bit(Bool.and(Bool.and(a,b),Bool.and(c,Bool.and(d,e)))) : S.Value}:
  match a b c d:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

# The rows the two chains start from are read once their numbers are known.
def joined(+a: Bool, +b: Bool, +i: Nat, +f: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +e: Bool) ->
  {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.binary(S.And{},S.Exact{},S.check_rows(S.widen32(S.within(a,S.word(i))),S.table(xs),4n,True{},0n,True{},S.table(ys)),
     S.binary(S.And{},S.Exact{},S.check_rows(S.within(b,S.word(f)),S.table(cs),18n,True{},4n,True{},S.table(zs)),S.bit(e)))) ==
   S.bit(Bool.and(Bool.and(a,b),Bool.and(S.linked(1n+S.rows(xs),xs,4n,True{},0n,True{},S.rows(ys),D.wide(i)),
     Bool.and(S.linked(1n+S.rows(cs),cs,18n,True{},4n,True{},S.rows(zs),f),e)))) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: flat(True{},True{},S.linked(1n+S.rows(xs),xs,4n,True{},0n,True{},S.rows(ys),D.wide(i)),S.linked(1n+S.rows(cs),cs,18n,True{},4n,True{},S.rows(zs),f),e)

def admitted(+roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat) ->
  {G.eval(Requires.entry(),C.inputs(roots,sets,xs,cs,frames,place,frame),S.Exact{}) == S.bit(F.entry(roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame))) : S.Value}:
  +v1 = S.bits64(place)
  +v2 = S.bits64(frame)
  joined(Nat.is_lt(v1,S.rows(sets)),Nat.is_lt(v2,S.rows(frames)),S.cell(S.row_at(sets,v1),0n),S.cell(S.row_at(frames,v2),16n),xs,roots,cs,sets,S.runs(sets,0n,1n,S.rows(xs)))

def allowed(+roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat,
            ok: {G.eval(Requires.entry(),C.inputs(roots,sets,xs,cs,frames,place,frame),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {F.entry(roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) == True{} : Bool}:
  T.truth(F.entry(roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)),(%admitted(roots,sets,xs,cs,frames,place,frame) : {_ == S.bit(True{}) : S.Value} ok))

def Safety.total(roots,sets,xs,cs,frames,place,frame,ok):
  +roots = roots
  +sets = sets
  +xs = xs
  +cs = cs
  +frames = frames
  +place = place
  +frame = frame
  %Equal.sym(E.Answer(),M.run(roots,sets,xs,cs,frames,place,frame),E.result(S.Exact{},roots,sets,xs,cs,frames,place,frame),N.exact(roots,sets,xs,cs,frames,place,frame)) :
    (&b:Bool -> {_ == Some{b} : Maybe<&2,Bool>})
  F.total(S.Exact{},roots,sets,xs,cs,frames,place,frame,allowed(roots,sets,xs,cs,frames,place,frame,ok))

# A chain ends at any negative row number.
def ended(+k: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +column: Nat, +limit: Nat, +i: Nat, low: {Z.compare(i,0n) == LT{} : Cmp}) ->
  {S.linked(1n+k,xs,key,True{},column,True{},limit,i) == True{} : Bool}:
  %Equal.sym(Cmp,Z.compare(i,0n),LT{},low) : {Bool.or(Cmp.is_lt(_),Bool.and(Nat.is_lt(i,S.rows(xs)),Bool.and(Nat.is_lt(D.wide(S.cell(S.row_at(xs,i),column)),limit),
    S.linked(k,xs,key,True{},column,True{},limit,D.wide(S.cell(S.row_at(xs,i),key)))))) == True{} : Bool}
  {==}

def cell(w: Nat) -> List<&2,Nat>:
  [0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,w]

def zero() -> List<&2,Nat>:
  [0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n]

# The place holds no alternative, and the frame has one cell, whose set
# is empty and which names no next cell.
def sample(+w: Nat, sign: {Z.high(31n,w) == True{} : Bool}) -> {F.entry([],[[w,0n]],[],[cell(w)],[zero()],0n,0n) == True{} : Bool}:
  +low = D.negative(w,sign)
  %Equal.sym(Bool,S.linked(1n,[],4n,True{},0n,True{},0n,D.wide(w)),True{},ended(0n,[],4n,0n,0n,D.wide(w),low)) :
    {Bool.and(_,Bool.and(S.linked(1n,[cell(w)],18n,True{},4n,True{},1n,D.wide(w)),True{})) == True{} : Bool}
  %Equal.sym(Bool,S.linked(1n,[cell(w)],18n,True{},4n,True{},1n,D.wide(w)),True{},ended(0n,[cell(w)],18n,4n,1n,D.wide(w),low)) :
    {Bool.and(_,True{}) == True{} : Bool}
  {==}

def witness(+w: Nat, sign: {Z.high(31n,w) == True{} : Bool}) ->
  (&p0:List<&2,List<&2,Nat>> -> (&p1:List<&2,List<&2,Nat>> -> (&p2:List<&2,List<&2,Nat>> -> (&p3:List<&2,List<&2,Nat>> -> (&p4:List<&2,List<&2,Nat>> -> (&p5:Nat -> (&p6:Nat ->
    {G.eval(Requires.entry(),C.inputs(p0,p1,p2,p3,p4,p5,p6),S.Exact{}) == S.bit(True{}) : S.Value}))))))):
  ([],([[w,0n]],([],([cell(w)],([zero()],(0n,(0n,
    Equal.trans(S.Value,G.eval(Requires.entry(),C.inputs([],[[w,0n]],[],[cell(w)],[zero()],0n,0n),S.Exact{}),S.bit(F.entry([],[[w,0n]],[],[cell(w)],[zero()],0n,0n)),S.bit(True{}),
      admitted([],[[w,0n]],[],[cell(w)],[zero()],0n,0n),
      (%Equal.sym(Bool,F.entry([],[[w,0n]],[],[cell(w)],[zero()],0n,0n),True{},sample(w,sign)) : {S.bit(_) == S.bit(True{}) : S.Value} {==})))))))))

def Safety.satisfiable():
  witness(Z.weight(31n),D.high(31n))

def guarded(+n: Nat, same: {1n+n == 65n : Nat}) -> {X.capped(True{},1n+n) == K.enforce(C.tree(),Requires.rules()) : G.Expr}:
  %Equal.sym(Nat,1n+n,65n,same) : {X.capped(True{},_) == K.enforce(C.tree(),Requires.rules()) : G.Expr}
  {==}

def counted(+n: Nat, +same: {1n+n == 65n : Nat}, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat,
            ok: {F.entry(roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) == True{} : Bool}) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(roots,sets,xs,cs,frames,place,frame),S.Exact{}) == G.eval(C.tree(),C.inputs(roots,sets,xs,cs,frames,place,frame),S.Exact{}) : S.Value}:
  +env = C.inputs(roots,sets,xs,cs,frames,place,frame)
  +p : S.Policy = S.Exact{}
  +k : Nat = 1n+S.rows(xs)
  +m : Nat = 1n+S.rows(cs)
  %guarded(n,same) : {G.eval(_,env,p) == G.eval(C.tree(),env,p) : S.Value}
  %N.capped(n,same) : {G.eval(X.capped(True{},1n+n),env,p) == G.eval(_,env,p) : S.Value}
  Equal.trans(S.Value,G.eval(X.capped(True{},1n+n),env,p),X.program_value(k,True{},m,1n+n,p,env),G.eval(X.capped(False{},1n+n),env,p),X.evaluated(True{},1n+n,p,env,k,m,{==},{==}),
    Equal.trans(S.Value,X.program_value(k,True{},m,1n+n,p,env),X.program_value(k,False{},m,1n+n,p,env),G.eval(X.capped(False{},1n+n),env,p),
      H.walked(1n+n,N.record(roots,sets,xs,cs,frames),roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame),ok),
      Equal.sym(S.Value,G.eval(X.capped(False{},1n+n),env,p),X.program_value(k,False{},m,1n+n,p,env),X.evaluated(False{},1n+n,p,env,k,m,{==},{==}))))

def Safety.calls(roots,sets,xs,cs,frames,place,frame,ok):
  counted(64n,{==},roots,sets,xs,cs,frames,place,frame,allowed(roots,sets,xs,cs,frames,place,frame,ok))
