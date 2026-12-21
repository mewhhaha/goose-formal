import Base
import ./Bits.bend as B
import ./GuardRule.bend as G
import ./GuardPath.bend as P
import ./LinkedGuard.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# Translate the nested br_if labels to the source's three tests.
def ref(+k: Cmp,+e: Cmp,+length: Cmp,+pool: Cmp,+flags: Cmp,+yes: P.View,+no: P.View) ->
  {Bool.pick(P.View,Bool.not(Cmp.is_eq(k)),no,Bool.pick(P.View,Bool.not(Cmp.is_eq(e)),no,
    Bool.pick(P.View,Cmp.is_le(length),no,Bool.pick(P.View,Cmp.is_ge(pool),no,
    Bool.pick(P.View,Bool.not(Cmp.is_eq(flags)),no,yes))))) ==
   Bool.pick(P.View,Bool.and(Bool.and(Bool.and(Bool.and(Cmp.is_eq(k),Cmp.is_eq(e)),Cmp.is_gt(length)),
     Cmp.is_lt(pool)),Cmp.is_eq(flags)),yes,no) : P.View}:
  match k e length pool flags:
    case LT{} _ _ _ _: {==}
    case GT{} _ _ _ _: {==}
    case EQ{} LT{} _ _ _: {==}
    case EQ{} GT{} _ _ _: {==}
    case EQ{} EQ{} LT{} _ _: {==}
    case EQ{} EQ{} EQ{} _ _: {==}
    case EQ{} EQ{} GT{} EQ{} _: {==}
    case EQ{} EQ{} GT{} GT{} _: {==}
    case EQ{} EQ{} GT{} LT{} GT{}: {==}
    case EQ{} EQ{} GT{} LT{} LT{}: {==}
    case EQ{} EQ{} GT{} LT{} EQ{}: {==}

def reference(+t: List<&2,Nat>,+i: Nat,+yes: P.View,+no: P.View) ->
  {P.ref(t,i,yes,no) == Bool.pick(P.View,G.reference(t,i),yes,no) : P.View}:
  +flags = S.cell(t,5n)
  +k = Nat.cmp(S.cell(t,0n),7n)
  +e = Nat.cmp(S.cell(t,1n),i)
  +length = Z.compare(S.cell(t,11n),0n)
  +pool = Z.compare(S.cell(t,13n),0n)
  %B.one_hot(1n,62n,flags) :
    {P.ref(t,i,yes,no) == Bool.pick(P.View,Bool.and(Bool.and(Bool.and(Bool.and(Cmp.is_eq(k),Cmp.is_eq(e)),
      Cmp.is_gt(length)),Cmp.is_lt(pool)),Nat.is_eq(_,0n)),yes,no) : P.View}
  ref(k,e,length,pool,Nat.cmp(B.masked(64n,flags,2n),0n),yes,no)

def text(+k: Cmp,+mode: Cmp,+e: Cmp,+sign: Cmp,+yes: P.View,+no: P.View) ->
  {Bool.pick(P.View,Bool.not(Cmp.is_eq(k)),no,Bool.pick(P.View,Bool.not(Cmp.is_eq(mode)),no,
    Bool.pick(P.View,Bool.not(Cmp.is_eq(e)),no,Bool.pick(P.View,Cmp.is_ge(sign),no,yes)))) ==
   Bool.pick(P.View,Bool.and(Bool.and(Bool.and(Cmp.is_eq(k),Cmp.is_eq(mode)),Cmp.is_eq(e)),Cmp.is_lt(sign)),
     yes,no) : P.View}:
  match k mode e sign:
    case LT{} _ _ _: {==}
    case GT{} _ _ _: {==}
    case EQ{} LT{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case EQ{} EQ{} LT{} _: {==}
    case EQ{} EQ{} GT{} _: {==}
    case EQ{} EQ{} EQ{} LT{}: {==}
    case EQ{} EQ{} EQ{} GT{}: {==}
    case EQ{} EQ{} EQ{} EQ{}: {==}

def terminal(+t: List<&2,Nat>,+j: Nat,+yes: P.View,+no: P.View) ->
  {P.text(t,j,yes,no) == Bool.pick(P.View,G.terminal(t,S.link(True{},j)),yes,no) : P.View}:
  +k = Nat.cmp(S.cell(t,0n),5n)
  +mode = Nat.cmp(S.cell(t,9n),1n)
  +e = Nat.cmp(S.cell(t,1n),6n)
  %H.zero(j) : {P.text(t,j,yes,no) ==
    Bool.pick(P.View,Bool.and(Bool.and(Bool.and(Cmp.is_eq(k),Cmp.is_eq(mode)),Cmp.is_eq(e)),Cmp.is_lt(_)),yes,no) : P.View}
  text(k,mode,e,Z.compare32(j,0n),yes,no)

def scalar(+int: Cmp,+bit: Bool,+storage: Cmp,+keep: P.View,+stop: P.View) ->
  {Bool.pick(P.View,Cmp.is_eq(int),Bool.pick(P.View,Cmp.is_eq(storage),keep,stop),
    Bool.pick(P.View,bit,stop,Bool.pick(P.View,Cmp.is_eq(storage),keep,stop))) ==
    Bool.pick(P.View,Bool.or(Bool.and(Bool.not(Cmp.is_eq(int)),bit),Bool.not(Cmp.is_eq(storage))),stop,keep) : P.View}:
  match int bit storage:
    case EQ{} _ LT{}: {==}
    case EQ{} _ EQ{}: {==}
    case EQ{} _ GT{}: {==}
    case LT{} True{} _: {==}
    case GT{} True{} _: {==}
    case LT{} False{} EQ{}: {==}
    case LT{} False{} LT{}: {==}
    case LT{} False{} GT{}: {==}
    case GT{} False{} EQ{}: {==}
    case GT{} False{} LT{}: {==}
    case GT{} False{} GT{}: {==}

def signal(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+j: Nat,a: Bool,b: Bool,x: G.Action) -> P.View:
  match x:
    case G.Faulted{}: P.ScanFault{}
    case G.Break{}: P.exit(p,i,a,b,False{},ys)
    case G.Advance{u,v}: P.back(p,i,j,u,v,ys)

def select(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+j: Nat,+a: Bool,+b: Bool,+test: Bool,+x: G.Action,+y: G.Action) ->
  {signal(p,i,ys,j,a,b,Bool.pick(G.Action,test,x,y)) ==
   Bool.pick(P.View,test,signal(p,i,ys,j,a,b,x),signal(p,i,ys,j,a,b,y)) : P.View}:
  match test:
    case True{}: {==}
    case False{}: {==}

def decision(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+j: Nat,+a: Bool,+b: Bool,+t: List<&2,Nat>) ->
  {P.decision(p,i,ys,j,a,b,t) == signal(p,i,ys,j,a,b,G.choose(t,i,S.link(True{},j),a,b)) : P.View}:
  +r = G.reference(t,i)
  +s = G.terminal(t,S.link(True{},j))
  +bad = G.invalid(t)
  +last = Bool.pick(G.Action,bad,G.Break{},G.Advance{a,b})
  +mid = Bool.pick(G.Action,s,G.Advance{a,True{}},last)
  +yes = P.back(p,i,j,True{},b,ys)
  +word = P.back(p,i,j,a,True{},ys)
  +stop = P.exit(p,i,a,b,False{},ys)
  +keep = P.back(p,i,j,a,b,ys)
  +v = P.scalar(t,keep,stop)
  +no = P.text(t,j,word,v)
  +lhs = P.decision(p,i,ys,j,a,b,t)
  %Equal.sym(P.View,signal(p,i,ys,j,a,b,G.choose(t,i,S.link(True{},j),a,b)),
     Bool.pick(P.View,r,yes,signal(p,i,ys,j,a,b,mid)),select(p,i,ys,j,a,b,r,G.Advance{True{},b},mid)) :
    {lhs == _ : P.View}
  %Equal.sym(P.View,signal(p,i,ys,j,a,b,mid),Bool.pick(P.View,s,word,signal(p,i,ys,j,a,b,last)),
     select(p,i,ys,j,a,b,s,G.Advance{a,True{}},last)) : {lhs == Bool.pick(P.View,r,yes,_) : P.View}
  %Equal.sym(P.View,signal(p,i,ys,j,a,b,last),Bool.pick(P.View,bad,stop,keep),
     select(p,i,ys,j,a,b,bad,G.Break{},G.Advance{a,b})) :
    {lhs == Bool.pick(P.View,r,yes,Bool.pick(P.View,s,word,_)) : P.View}
  %scalar(Nat.cmp(S.cell(t,0n),3n),Nat.is_ne(S.cell(t,0n),2n),Nat.cmp(S.cell(t,10n),0n),keep,stop) :
    {lhs == Bool.pick(P.View,r,yes,Bool.pick(P.View,s,word,_)) : P.View}
  %terminal(t,j,word,v) : {lhs == Bool.pick(P.View,r,yes,_) : P.View}
  reference(t,i,yes,no)
