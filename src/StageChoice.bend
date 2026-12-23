import Base
import ./ImageTypeRule.bend as X
import ./RunMachineCode.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeLoad.bend as H
import ./SizeReturn.bend as R
import ./StageCode.bend as B
import ./StageMachine.bend as N
import ./StageRule.bend as Rule
import ./Wasm.bend as W

# Each load has its own bounds check, in the emitted order. The image
# call is reached from an unknown key, another kind or another mode.
def outer(+p: W.Slot,+i: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{0n},W.SetAt{7n,W.Flag{False{}},W.SetAt{4n,W.Long{i},W.SetAt{6n,p,M.params(p,i)}}}}

def beyond(+p: W.Slot,+i: Nat) -> W.Locals:
  +h = H.header(p)
  W.SetAt{3n,W.Long{0n},W.SetAt{8n,h,W.SetAt{7n,W.Flag{False{}},W.SetAt{4n,W.Long{i},W.SetAt{6n,p,M.params(p,i)}}}}}

def choice(+ys: List<&2,List<&2,Nat>>,+sign: Cmp,big: Bool,+ge: Bool,+lt: Bool,five: Bool,three: Bool,four: Bool,
           past: W.Flow,skip: W.Flow,other: W.Flow,none: W.Flow,first: W.Flow,second: W.Flow) -> W.Flow:
  more = Bool.pick(W.Flow,lt,Bool.pick(W.Flow,Bool.not(four),none,second),W.Trap{})
  array = M.load(ge,lt,Bool.pick(W.Flow,three,first,more))
  near = Bool.pick(W.Flow,lt,Bool.pick(W.Flow,five,array,other),W.Trap{})
  Bool.pick(W.Flow,Cmp.is_ge(sign),Bool.pick(W.Flow,Cmp.is_lt(sign),past,Bool.pick(W.Flow,Bool.not(big),near,skip)),
    N.end(Rule.Staged{0n,ys}))

def machine(+run: W.Code,+size: W.Code,+image: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+n: Nat) ->
  {R.finish(W.limited(B.whole(run,size,image),R.start(M.params(R.owner(a,xs),i),R.initial(a)),m,n)) ==
   choice(R.initial(a),Z.compare(i,0n),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.is_ge(i,S.rows(R.initial(a))),Nat.is_lt(i,S.rows(R.initial(a))),
     Nat.is_eq(S.cell(S.row_at(R.initial(a),i),0n),5n),
     Nat.is_eq(S.cell(S.row_at(R.initial(a),i),9n),3n),Nat.is_eq(S.cell(S.row_at(R.initial(a),i),9n),4n),
     R.finish(N.pictured(W.resume(M.child(image,R.owner(a,xs),i,R.initial(a),m,n),outer(R.owner(a,xs),i)),m,n)),
     R.finish(N.pictured(W.resume(M.child(image,R.owner(a,xs),i,R.initial(a),m,n),beyond(R.owner(a,xs),i)),m,n)),
     R.finish(N.pictured(W.resume(M.child(image,R.owner(a,xs),i,R.initial(a),m,n),
       N.kinded(R.owner(a,xs),i,S.cell(S.row_at(R.initial(a),i),0n))),m,n)),
     R.finish(N.pictured(W.resume(M.child(image,R.owner(a,xs),i,R.initial(a),m,n),
       N.modes(R.owner(a,xs),i,S.cell(S.row_at(R.initial(a),i),0n))),m,n)),
     R.finish(N.grown(size,image,W.resume(M.child(run,R.owner(a,xs),i,R.initial(a),m,n),
       N.mode(R.owner(a,xs),i,S.cell(S.row_at(R.initial(a),i),0n))),m,n)),
     R.finish(N.grown(size,image,W.resume(M.child(run,R.owner(a,xs),i,R.initial(a),m,n),
       N.modes(R.owner(a,xs),i,S.cell(S.row_at(R.initial(a),i),0n))),m,n))) : W.Flow}:
  {==}

def pick(+ys: List<&2,List<&2,Nat>>,+out: Bool,inside: Bool,five: Bool,three: Bool,four: Bool,
         r: Rule.Reply,other: X.Reply) -> Rule.Reply:
  Bool.pick(Rule.Reply,out,Rule.Staged{0n,ys},Bool.pick(Rule.Reply,inside,
    Bool.pick(Rule.Reply,Bool.and(five,Bool.or(three,four)),r,Rule.imaged(other)),Rule.Failed{}))

# An image query on a key past the signed end returns false.
def choose(+ys: List<&2,List<&2,Nat>>,+sign: Cmp,+big: Bool,+o: Cmp,+five: Bool,+three: Bool,+four: Bool,
           +r: Rule.Reply,+other: X.Reply) ->
  {choice(ys,sign,big,Cmp.is_ge(o),Cmp.is_lt(o),five,three,four,
     N.end(Rule.imaged(Bool.pick(X.Reply,Bool.or(Cmp.is_lt(sign),big),X.Flagged{False{},ys},other))),
     N.end(Rule.imaged(Bool.pick(X.Reply,Bool.or(Cmp.is_lt(sign),big),X.Flagged{False{},ys},other))),
     N.end(Rule.imaged(Bool.pick(X.Reply,Bool.or(Cmp.is_lt(sign),big),X.Flagged{False{},ys},other))),
     N.end(Rule.imaged(Bool.pick(X.Reply,Bool.or(Cmp.is_lt(sign),big),X.Flagged{False{},ys},other))),N.end(r),N.end(r)) ==
   N.end(pick(ys,Bool.or(Cmp.is_lt(sign),big),Cmp.is_lt(o),five,three,four,r,
     Bool.pick(X.Reply,Bool.or(Cmp.is_lt(sign),big),X.Flagged{False{},ys},other))) : W.Flow}:
  match sign big o five three four:
    case LT{} _ _ _ _ _: {==}
    case EQ{} True{} _ _ _ _: {==}
    case EQ{} False{} EQ{} _ _ _: {==}
    case EQ{} False{} GT{} _ _ _: {==}
    case EQ{} False{} LT{} False{} _ _: {==}
    case EQ{} False{} LT{} True{} True{} _: {==}
    case EQ{} False{} LT{} True{} False{} True{}: {==}
    case EQ{} False{} LT{} True{} False{} False{}: {==}
    case GT{} True{} _ _ _ _: {==}
    case GT{} False{} EQ{} _ _ _: {==}
    case GT{} False{} GT{} _ _ _: {==}
    case GT{} False{} LT{} False{} _ _: {==}
    case GT{} False{} LT{} True{} True{} _: {==}
    case GT{} False{} LT{} True{} False{} True{}: {==}
    case GT{} False{} LT{} True{} False{} False{}: {==}
