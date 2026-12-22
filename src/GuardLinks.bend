import Base
import ./GuardRule.bend as R
import ./ImageGraph.bend as H
import ./ImageRule.bend as I
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./Refine.bend as F
import ./Finite.bend as Fin

# The image graph checks the whole chain, including the suffix skipped
# by break. On padding the child key itself need not be a valid index.
def child(+depth: Nat,+links: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
          ok: {H.valid(S.schedule(depth,1n+links),xs,ys,D.At{k}) == True{} : Bool}) ->
  {Nat.is_lt(k,S.rows(ys)) == True{} : Bool}:
  match depth:
    case 0n: U.impossible({Nat.is_lt(k,S.rows(ys)) == True{} : Bool},ok)
    case 1n++n:
      +sub = S.schedule(n,1n+links)
      +row = S.row_at(ys,k)
      +tail = S.image(S.passes(links,sub),H.shape(),H.arrays(),xs,ys,S.layout_head(H.shape(),xs,row))
      +more = S.image_row(H.arrays(),row,+v => S.image(sub,H.shape(),H.arrays(),xs,ys,v),tail)
      U.left(Nat.is_lt(k,S.rows(ys)),more,ok)

def Rest() -> Type:
  @+j: Nat -> @+a: Bool -> @+b: Bool -> Maybe<&2,Bool>

def Safe(+next: Nat,rest: Rest()) -> Type:
  @+a: Bool -> @+b: Bool -> F.HasAnswer(rest(next,a,b))

def choose(ref: Bool,last: Bool,bad: Bool,+a: Bool,+b: Bool,+next: Nat,rest: Rest(),safe: Safe(next,rest)) ->
  F.HasAnswer(R.resume(Bool.pick(R.Action,ref,R.Advance{True{},b},
    Bool.pick(R.Action,last,R.Advance{a,True{}},Bool.pick(R.Action,bad,R.Break{},R.Advance{a,b}))),next,rest)):
  match ref last bad:
    case True{} _ _: safe(True{},b)
    case False{} True{} _: safe(a,True{})
    case False{} False{} True{}: Unit{}
    case False{} False{} False{}: safe(a,b)

def step(used: Bool,+proof: Bool,+inside: Bool,+t: List<&2,Nat>,+i: Nat,+a: Bool,+b: Bool,+next: Nat,
         rest: Rest(),live: @yes: {proof == True{} : Bool} -> {inside == True{} : Bool},safe: Safe(next,rest),
         ok: {Bool.pick(Bool,used,proof,True{}) == True{} : Bool}) ->
  F.HasAnswer(R.resume(Bool.pick(R.Action,used,
    Bool.pick(R.Action,inside,R.choose(t,i,next,a,b),R.Faulted{}),R.Advance{a,b}),next,rest)):
  match used:
    case False{}: safe(a,b)
    case True{}:
      %Equal.sym(Bool,inside,True{},live(ok)) :
        F.HasAnswer(R.resume(Bool.pick(R.Action,_,R.choose(t,i,next,a,b),R.Faulted{}),next,rest))
      choose(R.reference(t,i),R.terminal(t,next),R.invalid(t),a,b,next,rest,safe)

def row(+depth: Nat,+links: Nat,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,+a: Bool,+b: Bool,+r: List<&2,Nat>,rest: Rest(),
        ih: @ok: {H.valid(tail,xs,ys,D.At{D.wide(r,6n)}) == True{} : Bool} -> Safe(D.wide(r,6n),rest),
        +ok: {Bool.and(Bool.pick(Bool,D.active(r),
          H.valid(S.schedule(depth,1n+links),xs,ys,D.At{D.wide(r,10n)}),True{}),
          H.valid(tail,xs,ys,D.At{D.wide(r,6n)})) == True{} : Bool}) ->
  F.HasAnswer(R.resume(R.visit(ys,r,i,a,b),D.wide(r,6n),rest)):
  +k = D.wide(r,10n)
  +next = D.wide(r,6n)
  +test = H.valid(S.schedule(depth,1n+links),xs,ys,D.At{k})
  +used = Bool.pick(Bool,D.active(r),test,True{})
  +valid = H.valid(tail,xs,ys,D.At{next})
  step(D.active(r),test,Nat.is_lt(k,S.rows(ys)),S.row_at(ys,k),i,a,b,next,rest,
    live => child(depth,links,xs,ys,k,live),ih(U.right(used,valid,ok)),U.left(used,valid,ok))

def guard(test: Bool,+inside: Bool,+valid: Bool,+out: Maybe<&2,Bool>,+last: Bool,
          run: @ok: {valid == True{} : Bool} -> F.HasAnswer(out),
          +ok: {Bool.pick(Bool,test,Bool.and(inside,valid),True{}) == True{} : Bool}) ->
  F.HasAnswer(I.pick(test,I.pick(inside,out,None{}),Some{last})):
  match test:
    case False{}: Unit{}
    case True{}:
      %Equal.sym(Bool,inside,True{},U.left(inside,valid,ok)) : F.HasAnswer(I.pick(_,out,None{}))
      run(U.right(inside,valid,ok))

def walk(+n: Nat,+depth: Nat,+links: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+j: Nat,+a: Bool,+b: Bool,
         ok: {H.valid(S.passes(n,S.schedule(depth,1n+links)),xs,ys,D.At{j}) == True{} : Bool}) ->
  F.HasAnswer(R.walk(n,xs,ys,i,j,a,b)):
  match n:
    case 0n: U.impossible(Empty,ok)
    case 1n++fuel:
      +sub = S.schedule(depth,1n+links)
      +tail = S.passes(fuel,sub)
      +r = S.row_at(xs,j)
      +k = D.wide(r,10n)
      +next = D.wide(r,6n)
      +used = Bool.pick(Bool,D.active(r),H.valid(sub,xs,ys,D.At{k}),True{})
      +valid = Bool.and(used,H.valid(tail,xs,ys,D.At{next}))
      +out = R.resume(R.visit(ys,r,i,a,b),next,+p => +x => +y => R.walk(fuel,xs,ys,i,p,x,y))
      guard(D.nonnegative(j),Nat.is_lt(j,S.rows(xs)),valid,out,Bool.and(a,b),
        v => row(depth,links,tail,xs,ys,i,a,b,r,+p => +x => +y => R.walk(fuel,xs,ys,i,p,x,y),
          good => +x => +y => walk(fuel,depth,links,xs,ys,i,next,x,y,good),v),ok)

def head(+xs: List<&2,List<&2,Nat>>,+r: List<&2,Nat>,
         tag: {Nat.is_eq(S.cell(r,0n),8n) == True{} : Bool},
         live: {D.nonnegative(S.cell(r,3n)) == True{} : Bool},
         ok: {Nat.is_lt(S.cell(r,3n),S.rows(xs)) == True{} : Bool}) ->
  {S.layout_head(H.shape(),xs,r) == S.word(D.wide(S.row_at(xs,S.cell(r,3n)),4n)) : S.Value}:
  +k = S.cell(r,0n)
  +d = S.cell(r,3n)
  +v = S.word(D.wide(S.row_at(xs,d),4n))
  +w = Bool.pick(S.Value,Nat.is_lt(d,S.rows(xs)),v,S.Fault{})
  %Equal.sym(Bool,Nat.is_eq(k,8n),True{},tag) :
    {Bool.pick(S.Value,Bool.and(Bool.or(_,Nat.is_eq(k,9n)),D.nonnegative(d)),w,S.boundary(True{},0n)) == v : S.Value}
  %Equal.sym(Bool,D.nonnegative(d),True{},live) :
    {Bool.pick(S.Value,_,w,S.boundary(True{},0n)) == v : S.Value}
  %Equal.sym(Bool,Nat.is_lt(d,S.rows(xs)),True{},ok) :
    {Bool.pick(S.Value,_,v,S.Fault{}) == v : S.Value}
  {==}

def fields(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
           live: {D.nonnegative(S.cell(S.row_at(ys,i),3n)) == True{} : Bool},
           ok: {Nat.is_lt(S.cell(S.row_at(ys,i),3n),S.rows(xs)) == True{} : Bool},
           graph: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  F.HasAnswer(R.walk(1n+S.rows(xs),xs,ys,i,D.wide(S.row_at(xs,S.cell(S.row_at(ys,i),3n)),4n),False{},False{})):
  +r = S.row_at(ys,i)
  +k = S.cell(r,0n)
  +d = S.cell(r,3n)
  +first = D.wide(S.row_at(xs,d),4n)
  +n : Nat = 1n+S.rows(xs)
  +sub = S.schedule(S.rows(ys),1n+n)
  +tail = S.passes(n,sub)
  +proof = S.image(tail,H.shape(),H.arrays(),xs,ys,S.layout_head(H.shape(),xs,r))
  +array = Bool.or(I.open(S.cell(r,9n),S.cell(r,2n)),H.valid(sub,xs,ys,D.At{S.cell(r,1n)}))
  +test = Nat.is_eq(k,5n)
  +which = Bool.pick(Bool,test,array,proof)
  +kind = Fin.reflect(k,8n,%Equal.sym(Bool,Nat.is_eq(k,8n),True{},tag) : Fin.Passed(Some{_}) Unit{})
  +no : {Nat.is_eq(k,5n) == False{} : Bool} = %Equal.sym(Nat,k,8n,kind) : {Nat.is_eq(_,5n) == False{} : Bool} {==}
  walk(n,S.rows(ys),n,xs,ys,i,first,False{},False{},
    %head(xs,r,tag,live,ok) : {S.image(tail,H.shape(),H.arrays(),xs,ys,_) == True{} : Bool}
    %no : {Bool.pick(Bool,_,array,proof) == True{} : Bool}
    U.right(Nat.is_lt(i,S.rows(ys)),which,graph))

def scan(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         row: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
         live: {D.nonnegative(S.cell(S.row_at(ys,i),3n)) == True{} : Bool},
         +ok: {Nat.is_lt(S.cell(S.row_at(ys,i),3n),S.rows(xs)) == True{} : Bool},
         graph: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  F.HasAnswer(R.scan(xs,ys,i)):
  +d = S.cell(S.row_at(ys,i),3n)
  +first = D.wide(S.row_at(xs,d),4n)
  +out = R.walk(1n+S.rows(xs),xs,ys,i,first,False{},False{})
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},row) :
    F.HasAnswer(I.pick(_,I.pick(Nat.is_lt(d,S.rows(xs)),out,None{}),None{}))
  %Equal.sym(Bool,Nat.is_lt(d,S.rows(xs)),True{},ok) : F.HasAnswer(I.pick(_,out,None{}))
  fields(xs,ys,i,tag,live,ok,graph)
