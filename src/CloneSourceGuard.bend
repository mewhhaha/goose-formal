import Base
import ./CloneDepth.bend as L
import ./CloneGraph.bend as H
import ./CloneModelBranch.bend as A
import ./CloneRule.bend as R
import ./CloneSourceCache.bend as K
import ./Finite.bend as F
import ./ImageGraph.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./Semantics.bend as S
import ./SizeBounds.bend as B
import ./SizeClass.bend as D
import ./SizeGraph.bend as M
import ./SizeTotal.bend as U

def root(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+d: Nat,+out: {X.outside(i,ys) == False{} : Bool},
         ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d)) ->
  K.Inside(check,ys,i) & (K.Small(check,i) & {Bool.pick(Bool,check,H.call(xs,ys,i),True{}) == True{} : Bool}):
  match check:
    case False{}: ({==},{==},{==})
    case True{}:
      +both = H.named(sub,tail,1n,xs,ys,i,d,out,ok)
      +layout = U.left(M.allowed(xs,ys,i),G.allowed(xs,ys,i),both)
      +valid = T.ready(xs,ys,i,out,layout)
      +s = T.fields(xs,ys)
      (B.inside(s,xs,ys,i,valid),B.narrow(s,xs,ys,i,valid),both)

def open_edge(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+d: Nat,out: {X.outside(i,ys) == False{} : Bool},open: {L.cut(d) == False{} : Bool},
              ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d)) ->
  {Bool.pick(Bool,check,H.edge(sub,tail,xs,ys,S.row_at(ys,i),d),True{}) == True{} : Bool}:
  match check:
    case False{}: {==}
    case True{}:
      %open : {Bool.or(_,H.edge(sub,tail,xs,ys,S.row_at(ys,i),d)) == True{} : Bool}
      H.follow(sub,tail,1n,xs,ys,i,d,out,ok)

def array(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,out: {X.outside(i,ys) == False{} : Bool},open: {L.cut(d) == False{} : Bool},
          tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == True{} : Bool},
          descend: {R.owner(S.cell(S.row_at(ys,i),9n)) == False{} : Bool},
          ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d)) ->
  H.Need(check,sub,1n,xs,ys,D.At{S.cell(S.row_at(ys,i),1n)},L.next(d)):
  +row = S.row_at(ys,i)
  +child = H.valid(sub,1n,xs,ys,D.At{S.cell(row,1n)},L.next(d))
  +fields = H.valid(S.Visit{sub,tail},R.mode(S.cell(row,0n)),xs,ys,R.first(xs,row),d)
  +a = Bool.or(R.owner(S.cell(row,9n)),child)
  %descend : {Bool.pick(Bool,check,Bool.or(_,child),True{}) == True{} : Bool}
  %tag : {Bool.pick(Bool,check,Bool.pick(Bool,_,a,fields),True{}) == True{} : Bool}
  open_edge(check,sub,tail,xs,ys,i,d,out,open,ok)

def field(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,d: Nat,+k: Nat) -> Bool:
  +at = Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{S.cell(row,4n)},D.first(xs,k,S.cell(row,3n)))
  H.valid(s,R.mode(k),xs,ys,at,d)

def arm(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,+d: Nat,+k: Nat,out: {X.outside(i,ys) == False{} : Bool},open: {L.cut(d) == False{} : Bool},
        tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),k) == True{} : Bool},other: {Nat.is_eq(k,5n) == False{} : Bool},
        ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d)) ->
  {Bool.pick(Bool,check,field(S.Visit{sub,tail},xs,ys,S.row_at(ys,i),d,k),True{}) == True{} : Bool}:
  +row = S.row_at(ys,i)
  +t = S.cell(row,0n)
  +s : S.Schedule = S.Visit{sub,tail}
  +child = H.valid(sub,1n,xs,ys,D.At{S.cell(row,1n)},L.next(d))
  +a = Bool.or(R.owner(S.cell(row,9n)),child)
  +eq = F.reflect(t,k,%Equal.sym(Bool,Nat.is_eq(t,k),True{},tag) : F.Passed(Some{_}) Unit{})
  %other : {Bool.pick(Bool,check,Bool.pick(Bool,_,a,field(s,xs,ys,row,d,k)),True{}) == True{} : Bool}
  %eq : {Bool.pick(Bool,check,Bool.pick(Bool,Nat.is_eq(_,5n),a,field(s,xs,ys,row,d,_)),True{}) == True{} : Bool}
  open_edge(check,sub,tail,xs,ys,i,d,out,open,ok)

def structs(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,out: {X.outside(i,ys) == False{} : Bool},open: {L.cut(d) == False{} : Bool},
            tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
            decl: {D.nonnegative(S.cell(S.row_at(ys,i),3n)) == True{} : Bool},
            ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d)) ->
  H.Need(check,S.Visit{sub,tail},0n,xs,ys,A.declared(xs,S.cell(S.row_at(ys,i),3n)),d):
  +declared = A.declared(xs,S.cell(S.row_at(ys,i),3n))
  %decl : H.Need(check,S.Visit{sub,tail},0n,xs,ys,Bool.pick(D.Cursor,_,declared,D.NoFields{}),d)
  arm(check,sub,tail,xs,ys,i,d,8n,out,open,tag,{==},ok)

def enums(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,out: {X.outside(i,ys) == False{} : Bool},open: {L.cut(d) == False{} : Bool},
            tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),9n) == True{} : Bool},
            decl: {D.nonnegative(S.cell(S.row_at(ys,i),3n)) == True{} : Bool},
            ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d)) ->
  H.Need(check,S.Visit{sub,tail},1n,xs,ys,A.declared(xs,S.cell(S.row_at(ys,i),3n)),d):
  +declared = A.declared(xs,S.cell(S.row_at(ys,i),3n))
  %decl : H.Need(check,S.Visit{sub,tail},1n,xs,ys,Bool.pick(D.Cursor,_,declared,D.NoFields{}),d)
  arm(check,sub,tail,xs,ys,i,d,9n,out,open,tag,{==},ok)

def tuples(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,out: {X.outside(i,ys) == False{} : Bool},open: {L.cut(d) == False{} : Bool},
            tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),13n) == True{} : Bool},
            ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d)) ->
  H.Need(check,S.Visit{sub,tail},2n,xs,ys,D.At{S.cell(S.row_at(ys,i),4n)},d):
  arm(check,sub,tail,xs,ys,i,d,13n,out,open,tag,{==},ok)
