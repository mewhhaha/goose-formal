import Base
import ./GuardRule.bend as G
import ./GuardTotal.bend as A
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./RunEntry.bend as E
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

def negative(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             out: {Cmp.is_lt(Z.compare(i,0n)) == True{} : Bool}) ->
  {R.run(p,xs,ys,i) == X.Flagged{False{},ys} : X.Reply}:
  +v = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),R.select(p,xs,ys,S.row_at(ys,i)),X.Failed{})
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),True{},out) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},v) == X.Flagged{False{},ys} : X.Reply}
  {==}

def reached(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            nonnegative: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
            inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {R.run(p,xs,ys,i) == R.select(p,xs,ys,S.row_at(ys,i)) : X.Reply}:
  +v = R.select(p,xs,ys,S.row_at(ys,i))
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),False{},nonnegative) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),v,X.Failed{})) == v : X.Reply}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) : {Bool.pick(X.Reply,_,v,X.Failed{}) == v : X.Reply}
  {==}

def tags(a: Bool,b: Bool,+ys: List<&2,List<&2,Nat>>,+v: X.Reply) ->
  {Bool.pick(X.Reply,a,X.Flagged{False{},ys},Bool.pick(X.Reply,b,X.Flagged{False{},ys},v)) ==
   Bool.pick(X.Reply,Bool.or(a,b),X.Flagged{False{},ys},v) : X.Reply}:
  match a:
    case True{}: {==}
    case False{}: {==}

def skip(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         nonnegative: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         other: {Bool.or(Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n),Nat.is_ne(S.cell(S.row_at(ys,i),9n),3n)) == True{} : Bool}) ->
  {R.run(p,xs,ys,i) == X.Flagged{False{},ys} : X.Reply}:
  +row = S.row_at(ys,i)
  +out : X.Reply = X.Flagged{False{},ys}
  +v = G.run(p,xs,ys,S.cell(row,1n))
  %other : {R.run(p,xs,ys,i) == Bool.pick(X.Reply,_,out,v) : X.Reply}
  Equal.trans(X.Reply,R.run(p,xs,ys,i),R.select(p,xs,ys,row),
    Bool.pick(X.Reply,Bool.or(Nat.is_ne(S.cell(row,0n),5n),Nat.is_ne(S.cell(row,9n),3n)),out,v),
    reached(p,xs,ys,i,nonnegative,inside),tags(Nat.is_ne(S.cell(row,0n),5n),Nat.is_ne(S.cell(row,9n),3n),ys,v))

def forward(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            nonnegative: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
            inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            array: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool},
            grow: {Nat.is_ne(S.cell(S.row_at(ys,i),9n),3n) == False{} : Bool}) ->
  {R.run(p,xs,ys,i) == G.run(p,xs,ys,S.cell(S.row_at(ys,i),1n)) : X.Reply}:
  +row = S.row_at(ys,i)
  +out : X.Reply = X.Flagged{False{},ys}
  +v = G.run(p,xs,ys,S.cell(row,1n))
  +b = Nat.is_ne(S.cell(row,9n),3n)
  %grow : {R.run(p,xs,ys,i) == Bool.pick(X.Reply,_,out,v) : X.Reply}
  %array : {R.run(p,xs,ys,i) == Bool.pick(X.Reply,_,out,Bool.pick(X.Reply,b,out,v)) : X.Reply}
  reached(p,xs,ys,i,nonnegative,inside)

# The child proof is needed only after both tag checks have succeeded.
def branch(t: Bool,+ys: List<&2,List<&2,Nat>>,+v: X.Reply,
           next: @ok: {t == False{} : Bool} -> T.Success(v)) ->
  T.Success(Bool.pick(X.Reply,t,X.Flagged{False{},ys},v)):
  match t:
    case True{}: Unit{}
    case False{}: next({==})

def selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
             +ok: E.Allowed(xs,ys,id),+nonnegative: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool}) ->
  T.Success(Bool.pick(X.Reply,Nat.is_lt(S.bits64(id),S.rows(ys)),R.select(S.Exact{},xs,ys,S.row_at(ys,S.bits64(id))),X.Failed{})):
  +i = S.bits64(id)
  +row = S.row_at(ys,i)
  +live = E.inside(xs,ys,id,ok,nonnegative)
  +k = S.cell(row,1n)
  +b = Nat.is_ne(S.cell(row,9n),3n)
  +v = G.run(S.Exact{},xs,ys,k)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) :
    T.Success(Bool.pick(X.Reply,_,R.select(S.Exact{},xs,ys,row),X.Failed{}))
  branch(Nat.is_ne(S.cell(row,0n),5n),ys,Bool.pick(X.Reply,b,X.Flagged{False{},ys},v),
    array => branch(b,ys,v,grow => A.raw_total(xs,ys,k,E.child(xs,ys,id,ok,nonnegative,live,array,grow))))

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: E.Allowed(xs,ys,id)) ->
  T.Success(R.run(S.Exact{},xs,ys,S.bits64(id))):
  +i = S.bits64(id)
  +v = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),R.select(S.Exact{},xs,ys,S.row_at(ys,i)),X.Failed{})
  branch(Cmp.is_lt(Z.compare(i,0n)),ys,v,nonnegative => selected(xs,ys,id,ok,nonnegative))
