import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./DecimalWrite.bend as DW
import ./Goose.bend as G
import ./Grid.bend as Gr
import ./LocationCases.bend as X
import ./LocationExact.bend as Ex
import ./LocationFuel.bend as Fu
import ./LocationNumber.bend as M
import ./LocationPath.bend as P
import ./LocationSource.bend as Src
import ./LocationText.bend as T
import ./LocationTree.bend as Tr
import ./Complement.bend as Co
import ./Positive.bend as Po
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Threshold.bend as Th

def spot(+q: List<&2,Nat>) -> Nat: B.extend(31n,32n,S.cell(q,1n))

# The path of a known file, for the value of its end.
def cut(+text: List<&2,Nat>,+xs: List<&2,Nat>,+a: Nat,+v: S.Value) -> S.Value:
  S.apply(~S.splice,S.Good{S.Buffer{xs,[]}},S.part(S.apply(~S.subview,S.view(text),S.apply(~S.pair,S.word(a),v))))

def end(+a: Nat,+b: Nat) -> S.Value: S.calculate_at(63n,S.Plus{},False{},S.Exact{},S.word(a),S.word(b))

def splits(+k: Nat,+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>) ->
  {G.execute(Tr.file(1n+k),Tr.rows(p,t,xs,r,q),S.Exact{}) ==
   Tr.body(k,p,t,xs,r,q,S.Exact{},cut(X.bytes(p),xs,S.cell(r,0n),end(S.cell(r,0n),S.cell(r,1n)))) : S.Value}: {==}

def behind(a: Nat,b: Nat) -> {Nat.sub(Nat.add(a,b),a) == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i b: behind(i,b)

def reaches(+a: Nat,+b: Nat) -> {Nat.is_le(a,Nat.add(a,b)) == True{} : Bool}:
  Equal.sym(Bool,True{},Nat.is_le(a,Nat.add(a,b)),M.allowed(a,Nat.add(a,b),%A.swap(b,a) : Gr.Le(a,_) DW.after_prefix(b,a)))

def copied(+text: List<&2,Nat>,+xs: List<&2,Nat>,+a: Nat,+b: Nat,+fits: {Nat.is_le(Nat.add(a,b),S.count(text)) == True{} : Bool}) ->
  {cut(text,xs,a,S.word(Nat.add(a,b))) == S.Good{S.Buffer{xs,T.part(text,a,b)}} : S.Value}:
  +want : S.Value = S.Good{S.Buffer{xs,T.part(text,a,b)}}
  +e = Nat.add(a,b)
  %Equal.sym(Bool,Nat.is_le(e,S.count(text)),True{},fits) :
    {S.apply(~S.splice,S.Good{S.Buffer{xs,[]}},S.part(S.within(_,S.within(Nat.is_le(a,e),S.Good{S.View{a,Nat.sub(e,a),text}})))) == want : S.Value}
  %Equal.sym(Bool,Nat.is_le(a,e),True{},reaches(a,b)) :
    {S.apply(~S.splice,S.Good{S.Buffer{xs,[]}},S.part(S.within(_,S.Good{S.View{a,Nat.sub(e,a),text}}))) == want : S.Value}
  %Equal.sym(Nat,Nat.sub(e,a),b,behind(a,b)) :
    {S.apply(~S.splice,S.Good{S.Buffer{xs,[]}},S.part(S.Good{S.View{a,_,text}})) == want : S.Value}
  %Equal.sym(Bool,Nat.is_le(e,S.count(text)),True{},fits) :
    {S.apply(~S.splice,S.Good{S.Buffer{xs,[]}},S.within(_,S.Good{S.Buffer{[],T.part(text,a,b)}})) == want : S.Value}
  {==}

# A word whose sign bit is clear.
def Clear(+k: Nat,+x: Nat) -> Data: {Z.high(k,x) == False{} : Bool}

def small(+k: Nat,+x: Nat,+clear: Clear(k,x)) -> Z.Below(x,Z.weight(k)):
  %clear : O.Half(_,Z.weight(k),x)
  O.sign(k,x)

def held(+w: Nat,+x: Nat,+n: Nat,le: Gr.Le(x,n),p: Z.Below(n,w)) -> Z.Below(x,w): Th.grow(x,1n+n,w,le,p)

def sums(+k: Nat,+a: Nat,+b: Nat,+n: Nat,+fits: {Nat.is_le(Nat.add(a,b),n) == True{} : Bool},+clear: Clear(k,n)) ->
  {S.calculate_at(k,S.Plus{},False{},S.Exact{},S.word(a),S.word(b)) == S.word(Nat.add(a,b)) : S.Value}:
  Po.exact(k,a,b,Co.twice(Nat.add(a,b),Z.weight(k),held(Z.weight(k),Nat.add(a,b),n,P.least(Nat.add(a,b),n,fits),small(k,n,clear))))

# One more bit leaves room for one more.
def above(+k: Nat,+x: Nat,p: Z.Below(x,Z.weight(k))) -> Z.Below(1n+x,Z.weight(1n+k)):
  +m = Z.mask(k)
  %O.halves(k) : Z.Below(1n+x,_)
  %A.swap(1n+m,m) : Z.Below(x,_)
  A.room(x,1n+m,m,p)

def raised(+extra: Nat,+k: Nat,+w: Nat,+x: Nat,size: {Nat.add(extra,1n+k) == w : Nat},+clear: Clear(k,x)) -> Ex.Less(1n+x,Z.weight(w)):
  %size : Ex.Less(1n+x,Z.weight(_))
  Ex.fact(1n+x,Z.weight(Nat.add(extra,1n+k)),Po.widen(extra,1n+k,1n+x,above(k,x,small(k,x,clear))))

def plain(+x: Nat,+clear: Clear(31n,x)) -> {B.extend(31n,32n,x) == x : Nat}:
  %Equal.sym(Bool,Z.high(31n,x),False{},clear) : {B.fill(_,32n,32n,x) == x : Nat}
  A.shifted_sign(False{},31n,32n,x)

# A limit that is at least a nonnegative start is not negative.
def positive(+h: Bool,+s: Nat,+e: Nat,+same: {Z.high(63n,e) == h : Bool},+low: Clear(63n,s),+le: {Cmp.is_le(Z.compare(s,e)) == True{} : Bool}) ->
  {h == False{} : Bool} & {Nat.is_le(s,e) == True{} : Bool}:
  match h:
    case False{}:
      ({==},
        %same : {Cmp.is_le(Z.order(False{},_,s,e)) == True{} : Bool}
        %low : {Cmp.is_le(Z.order(_,Z.high(63n,e),s,e)) == True{} : Bool} le)
    case True{}: Empty.absurd({True{} == False{} : Bool} & {Nat.is_le(s,e) == True{} : Bool},
      %Equal.sym(Bool,False{},True{},
        %same : {Cmp.is_le(Z.order(False{},_,s,e)) == True{} : Bool}
        %low : {Cmp.is_le(Z.order(_,Z.high(63n,e),s,e)) == True{} : Bool} le) : A.Truth(_)
      Unit{})

# What the entry condition says about the row of a known file.
def Path(+text: List<&2,Nat>,+r: List<&2,Nat>) -> Data: {Nat.is_le(Nat.add(S.cell(r,0n),S.cell(r,1n)),S.count(text)) == True{} : Bool}
def Starts(+r: List<&2,Nat>,+q: List<&2,Nat>) -> Data: {Nat.is_le(S.cell(r,2n),spot(q)) == True{} : Bool}
def Ends(+text: List<&2,Nat>,+q: List<&2,Nat>) -> Data: {Nat.is_le(spot(q),S.count(text)) == True{} : Bool}

def total(+s: Nat,+e: Nat,+le: {Nat.is_le(s,e) == True{} : Bool}) -> {Nat.add(Nat.sub(e,s),s) == e : Nat}:
  %A.swap(s,Nat.sub(e,s)) : {_ == e : Nat}
  O.restore(e,s,P.least(s,e,le))

def shorter(+e: Nat,+s: Nat) -> Gr.Le(Nat.sub(e,s),e):
  match e s:
    case 0n _: Unit{}
    case 1n+ +i 0n: R.self(i)
    case 1n+ +i 1n+ +j: A.weaken(Nat.sub(i,j),1n+i,shorter(i,j))

def counted(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+ys: List<&2,Nat>,
            +starts: Starts(r,q),+ends: Ends(X.bytes(p),q),+fit: Ex.Less(1n+spot(q),Z.weight(63n))) ->
  {G.execute(Src.loop(1n+S.count(X.bytes(p))),Tr.counting(p,t,xs,r,q,S.Good{S.Buffer{xs,ys}}),S.Exact{}) ==
   Ex.counted(X.bytes(p),Nat.sub(spot(q),S.cell(r,2n)),1n,1n,S.cell(r,2n)) : S.Value}:
  +text = X.bytes(p)
  +s = S.cell(r,2n)
  +e = spot(q)
  +d = Nat.sub(e,s)
  +n = S.count(text)
  %Fu.rest(n,d,Gr.chain(d,e,n,shorter(e,s),P.least(e,n,ends))) :
    {G.execute(Src.loop(1n+_),Tr.counting(p,t,xs,r,q,S.Good{S.Buffer{xs,ys}}),S.Exact{}) == Ex.counted(text,d,1n,1n,s) : S.Value}
  Ex.loops(d,Nat.sub(n,d),Tr.counting(p,t,xs,r,q,S.Good{S.Buffer{xs,ys}}),Tr.record(p),text,1n,1n,s,e,total(s,e,starts),
    {==},{==},{==},{==},{==},Ex.fact(e,1n+n,P.least(e,n,ends)),fit,{==},{==})

# A known file: the path, the line and the column.
def placed(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+size: Clear(63n,S.count(X.bytes(p))),
           +path: Path(X.bytes(p),r),+starts: Starts(r,q),+ends: Ends(X.bytes(p),q),+fit: Ex.Less(1n+spot(q),Z.weight(63n))) ->
  {G.execute(Tr.file(1n+S.count(X.bytes(p))),Tr.rows(p,t,xs,r,q),S.Exact{}) == S.Good{S.Buffer{xs,T.written(X.bytes(p),r,q)}} : S.Value}:
  +o : S.Policy = S.Exact{}
  +text = X.bytes(p)
  +k = S.count(text)
  +a = S.cell(r,0n)
  +b = S.cell(r,1n)
  +ys = T.part(text,a,b)
  +ev = Tr.counting(p,t,xs,r,q,S.Good{S.Buffer{xs,ys}})
  +d = Nat.sub(spot(q),S.cell(r,2n))
  +before = T.part(text,S.cell(r,2n),d)
  +want : S.Value = S.Good{S.Buffer{xs,T.written(text,r,q)}}
  Equal.trans(S.Value,G.execute(Tr.file(1n+k),Tr.rows(p,t,xs,r,q),o),Tr.body(k,p,t,xs,r,q,o,cut(text,xs,a,end(a,b))),want,splits(k,p,t,xs,r,q),
    %Equal.sym(S.Value,end(a,b),S.word(Nat.add(a,b)),sums(63n,a,b,k,path,size)) : {Tr.body(k,p,t,xs,r,q,o,cut(text,xs,a,_)) == want : S.Value}
    %Equal.sym(S.Value,cut(text,xs,a,S.word(Nat.add(a,b))),S.Good{S.Buffer{xs,ys}},copied(text,xs,a,b,path)) : {Tr.body(k,p,t,xs,r,q,o,_) == want : S.Value}
    Equal.trans(S.Value,G.execute(Tr.loop(1n+k),ev,o),Tr.finish(k,ev,o,G.execute(Src.loop(1n+k),ev,o)),want,Tr.stages(k,ev,o),
      %Equal.sym(S.Value,G.execute(Src.loop(1n+k),ev,o),Ex.counted(text,d,1n,1n,S.cell(r,2n)),counted(p,t,xs,r,q,ys,starts,ends,fit)) :
        {Tr.finish(k,ev,o,_) == want : S.Value}
      Tr.written(k,ev,o,T.line(before,1n),T.column(before,1n),xs,ys,{==})))
