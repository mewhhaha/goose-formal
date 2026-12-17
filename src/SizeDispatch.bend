import Base
import ./SizeDecision.bend as Q
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeLoad.bend as Y
import ./Bits.bend as B
import ./Signed.bend as Z

def dispatch(rest: W.Code) -> W.Code:
  f = A.take(3n,C.fields(),rest)
  A.swap(1n,C.branch(),A.swap(1n,C.seven(),A.swap(1n,C.five(),f)))

def enter(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,ls: W.Locals,
          i: Nat,m: Nat,rest: W.Code) -> L.View:
  +p = R.owner(a,xs)
  L.look(W.leave(W.exec(dispatch(rest),R.start(Y.ready(p,i,ls),ys),m)))

def layout(p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Limit{True{},0n},Y.ready(p,i,ls)}

def leave(f: W.Flow) -> W.Flow:
  W.leave(W.leave(W.leave(W.leave(f))))

def fallback(rest: W.Code,p: W.Slot,i: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> L.View:
  L.look(leave(W.exec(rest,R.start(layout(p,i,ls),ys),m)))

def direct(p: W.Slot,i: W.Slot,ys: List<&2,List<&2,Nat>>,c: D.Class) -> L.View:
  L.LiveSize{p,i,W.Long{D.size(c)},R.state(ys)}

def mask(+a: Bool,+b: Bool,+c: Bool,sign: Cmp,+zero: L.View,+one: L.View,two: L.View) -> L.View:
  +other = Bool.pick(L.View,b,one,Bool.pick(L.View,Bool.not(c),two,one))
  Bool.pick(L.View,a,zero,Bool.pick(L.View,Bool.not(c),other,
    Bool.pick(L.View,Cmp.is_lt(sign),other,zero)))

def raw(+row: List<&2,Nat>,+p: W.Slot,+i: W.Slot,+ys: List<&2,List<&2,Nat>>,+next: L.View) -> L.View:
  +k = S.cell(row,0n)
  +a = S.cell(row,9n)
  +zero = direct(p,i,ys,D.Class0{})
  +one = direct(p,i,ys,D.Class1{})
  +fixed = Bool.pick(L.View,Nat.is_ne(k,9n),next,
    Bool.pick(L.View,Nat.is_ne(B.single(31n,S.cell(row,5n)),0n),next,zero))
  +array = mask(Nat.is_eq(a,0n),Nat.is_eq(a,1n),Nat.is_eq(a,2n),Z.compare(S.cell(row,2n),0n),
    zero,one,direct(p,i,ys,D.Class2{}))
  +second = Bool.pick(L.View,Nat.is_ne(S.cell(row,11n),0n),zero,one)
  +first = Bool.pick(L.View,Nat.is_eq(S.cell(row,10n),0n),zero,one)
  Bool.pick(L.View,Nat.is_ne(k,3n),Bool.pick(L.View,Nat.is_ne(k,7n),
    Bool.pick(L.View,Nat.is_ne(k,5n),fixed,array),second),first)

def evaluate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
             +i: Nat,+m: Nat,+rest: W.Code) ->
  {enter(a,xs,ys,ls,i,m,rest) ==
   raw(S.row_at(ys,i),W.get(ls,0n),W.get(ls,1n),ys,fallback(rest,R.owner(a,xs),i,ls,ys,m)) : L.View}:
  {==}

def choose(+a: Bool,+b: Bool,+c: Bool,+sign: Cmp,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>) ->
  {mask(a,b,c,sign,direct(p,W.Long{i},ys,D.Class0{}),direct(p,W.Long{i},ys,D.Class1{}),
                   direct(p,W.Long{i},ys,D.Class2{})) ==
   direct(p,W.Long{i},ys,Bool.pick(D.Class,Bool.or(a,Bool.and(c,Cmp.is_ge(sign))),D.Class0{},
                      Bool.pick(D.Class,Bool.or(b,c),D.Class1{},D.Class2{}))) : L.View}:
  match a b c sign:
    case True{} _ _ _: {==}
    case False{} True{} False{} _: {==}
    case False{} False{} False{} _: {==}
    case False{} True{} True{} LT{}: {==}
    case False{} True{} True{} EQ{}: {==}
    case False{} True{} True{} GT{}: {==}
    case False{} False{} True{} LT{}: {==}
    case False{} False{} True{} EQ{}: {==}
    case False{} False{} True{} GT{}: {==}

def pick(+three: Bool,+seven: Bool,+five: Bool,+nine: Bool,+fixed: Bool,+mode: Bool,+flag: Bool,
         +p: W.Slot,+i: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +s: S.Schedule,+m: Nat,+array: D.Class,+other: D.Decision,+v: L.View,
         ok: {v == L.goal(p,i,Q.path(s,S.Modulo{m},xs,ys,i,other)) : L.View}) ->
  {Bool.pick(L.View,Bool.not(three),Bool.pick(L.View,Bool.not(seven),
    Bool.pick(L.View,Bool.not(five),
      Bool.pick(L.View,Bool.not(nine),v,Bool.pick(L.View,Bool.not(fixed),v,direct(p,W.Long{i},ys,D.Class0{}))),
      direct(p,W.Long{i},ys,array)),
    Bool.pick(L.View,Bool.not(flag),direct(p,W.Long{i},ys,D.Class0{}),direct(p,W.Long{i},ys,D.Class1{}))),
    Bool.pick(L.View,mode,direct(p,W.Long{i},ys,D.Class0{}),direct(p,W.Long{i},ys,D.Class1{}))) ==
   L.goal(p,i,Q.path(s,S.Modulo{m},xs,ys,i,Bool.pick(D.Decision,three,
     D.Direct{Bool.pick(D.Class,Bool.not(mode),D.Class1{},D.Class0{})},
     Bool.pick(D.Decision,seven,D.Direct{Bool.pick(D.Class,flag,D.Class1{},D.Class0{})},
       Bool.pick(D.Decision,five,D.Direct{array},
         Bool.pick(D.Decision,Bool.and(nine,fixed),D.Direct{D.Class0{}},other)))))) : L.View}:
  match three seven five nine fixed mode flag:
    case True{} _ _ _ _ True{} _: {==}
    case True{} _ _ _ _ False{} _: {==}
    case False{} True{} _ _ _ _ True{}: {==}
    case False{} True{} _ _ _ _ False{}: {==}
    case False{} False{} True{} _ _ _ _: {==}
    case False{} False{} False{} False{} _ _ _: ok
    case False{} False{} False{} True{} True{} _ _: {==}
    case False{} False{} False{} True{} False{} _ _: ok

def request(xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> D.Decision:
  +k = S.cell(row,0n)
  D.Fields{D.first(xs,k,S.cell(row,3n)),Bool.pick(D.Class,Nat.is_eq(k,9n),D.Class1{},D.Class0{})}

def agree(+p: W.Slot,+i: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +s: S.Schedule,+m: Nat,+row: List<&2,Nat>,+v: L.View,
          ok: {v == L.goal(p,i,Q.path(s,S.Modulo{m},xs,ys,i,request(xs,row))) : L.View}) ->
  {raw(row,p,W.Long{i},ys,v) == L.goal(p,i,Q.path(s,S.Modulo{m},xs,ys,i,D.choose(xs,row))) : L.View}:
  +k = S.cell(row,0n)
  +a = S.cell(row,9n)
  +n = S.cell(row,2n)
  +z = direct(p,W.Long{i},ys,D.Class0{})
  +o = direct(p,W.Long{i},ys,D.Class1{})
  +t = direct(p,W.Long{i},ys,D.Class2{})
  +b = Nat.is_eq(B.single(31n,S.cell(row,5n)),0n)
  +e = Nat.is_eq(S.cell(row,10n),0n)
  +f = Nat.is_eq(S.cell(row,11n),0n)
  +u = Nat.is_eq(a,0n)
  +w = Nat.is_eq(a,1n)
  +d = Nat.is_eq(a,2n)
  +sign = Z.compare(n,0n)
  +rhs = L.goal(p,i,Q.path(s,S.Modulo{m},xs,ys,i,D.choose(xs,row)))
  %Equal.sym(L.View,mask(u,w,d,sign,z,o,t),direct(p,W.Long{i},ys,D.array(a,n)),choose(u,w,d,sign,p,i,ys)) :
    {Bool.pick(L.View,Nat.is_ne(k,3n),Bool.pick(L.View,Nat.is_ne(k,7n),
      Bool.pick(L.View,Nat.is_ne(k,5n),Bool.pick(L.View,Nat.is_ne(k,9n),v,Bool.pick(L.View,Bool.not(b),v,z)),_),
        Bool.pick(L.View,Bool.not(f),z,o)),Bool.pick(L.View,e,z,o)) == rhs : L.View}
  pick(Nat.is_eq(k,3n),Nat.is_eq(k,7n),Nat.is_eq(k,5n),Nat.is_eq(k,9n),b,e,f,
       p,i,xs,ys,s,m,D.array(a,n),request(xs,row),v,ok)

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
             +i: Nat,+m: Nat,+rest: W.Code,+s: S.Schedule,
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             ok: {fallback(rest,R.owner(a,xs),i,ls,ys,m) ==
                  L.goal(R.owner(a,xs),i,Q.path(s,S.Modulo{m},xs,ys,i,request(xs,S.row_at(ys,i)))) : L.View}) ->
  {enter(a,xs,ys,ls,i,m,rest) ==
   L.goal(R.owner(a,xs),i,Q.path(s,S.Modulo{m},xs,ys,i,D.choose(xs,S.row_at(ys,i)))) : L.View}:
  +p = R.owner(a,xs)
  +v = fallback(rest,p,i,ls,ys,m)
  +row = S.row_at(ys,i)
  +rhs = L.goal(p,i,Q.path(s,S.Modulo{m},xs,ys,i,D.choose(xs,row)))
  %Equal.sym(L.View,enter(a,xs,ys,ls,i,m,rest),raw(row,W.get(ls,0n),W.get(ls,1n),ys,v),evaluate(a,xs,ys,ls,i,m,rest)) :
    {_ == rhs : L.View}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {raw(row,_,W.get(ls,1n),ys,v) == rhs : L.View}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {raw(row,p,_,ys,v) == rhs : L.View}
  agree(p,i,xs,ys,s,m,row,v,ok)
