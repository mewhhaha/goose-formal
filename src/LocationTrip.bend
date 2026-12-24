import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Residue.bend as R
import ./Threshold.bend as Th
import ./SignedOrder.bend as O
import ./Positive.bend as P
import ./Complement.bend as Co
import ./RowRange.bend as D
import ./RowBound.bend as H
import ./Arithmetic.bend as Add

# Words have 1 + w bits here. Count lines and columns over a signed range of a text. A newline starts
# column one of the next line. A read outside the text is a fault.
def ended(+w: Nat,+i: Nat,+e: Nat) -> Bool: Cmp.is_ge(Z.order(Z.high(w,i),Z.high(w,e),i,e))
def within(+text: List<&2,Nat>,+i: Nat) -> Bool: Nat.is_lt(i,S.count(text))
def breaks(+text: List<&2,Nat>,+i: Nat) -> Bool: Nat.is_eq(W.byte(text,i),10n)

def pick(a: Bool,b: Bool,h: Bool,last: S.Value,on: S.Value,line: S.Value) -> S.Value:
  Bool.pick(S.Value,a,last,Bool.pick(S.Value,b,Bool.pick(S.Value,h,line,on),S.Fault{}))

def trip(n: Nat,+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+ +k:
      +next = S.sum(1n+w,i,1n)
      pick(ended(w,i,e),within(text,i),breaks(text,i),S.Good{S.Pair{S.Word{l},S.Word{c}}},
        trip(k,w,text,l,S.sum(1n+w,c,1n),next,e),trip(k,w,text,S.sum(1n+w,l,1n),1n,next,e))

# Two pairs of continuations need to agree only where the loop goes on.
def Same(u1: S.Value,v1: S.Value,u2: S.Value,v2: S.Value) -> Type:
  {u1 == v1 : S.Value} & {u2 == v2 : S.Value}

def first(+u1: S.Value,+v1: S.Value,+u2: S.Value,+v2: S.Value,p: Same(u1,v1,u2,v2)) -> {u1 == v1 : S.Value}:
  match p:
    case (x,y): x

def second(+u1: S.Value,+v1: S.Value,+u2: S.Value,+v2: S.Value,p: Same(u1,v1,u2,v2)) -> {u2 == v2 : S.Value}:
  match p:
    case (x,y): y

def going(a: Bool,b: Bool) -> Bool: Bool.and(Bool.not(a),b)

def agree(+a: Bool,+b: Bool,+h: Bool,+last: S.Value,+u1: S.Value,+u2: S.Value,+v1: S.Value,+v2: S.Value,
          rest: {going(a,b) == True{} : Bool} -> Same(u1,v1,u2,v2)) -> {pick(a,b,h,last,u1,u2) == pick(a,b,h,last,v1,v2) : S.Value}:
  match a b h:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} True{}:
      second(u1,v1,u2,v2,rest({==}))
    case False{} True{} False{}:
      first(u1,v1,u2,v2,rest({==}))

# What a visit that goes on says about the cursor.
def right(+a: Bool,+b: Bool,ok: {going(a,b) == True{} : Bool}) -> A.Truth(b):
  match a b:
    case _ True{}: Unit{}
    case True{} False{}: %ok : A.Truth(Bool.not(_)) Unit{}
    case False{} False{}: %ok : A.Truth(Bool.not(_)) Unit{}

def left(+a: Bool,+b: Bool,ok: {going(a,b) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}: Equal.sym(Bool,False{},True{},ok)
    case False{}: {==}

def limit(neg: Bool,+e: Nat) -> Nat: Bool.pick(Nat,neg,0n,e)

def less(o: Cmp,go: {Cmp.is_ge(o) == False{} : Bool}) -> A.Truth(Cmp.is_lt(o)):
  match o:
    case LT{}: Unit{}
    case EQ{}: %go : A.Truth(_) Unit{}
    case GT{}: %go : A.Truth(_) Unit{}

# A cursor below 2^w that goes on is below a limit below 2^w.
def under(+w: Nat,+s: Bool,+i: Nat,+e: Nat,go: {Cmp.is_ge(Z.order(False{},s,i,e)) == False{} : Bool}) -> Z.Below(i,limit(s,e)):
  match s:
    case True{}: Empty.absurd(Z.Below(i,0n),%go : A.Truth(_) Unit{})
    case False{}: R.below(i,e,less(Nat.cmp(i,e),go))

def room(+w: Nat,+s: Bool,+i: Nat,+e: Nat,half: O.Half(s,Z.weight(w),e),go: {Cmp.is_ge(Z.order(False{},s,i,e)) == False{} : Bool}) ->
  Z.Below(1n+i,Z.weight(w)):
  match s:
    case True{}: Empty.absurd(Z.Below(1n+i,Z.weight(w)),%go : A.Truth(_) Unit{})
    case False{}: Th.grow(1n+i,1n+e,Z.weight(w),R.below(i,e,less(Nat.cmp(i,e),go)),half)

def lowered(+w: Nat,+i: Nat,+e: Nat,+low: {Z.high(w,i) == False{} : Bool},+go: {ended(w,i,e) == False{} : Bool}) ->
  {Cmp.is_ge(Z.order(False{},Z.high(w,e),i,e)) == False{} : Bool}:
  %low : {Cmp.is_ge(Z.order(_,Z.high(w,e),i,e)) == False{} : Bool} go

def bound(+w: Nat,kind: Bool,+text: List<&2,Nat>,+e: Nat) -> Nat:
  Bool.pick(Nat,kind,S.count(text),limit(Z.high(w,e),e))

def reach(+w: Nat,kind: Bool,+text: List<&2,Nat>,+i: Nat,+e: Nat,a: Z.Below(i,S.count(text)),b: Z.Below(i,limit(Z.high(w,e),e))) ->
  Z.Below(i,bound(w,kind,text,e)):
  match kind:
    case True{}: a
    case False{}: b

def ahead(+w: Nat,+i: Nat,fit: Z.Below(1n+i,Z.weight(w))) -> {S.sum(1n+w,i,1n) == 1n+i : Nat}:
  %A.swap(i,1n) : {S.sum(1n+w,i,1n) == _ : Nat}
  P.residue(1n+w,i,1n,P.extend(w,Nat.add(i,1n),
    %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : Z.Below(_,Z.weight(w)) fit))

# The bound b is reached within k more visits from cursor i.
def Enough(+k: Nat,+i: Nat,+b: Nat) -> Data: {Nat.is_lt(b,1n+Nat.add(k,i)) == True{} : Bool}

def onward(+k: Nat,+i: Nat,+b: Nat,ok: Enough(1n+k,i,b)) -> Enough(k,1n+i,b):
  %Equal.sym(Nat,Nat.add(k,1n+i),1n+Nat.add(k,i),A.right_succ(k,i)) : {Nat.is_lt(b,1n+_) == True{} : Bool} ok

def more(+a: S.Value,+b: S.Value,+c: S.Value,+d: S.Value,x: {a == b : S.Value},y: {c == d : S.Value}) -> Same(a,b,c,d): (x,y)

# From a cursor below 2^w, enough visits for the text or for the limit
# give the same result as any larger number.
def low(k: Nat,+x: Nat,+w: Nat,+kind: Bool,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,
        +start: {Z.high(w,i) == False{} : Bool},+enough: Enough(k,i,bound(w,kind,text,e))) ->
  {trip(1n+k,w,text,l,c,i,e) == trip(1n+Nat.add(k,x),w,text,l,c,i,e) : S.Value}:
  match k:
    case 0n:
      +a = ended(w,i,e)
      +b = within(text,i)
      +last : S.Value = S.Good{S.Pair{S.Word{l},S.Word{c}}}
      +next = S.sum(1n+w,i,1n)
      +c1 = S.sum(1n+w,c,1n)
      +l1 = S.sum(1n+w,l,1n)
      agree(a,b,breaks(text,i),last,S.Fault{},S.Fault{},trip(x,w,text,l,c1,next,e),trip(x,w,text,l1,1n,next,e),
        +ok => Empty.absurd(Same(S.Fault{},trip(x,w,text,l,c1,next,e),S.Fault{},trip(x,w,text,l1,1n,next,e)),
          D.impossible(i,bound(w,kind,text,e),
            reach(w,kind,text,i,e,R.below(i,S.count(text),right(a,b,ok)),under(w,Z.high(w,e),i,e,lowered(w,i,e,start,left(a,b,ok)))),
            H.less(bound(w,kind,text,e),1n+i,enough))))
    case 1n+ +j:
      +a = ended(w,i,e)
      +b = within(text,i)
      +last : S.Value = S.Good{S.Pair{S.Word{l},S.Word{c}}}
      +next = S.sum(1n+w,i,1n)
      +c1 = S.sum(1n+w,c,1n)
      +l1 = S.sum(1n+w,l,1n)
      +y = Nat.add(j,x)
      agree(a,b,breaks(text,i),last,trip(1n+j,w,text,l,c1,next,e),trip(1n+j,w,text,l1,1n,next,e),
        trip(1n+y,w,text,l,c1,next,e),trip(1n+y,w,text,l1,1n,next,e),
        +ok => 
          +go = lowered(w,i,e,start,left(a,b,ok))
          +one = ahead(w,i,room(w,Z.high(w,e),i,e,O.sign(w,e),go))
          +clear = D.clear(w,1n+i,room(w,Z.high(w,e),i,e,O.sign(w,e),go))
          %Equal.sym(Nat,next,1n+i,one) : Same(trip(1n+j,w,text,l,c1,_,e),trip(1n+y,w,text,l,c1,_,e),
            trip(1n+j,w,text,l1,1n,_,e),trip(1n+y,w,text,l1,1n,_,e))
          (low(j,x,w,kind,text,l,c1,1n+i,e,clear,onward(j,i,bound(w,kind,text,e),enough)),
           low(j,x,w,kind,text,l1,1n,1n+i,e,clear,onward(j,i,bound(w,kind,text,e),enough))))

def split(f: Bool,+g: Bool,+a: S.Value,+b: S.Value,+c: S.Value,+d: S.Value,same: {g == f : Bool},
          yes: {g == True{} : Bool} -> Same(a,b,c,d),no: {g == False{} : Bool} -> Same(a,b,c,d)) -> Same(a,b,c,d):
  match f:
    case True{}: yes(same)
    case False{}: no(same)

def none(a: Nat,p: Z.Below(a,0n)) -> Empty:
  match a:
    case 0n: match p:
    case 1n+b: match p:

def tight(i: Nat,m: Nat,fit: Z.Below(i,1n+m),+last: {Nat.is_lt(i,m) == False{} : Bool}) -> {i == m : Nat}:
  match i m:
    case 0n 0n: {==}
    case 0n 1n+b: Empty.absurd({0n == 1n+b : Nat},%last : A.Truth(_) Unit{})
    case 1n+a 0n: Empty.absurd({1n+a == 0n : Nat},none(a,fit))
    case 1n+a 1n+b:
      %tight(a,b,fit,last) : {1n+a == 1n+_ : Nat}
      {==}

# The last word wraps to zero.
def wrapped(+w: Nat,+i: Nat,end: {i == Z.mask(1n+w) : Nat}) -> {S.sum(1n+w,i,1n) == 0n : Nat}:
  +m = Z.mask(1n+w)
  %Equal.sym(Nat,i,m,end) : {S.sum(1n+w,_,1n) == 0n : Nat}
  %Equal.sym(Nat,S.sum(1n+w,m,1n),Nat.mod(Nat.add(m,1n),1n+m),Add.addition(1n+w,m,1n)) : {_ == 0n : Nat}
  %Equal.sym(Nat,Nat.add(m,1n),1n+m,A.swap(m,1n)) : {Nat.mod(_,1n+m) == 0n : Nat}
  %Equal.sym(Nat,Nat.mod(1n+m,1n+m),R.tick(m,Nat.mod(m,1n+m)),R.step(m,m)) : {_ == 0n : Nat}
  %Equal.sym(Nat,Nat.mod(m,1n+m),m,R.exact(m,m,R.self(m))) : {R.tick(m,_) == 0n : Nat}
  R.reset(m)

def chain(+a: Nat,+b: Nat,+c: Nat,p: Z.Below(a,1n+b),q: Z.Below(b,1n+c)) -> Z.Below(a,1n+c):
  Th.grow(a,1n+b,1n+c,p,q)

# A text that reaches past every word leaves at least 2^w visits after
# the cursor wraps to zero.
def rest(+h: Nat,+t: Nat,+n: Nat,+j: Nat,long: Z.Below(t,1n+n),enough: Z.Below(Nat.add(h,n),1n+Nat.add(j,t))) -> Z.Below(h,1n+j):
  O.strip(t,h,1n+j,
    %A.swap(h,t) : Z.Below(_,Nat.add(t,1n+j))
    %A.swap(1n+j,t) : Z.Below(Nat.add(h,t),_)
    chain(Nat.add(h,t),Nat.add(h,n),Nat.add(j,t),Th.shifted(h,t,n,long),enough))

def capped(s: Bool,+h: Nat,+j: Nat,+e: Nat,half: O.Half(s,h,e),fit: Z.Below(h,1n+j)) -> Z.Below(limit(s,e),1n+j):
  match s:
    case True{}: Unit{}
    case False{}: A.weaken(e,j,Th.grow(e,h,j,half,fit))

def later(+w: Nat,+i: Nat,+fit: {Nat.is_lt(1n+i,Z.weight(1n+w)) == True{} : Bool}) -> {S.sum(1n+w,i,1n) == 1n+i : Nat}:
  %A.swap(i,1n) : {S.sum(1n+w,i,1n) == _ : Nat}
  P.residue(1n+w,i,1n,
    %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : Z.Below(_,Z.weight(1n+w)) H.less(1n+i,Z.weight(1n+w),fit))

# A cursor at or above 2^w goes on only inside a text of that size. It
# counts up, wraps to zero and stops at a limit below 2^w.
def top(k: Nat,+x: Nat,+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,
        +word: {Nat.is_lt(i,Z.weight(1n+w)) == True{} : Bool},+enough: Enough(k,i,Nat.add(Z.weight(w),S.count(text)))) ->
  {trip(1n+k,w,text,l,c,i,e) == trip(1n+Nat.add(k,x),w,text,l,c,i,e) : S.Value}:
  match k:
    case 0n:
      +a = ended(w,i,e)
      +b = within(text,i)
      +next = S.sum(1n+w,i,1n)
      +c1 = S.sum(1n+w,c,1n)
      +l1 = S.sum(1n+w,l,1n)
      +n = S.count(text)
      +h = Z.weight(w)
      agree(a,b,breaks(text,i),S.Good{S.Pair{S.Word{l},S.Word{c}}},S.Fault{},S.Fault{},trip(x,w,text,l,c1,next,e),trip(x,w,text,l1,1n,next,e),
        +ok => Empty.absurd(Same(S.Fault{},trip(x,w,text,l,c1,next,e),S.Fault{},trip(x,w,text,l1,1n,next,e)),
          D.impossible(i,Nat.add(h,n),
            %A.swap(n,h) : Z.Below(i,_)
            A.room(i,n,h,R.below(i,n,right(a,b,ok))),
            H.less(Nat.add(h,n),1n+i,enough))))
    case 1n+ +j:
      +a = ended(w,i,e)
      +b = within(text,i)
      +next = S.sum(1n+w,i,1n)
      +c1 = S.sum(1n+w,c,1n)
      +l1 = S.sum(1n+w,l,1n)
      +n = S.count(text)
      +h = Z.weight(w)
      +m = Z.mask(1n+w)
      +y = Nat.add(j,x)
      +g = Nat.is_lt(1n+i,1n+m)
      +u = trip(1n+j,w,text,l,c1,next,e)
      +v = trip(1n+y,w,text,l,c1,next,e)
      +p = trip(1n+j,w,text,l1,1n,next,e)
      +q = trip(1n+y,w,text,l1,1n,next,e)
      agree(a,b,breaks(text,i),S.Good{S.Pair{S.Word{l},S.Word{c}}},u,p,v,q,
        +ok => split(g,g,u,v,p,q,{==},
          +yes =>
            %Equal.sym(Nat,next,1n+i,later(w,i,yes)) : Same(trip(1n+j,w,text,l,c1,_,e),trip(1n+y,w,text,l,c1,_,e),
              trip(1n+j,w,text,l1,1n,_,e),trip(1n+y,w,text,l1,1n,_,e))
            (top(j,x,w,text,l,c1,1n+i,e,yes,onward(j,i,Nat.add(h,n),enough)),
             top(j,x,w,text,l1,1n,1n+i,e,yes,onward(j,i,Nat.add(h,n),enough))),
          +no =>
            +end = tight(i,m,H.less(i,1n+m,word),no)
            +zero = D.clear(w,0n,Unit{})
            +fit = R.smaller(limit(Z.high(w,e),e),1n+Nat.add(j,0n),
              %Equal.sym(Nat,Nat.add(j,0n),j,A.right_zero(j)) : Z.Below(limit(Z.high(w,e),e),1n+_)
              capped(Z.high(w,e),h,j,e,O.sign(w,e),rest(h,1n+m,n,j,
                %end : Z.Below(_,n) R.below(i,n,right(a,b,ok)),
                %Equal.sym(Nat,Nat.add(j,1n+m),1n+Nat.add(j,m),A.right_succ(j,m)) : Z.Below(Nat.add(h,n),1n+_)
                %end : Z.Below(Nat.add(h,n),2n+Nat.add(j,_))
                H.less(Nat.add(h,n),2n+Nat.add(j,i),enough))))
            %Equal.sym(Nat,next,0n,wrapped(w,i,end)) : Same(trip(1n+j,w,text,l,c1,_,e),trip(1n+y,w,text,l,c1,_,e),
              trip(1n+j,w,text,l1,1n,_,e),trip(1n+y,w,text,l1,1n,_,e))
            (low(j,x,w,False{},text,l,c1,0n,e,zero,fit),low(j,x,w,False{},text,l1,1n,0n,e,zero,fit))))

def sided(s: Bool,+x: Nat,+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,
          +word: {Nat.is_lt(i,Z.weight(1n+w)) == True{} : Bool},+same: {Z.high(w,i) == s : Bool},half: O.Half(s,Z.weight(w),i)) ->
  {trip(1n+S.count(text),w,text,l,c,i,e) == trip(1n+Nat.add(S.count(text),x),w,text,l,c,i,e) : S.Value}:
  match s:
    case False{}:
      +n = S.count(text)
      low(n,x,w,True{},text,l,c,i,e,same,R.smaller(n,1n+Nat.add(n,i),D.start(n,i)))
    case True{}:
      +n = S.count(text)
      +h = Z.weight(w)
      top(n,x,w,text,l,c,i,e,word,R.smaller(Nat.add(h,n),1n+Nat.add(n,i),
        %A.swap(n,h) : Z.Below(_,1n+Nat.add(n,i))
        Th.shifted(n,h,i,half)))

# One visit for each byte and a last one always suffice.
def settled(+x: Nat,+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+word: {Nat.is_lt(i,Z.weight(1n+w)) == True{} : Bool}) ->
  {trip(1n+S.count(text),w,text,l,c,i,e) == trip(1n+Nat.add(S.count(text),x),w,text,l,c,i,e) : S.Value}:
  sided(Z.high(w,i),x,w,text,l,c,i,e,word,{==},O.sign(w,i))
