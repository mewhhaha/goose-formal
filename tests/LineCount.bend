import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Bounds.bend as A
import ./Residue.bend as R
import ./RowRange.bend as D
import ./RowBound.bend as H
import ./Threshold.bend as Th
import ./Positive.bend as P
import ./Target.bend as T

# The program record with its text. Later fields are arbitrary.
def program(+q: Nat,+d: Nat,+text: List<&2,Nat>,+rest: W.Slot) -> W.Slot:
  W.Record{q,0n,W.Cell{0n,W.Header{d,W.Packed{d,S.count(text),text}},rest}}

# The locals at the loop header. All but five come from arbitrary older
# locals, so the statement below holds again after an iteration.
def held(+j: Nat,+p: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Slot:
  Bool.pick(W.Slot,Nat.is_eq(j,0n),p,Bool.pick(W.Slot,Nat.is_eq(j,T.line()),W.Long{l},
    Bool.pick(W.Slot,Nat.is_eq(j,T.column()),W.Long{c},Bool.pick(W.Slot,Nat.is_eq(j,T.cursor()),W.Long{i},
      Bool.pick(W.Slot,Nat.is_eq(j,T.limit()),W.Long{e},W.get(o,j))))))

def filled(n: Nat,+p: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  match n:
    case 0n: o
    case 1n+j:
      +j = j
      W.SetAt{j,held(j,p,l,c,i,e,o),filled(j,p,l,c,i,e,o)}

def frame(+p: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  filled(T.kept(),p,l,c,i,e,o)

def seen(+q: Nat,+d: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  +view : W.Slot = W.Packed{d,S.count(text),text}
  W.SetAt{T.view(),view,W.SetAt{T.header(),W.Header{d,view},W.SetAt{T.saved(),W.Long{i},frame(program(q,d,text,r),l,c,i,e,o)}}}

# The two ways to reach the header again.
def newline(+q: Nat,+d: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{T.cursor(),W.Long{S.sum(64n,i,1n)},W.SetAt{T.column(),W.Long{1n},W.SetAt{T.line(),W.Long{S.sum(64n,l,1n)},seen(q,d,text,r,l,c,i,e,o)}}}

def other(+q: Nat,+d: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{T.cursor(),W.Long{S.sum(64n,i,1n)},W.SetAt{T.column(),W.Long{S.sum(64n,c,1n)},seen(q,d,text,r,l,c,i,e,o)}}

# The loop leaves these states unchanged. Once an output buffer has a
# published length, the interpreter allows no table read, because the
# output might be the text. So a written state has length zero here.
type Quiet is Data:
  Idle{sp: W.Slot}
  Framed{sp: W.Slot,top: Nat,row: W.Slot}
  Unwritten{sp: W.Slot,old: List<&2,Nat>,more: List<&2,Nat>,cursor: Nat,spare: Nat,area: W.Workspace}

def state(z: Quiet) -> W.State:
  match z:
    case Idle{sp}: W.Plain{sp}
    case Framed{sp,top,row}: W.Copying{sp,top,row}
    case Unwritten{sp,old,more,cursor,spare,area}: W.Writing{sp,old,more,0n,cursor,spare,area}

def choice(a: Bool,b: Bool,c: Bool,d: Bool,last: W.Flow,no: W.Flow,yes: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,a,last,Bool.pick(W.Flow,b,W.Trap{},Bool.pick(W.Flow,c,Bool.pick(W.Flow,Bool.not(d),no,yes),W.Trap{})))

def ended(+i: Nat,+e: Nat) -> Bool: Cmp.is_ge(Z.compare(i,e))
def beyond(+text: List<&2,Nat>,+i: Nat) -> Bool: Nat.is_ge(i,S.count(text))
def within(+text: List<&2,Nat>,+i: Nat) -> Bool: Nat.is_lt(i,S.count(text))
def breaks(+text: List<&2,Nat>,+i: Nat) -> Bool: Nat.is_eq(W.byte(text,i),10n)

def turn(+k: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+z: Quiet,+m: Nat) ->
  {F.path(W.scheduled(k,T.body(),frame(program(q,d,text,r),l,c,i,e,o),state(z),m)) ==
   choice(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),W.Jump{1n,frame(program(q,d,text,r),l,c,i,e,o),state(z)},
     W.Jump{0n,other(q,d,text,r,l,c,i,e,o),state(z)},W.Jump{0n,newline(q,d,text,r,l,c,i,e,o),state(z)}) : W.Flow}:
  match k z:
    case 0n Idle{sp}: {==}
    case 0n Framed{sp,top,row}: {==}
    case 0n Unwritten{sp,old,more,cursor,spare,area}: {==}
    case 1n+j Idle{sp}: {==}
    case 1n+j Framed{sp,top,row}: {==}
    case 1n+j Unwritten{sp,old,more,cursor,spare,area}: {==}

def again(+k: Nat,+f: W.Flow,+m: Nat) -> W.Flow:
  F.path(W.rounds(k,T.body(),f,m))

# Choosing the branch taken in one iteration first does not change the
# result of all remaining iterations.
def through(+k: Nat,+f: W.Flow,+m: Nat) -> {again(k,f,m) == again(k,F.path(f),m) : W.Flow}:
  match k f:
    case 0n W.Fork{True{},+yes,+no}: through(0n,yes,m)
    case 0n W.Fork{False{},+yes,+no}: through(0n,no,m)
    case 1n+ +j W.Fork{True{},+yes,+no}: through(1n+j,yes,m)
    case 1n+ +j W.Fork{False{},+yes,+no}: through(1n+j,no,m)
    case _ W.Run{ls,s,st}: {==}
    case _ W.Jump{b,ls,st}: {==}
    case _ W.Exited{v,st}: {==}
    case _ W.Trap{}: {==}

def choose(+k: Nat,+a: Bool,+b: Bool,+c: Bool,+d: Bool,+last: W.Locals,+no: W.Flow,+yes: W.Flow,+st: W.State,+m: Nat) ->
  {again(k,choice(a,b,c,d,W.Jump{1n,last,st},no,yes),m) ==
   choice(a,b,c,d,W.Jump{0n,last,st},again(k,no,m),again(k,yes,m)) : W.Flow}:
  match k a b c d:
    case 0n True{} _ _ _: {==}
    case 1n+j True{} _ _ _: {==}
    case 0n False{} True{} _ _: {==}
    case 1n+j False{} True{} _ _: {==}
    case 0n False{} False{} False{} _: {==}
    case 1n+j False{} False{} False{} _: {==}
    case _ False{} False{} True{} True{}: {==}
    case _ False{} False{} True{} False{}: {==}

# The meaning of the loop on its locals. A read past the text traps.
def steps(n: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+st: W.State) -> W.Flow:
  match n:
    case 0n: W.Trap{}
    case 1n+k:
      +k = k
      +after = S.sum(64n,i,1n)
      choice(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),W.Jump{0n,frame(program(q,d,text,r),l,c,i,e,o),st},
        steps(k,q,d,text,r,l,S.sum(64n,c,1n),after,e,other(q,d,text,r,l,c,i,e,o),st),
        steps(k,q,d,text,r,S.sum(64n,l,1n),1n,after,e,newline(q,d,text,r,l,c,i,e,o),st))

def resumed(+k: Nat,+ls: W.Locals,+st: W.State,+m: Nat) -> W.Flow:
  again(k,W.scheduled(k,T.body(),ls,st,m),m)

def once(+k: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+z: Quiet,+m: Nat) ->
  {resumed(k,frame(program(q,d,text,r),l,c,i,e,o),state(z),m) ==
   choice(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),W.Jump{0n,frame(program(q,d,text,r),l,c,i,e,o),state(z)},
     again(k,W.Jump{0n,other(q,d,text,r,l,c,i,e,o),state(z)},m),
     again(k,W.Jump{0n,newline(q,d,text,r,l,c,i,e,o),state(z)},m)) : W.Flow}:
  +ls = frame(program(q,d,text,r),l,c,i,e,o)
  +f = W.scheduled(k,T.body(),ls,state(z),m)
  +x : W.Flow = W.Jump{0n,other(q,d,text,r,l,c,i,e,o),state(z)}
  +y : W.Flow = W.Jump{0n,newline(q,d,text,r,l,c,i,e,o),state(z)}
  +a = ended(i,e)
  +b = beyond(text,i)
  +g = within(text,i)
  +h = breaks(text,i)
  +want = choice(a,b,g,h,W.Jump{0n,ls,state(z)},again(k,x,m),again(k,y,m))
  %Equal.sym(W.Flow,again(k,f,m),again(k,F.path(f),m),through(k,f,m)) : {_ == want : W.Flow}
  %Equal.sym(W.Flow,F.path(f),choice(a,b,g,h,W.Jump{1n,ls,state(z)},x,y),turn(k,q,d,text,r,l,c,i,e,o,z,m)) : {again(k,_,m) == want : W.Flow}
  choose(k,a,b,g,h,ls,x,y,state(z),m)

def both(+f: Bool,+b: Bool,+g: Bool,+h: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+u: W.Flow,+v: W.Flow,
         left: {x == u : W.Flow},right: {y == v : W.Flow}) -> {choice(f,b,g,h,last,x,y) == choice(f,b,g,h,last,u,v) : W.Flow}:
  %left : {choice(f,b,g,h,last,x,y) == choice(f,b,g,h,last,_,v) : W.Flow}
  %right : {choice(f,b,g,h,last,x,y) == choice(f,b,g,h,last,x,_) : W.Flow}
  {==}

# For every remaining budget the quoted loop computes exactly steps.
def follows(+k: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+z: Quiet,+m: Nat) ->
  {resumed(k,frame(program(q,d,text,r),l,c,i,e,o),state(z),m) == steps(1n+k,q,d,text,r,l,c,i,e,o,state(z)) : W.Flow}:
  match k:
    case 0n: once(0n,q,d,text,r,l,c,i,e,o,z,m)
    case 1n+ +j:
      +o1 = other(q,d,text,r,l,c,i,e,o)
      +o2 = newline(q,d,text,r,l,c,i,e,o)
      +after = S.sum(64n,i,1n)
      +want = steps(2n+j,q,d,text,r,l,c,i,e,o,state(z))
      +x = again(1n+j,W.Jump{0n,o1,state(z)},m)
      +y = again(1n+j,W.Jump{0n,o2,state(z)},m)
      +last : W.Flow = W.Jump{0n,frame(program(q,d,text,r),l,c,i,e,o),state(z)}
      %Equal.sym(W.Flow,resumed(1n+j,frame(program(q,d,text,r),l,c,i,e,o),state(z),m),
        choice(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),last,x,y),once(1n+j,q,d,text,r,l,c,i,e,o,z,m)) : {_ == want : W.Flow}
      both(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),last,x,y,
        steps(1n+j,q,d,text,r,l,S.sum(64n,c,1n),after,e,o1,state(z)),
        steps(1n+j,q,d,text,r,S.sum(64n,l,1n),1n,after,e,o2,state(z)),
        follows(j,q,d,text,r,l,S.sum(64n,c,1n),after,e,o1,z,m),
        follows(j,q,d,text,r,S.sum(64n,l,1n),1n,after,e,o2,z,m))

# Line and column after r more bytes, by the rule in the source. A newline
# starts column one of the next line, any other byte advances the column.
def place(r: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat) -> W.Stack:
  match r:
    case 0n: W.Push{W.Long{l},W.Push{W.Long{c},W.Push{W.Long{i},W.EmptyStack{}}}}
    case 1n+k:
      +k = k
      Bool.pick(W.Stack,Bool.not(breaks(text,i)),place(k,text,l,S.sum(64n,c,1n),1n+i),place(k,text,S.sum(64n,l,1n),1n,1n+i))

def counters(f: W.Flow) -> W.Stack:
  match f:
    case W.Jump{0n,+ls,st}: W.Push{W.get(ls,T.line()),W.Push{W.get(ls,T.column()),W.Push{W.get(ls,T.cursor()),W.EmptyStack{}}}}
    case _: W.EmptyStack{}

def before(+k: Nat,+i: Nat,+e: Nat,sum: {Nat.add(1n+k,i) == e : Nat}) -> {Nat.is_lt(i,e) == True{} : Bool}:
  %sum : {Nat.is_lt(i,_) == True{} : Bool}
  %A.swap(i,1n+k) : {Nat.is_lt(i,_) == True{} : Bool}
  R.more(i,k)

def flip(o: Cmp,less: {Cmp.is_lt(o) == True{} : Bool}) -> {Cmp.is_ge(o) == False{} : Bool}:
  match o:
    case LT{}: {==}
    case EQ{}: Equal.sym(Bool,False{},True{},less)
    case GT{}: Equal.sym(Bool,False{},True{},less)

def opposite(+x: Nat,+y: Nat,less: {Nat.is_lt(x,y) == True{} : Bool}) -> {Nat.is_ge(x,y) == False{} : Bool}:
  flip(Nat.cmp(x,y),less)

def signed(+i: Nat,+e: Nat,a: Z.Below(i,Z.weight(63n)),b: Z.Below(e,Z.weight(63n))) -> {ended(i,e) == Nat.is_ge(i,e) : Bool}:
  %Equal.sym(Cmp,Z.compare(i,e),Nat.cmp(i,e),D.same(True{},i,e,a,b)) : {Cmp.is_ge(_) == Nat.is_ge(i,e) : Bool}
  {==}

def split(+h: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow) ->
  {counters(choice(False{},False{},True{},h,last,x,y)) == Bool.pick(W.Stack,Bool.not(h),counters(x),counters(y)) : W.Stack}:
  match h:
    case True{}: {==}
    case False{}: {==}

def chosen(+a: Bool,+b: Bool,+g: Bool,+h: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+u: W.Stack,+v: W.Stack,
           go: {a == False{} : Bool},safe: {b == False{} : Bool},valid: {g == True{} : Bool},
           left: {counters(x) == u : W.Stack},right: {counters(y) == v : W.Stack}) ->
  {counters(choice(a,b,g,h,last,x,y)) == Bool.pick(W.Stack,Bool.not(h),u,v) : W.Stack}:
  %Equal.sym(Bool,a,False{},go) : {counters(choice(_,b,g,h,last,x,y)) == Bool.pick(W.Stack,Bool.not(h),u,v) : W.Stack}
  %Equal.sym(Bool,b,False{},safe) : {counters(choice(False{},_,g,h,last,x,y)) == Bool.pick(W.Stack,Bool.not(h),u,v) : W.Stack}
  %Equal.sym(Bool,g,True{},valid) : {counters(choice(False{},False{},_,h,last,x,y)) == Bool.pick(W.Stack,Bool.not(h),u,v) : W.Stack}
  %left : {counters(choice(False{},False{},True{},h,last,x,y)) == Bool.pick(W.Stack,Bool.not(h),_,v) : W.Stack}
  %right : {counters(choice(False{},False{},True{},h,last,x,y)) == Bool.pick(W.Stack,Bool.not(h),counters(x),_) : W.Stack}
  split(h,last,x,y)

def positive(+e: Nat,ok: {Bool.not(Z.high(63n,e)) == True{} : Bool}) -> Z.Below(e,Z.weight(63n)):
  P.below(63n,e,%Equal.sym(Bool,Bool.not(Z.high(63n,e)),True{},ok) : {S.bit(_) == S.bit(True{}) : S.Value} {==})

# Prove the bounds for a general limit, so 2^63 is never expanded.
def under(+i: Nat,+e: Nat,+w: Nat,inside: {Nat.is_lt(i,e) == True{} : Bool},small: Z.Below(e,w)) -> Z.Below(i,w):
  Th.grow(i,e,w,H.less(i,e,inside),A.weaken(e,w,small))

def after(+i: Nat,+e: Nat,+w: Nat,inside: {Nat.is_lt(i,e) == True{} : Bool},small: Z.Below(e,w)) -> Z.Below(1n+i,w):
  Th.grow(1n+i,1n+e,w,H.less(i,e,inside),small)

def equal(n: Nat) -> {Nat.is_ge(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: equal(k)

# From cursor i with r bytes left, the loop leaves the source line and
# column. Any larger budget gives the same result.
def reaches(+r: Nat,+x: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+rest: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+st: W.State,
            +sum: {Nat.add(r,i) == e : Nat},+small: {Bool.not(Z.high(63n,e)) == True{} : Bool},+fits: {Nat.is_lt(e,1n+S.count(text)) == True{} : Bool}) ->
  {counters(steps(1n+Nat.add(r,x),q,d,text,rest,l,c,i,e,o,st)) == place(r,text,l,c,i) : W.Stack}:
  match r:
    case 0n:
      +last : W.Flow = W.Jump{0n,frame(program(q,d,text,rest),l,c,i,e,o),st}
      +on = steps(x,q,d,text,rest,l,S.sum(64n,c,1n),S.sum(64n,i,1n),e,other(q,d,text,rest,l,c,i,e,o),st)
      +nl = steps(x,q,d,text,rest,S.sum(64n,l,1n),1n,S.sum(64n,i,1n),e,newline(q,d,text,rest,l,c,i,e,o),st)
      +low : {Bool.not(Z.high(63n,i)) == True{} : Bool} = %Equal.sym(Nat,i,e,sum) : {Bool.not(Z.high(63n,_)) == True{} : Bool} small
      stop : {ended(i,e) == True{} : Bool} = %sum : {ended(i,_) == True{} : Bool}
        %Equal.sym(Bool,ended(i,i),Nat.is_ge(i,i),signed(i,i,positive(i,low),positive(i,low))) : {_ == True{} : Bool} equal(i)
      %Equal.sym(Bool,ended(i,e),True{},stop) :
        {counters(choice(_,beyond(text,i),within(text,i),breaks(text,i),last,on,nl)) == place(0n,text,l,c,i) : W.Stack}
      {==}
    case 1n+ +k:
      +next = S.sum(64n,i,1n)
      +o1 = other(q,d,text,rest,l,c,i,e,o)
      +o2 = newline(q,d,text,rest,l,c,i,e,o)
      +n : Nat = 1n+Nat.add(k,x)
      +inside = before(k,i,e,sum)
      +end : Nat = 1n+S.count(text)
      +valid = R.smaller(i,S.count(text),Th.grow(i,e,S.count(text),H.less(i,e,inside),H.less(e,end,fits)))
      +one = D.incremented(i,after(i,e,Z.weight(63n),inside,positive(e,small)))
      moved : {Nat.add(k,1n+i) == e : Nat} = %Equal.sym(Nat,Nat.add(k,1n+i),1n+Nat.add(k,i),A.right_succ(k,i)) : {_ == e : Nat} sum
      +moved = moved
      go : {ended(i,e) == False{} : Bool} = %Equal.sym(Bool,ended(i,e),Nat.is_ge(i,e),signed(i,e,under(i,e,Z.weight(63n),inside,positive(e,small)),positive(e,small))) :
        {_ == False{} : Bool} opposite(i,e,inside)
      chosen(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),W.Jump{0n,frame(program(q,d,text,rest),l,c,i,e,o),st},
        steps(n,q,d,text,rest,l,S.sum(64n,c,1n),next,e,o1,st),steps(n,q,d,text,rest,S.sum(64n,l,1n),1n,next,e,o2,st),
        place(k,text,l,S.sum(64n,c,1n),1n+i),place(k,text,S.sum(64n,l,1n),1n,1n+i),
        go,opposite(i,S.count(text),valid),valid,
        %Equal.sym(Nat,next,1n+i,one) : {counters(steps(n,q,d,text,rest,l,S.sum(64n,c,1n),_,e,o1,st)) == place(k,text,l,S.sum(64n,c,1n),1n+i) : W.Stack}
          reaches(k,x,q,d,text,rest,l,S.sum(64n,c,1n),1n+i,e,o1,st,moved,small,fits),
        %Equal.sym(Nat,next,1n+i,one) : {counters(steps(n,q,d,text,rest,S.sum(64n,l,1n),1n,_,e,o2,st)) == place(k,text,S.sum(64n,l,1n),1n,1n+i) : W.Stack}
          reaches(k,x,q,d,text,rest,S.sum(64n,l,1n),1n,1n+i,e,o2,st,moved,small,fits))

def loop() -> W.Code:
  W.Loop{T.body(),W.End{}}

# Enter with any locals that hold the program, both counters, the cursor
# and the limit. The first header visit refreshes all kept locals.
def slots(n: Nat,+p: W.Slot,+l: W.Slot,+c: W.Slot,+i: W.Slot,+e: W.Slot,+o: W.Locals) -> W.Locals:
  match n:
    case 0n: o
    case 1n+j:
      +j = j
      v = Bool.pick(W.Slot,Nat.is_eq(j,0n),p,Bool.pick(W.Slot,Nat.is_eq(j,T.line()),l,Bool.pick(W.Slot,Nat.is_eq(j,T.column()),c,
        Bool.pick(W.Slot,Nat.is_eq(j,T.cursor()),i,Bool.pick(W.Slot,Nat.is_eq(j,T.limit()),e,W.get(o,j))))))
      W.SetAt{j,v,slots(j,p,l,c,i,e,o)}

def Holds(+ls: W.Locals,+j: Nat,+v: W.Slot) -> Type:
  {W.get(ls,j) == v : W.Slot}

def enters(+ls: W.Locals,+q: Nat,+d: Nat,+text: List<&2,Nat>,+rest: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+z: Quiet,+n: Nat,+budget: Nat,+m: Nat,
           hp: Holds(ls,0n,program(q,d,text,rest)),hl: Holds(ls,T.line(),W.Long{l}),hc: Holds(ls,T.column(),W.Long{c}),
           hi: Holds(ls,T.cursor(),W.Long{i}),+he: {W.get(ls,T.limit()) == W.Long{e} : W.Slot}) ->
  {F.path(W.limited_in(loop(),W.Run{ls,W.EmptyStack{},state(z)},m,1n+n,budget)) == steps(1n+n,q,d,text,rest,l,c,i,e,ls,state(z)) : W.Flow}:
  +p = program(q,d,text,rest)
  +want = steps(1n+n,q,d,text,rest,l,c,i,e,ls,state(z))
  +first = W.machine(~W.bounded,T.body(),W.Run{ls,W.EmptyStack{},state(z)},m,1n+n,1n+n,budget)
  +after = W.signed_rounds(W.get(ls,T.limit()),T.body(),ls,state(z),first,m,1n+n)
  %Equal.sym(W.Flow,W.limited_in(W.End{},after,m,1n+n,budget),after,F.end_limit(after,m,budget,1n+n)) :
    {F.path(_) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,T.limit()),W.Long{e},he) :
    {F.path(W.signed_rounds(_,T.body(),ls,state(z),first,m,1n+n)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,T.limit()),W.Long{e},he) :
    {resumed(n,slots(T.kept(),W.get(ls,0n),W.get(ls,T.line()),W.get(ls,T.column()),W.get(ls,T.cursor()),_,ls),state(z),m) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,T.cursor()),W.Long{i},hi) :
    {resumed(n,slots(T.kept(),W.get(ls,0n),W.get(ls,T.line()),W.get(ls,T.column()),_,W.Long{e},ls),state(z),m) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,T.column()),W.Long{c},hc) :
    {resumed(n,slots(T.kept(),W.get(ls,0n),W.get(ls,T.line()),_,W.Long{i},W.Long{e},ls),state(z),m) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,T.line()),W.Long{l},hl) :
    {resumed(n,slots(T.kept(),W.get(ls,0n),_,W.Long{c},W.Long{i},W.Long{e},ls),state(z),m) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,hp) :
    {resumed(n,slots(T.kept(),_,W.Long{l},W.Long{c},W.Long{i},W.Long{e},ls),state(z),m) == want : W.Flow}
  follows(n,q,d,text,rest,l,c,i,e,ls,z,m)

# The quoted loop counts lines and columns as the source does, for each
# range inside the text.
def counted(+ls: W.Locals,+q: Nat,+d: Nat,+text: List<&2,Nat>,+rest: W.Slot,+l: Nat,+c: Nat,+i: Nat,+r: Nat,+x: Nat,+z: Quiet,+budget: Nat,+m: Nat,
            hp: Holds(ls,0n,program(q,d,text,rest)),hl: Holds(ls,T.line(),W.Long{l}),hc: Holds(ls,T.column(),W.Long{c}),
            hi: Holds(ls,T.cursor(),W.Long{i}),+he: {W.get(ls,T.limit()) == W.Long{Nat.add(r,i)} : W.Slot},
            +small: {Bool.not(Z.high(63n,Nat.add(r,i))) == True{} : Bool},+fits: {Nat.is_lt(Nat.add(r,i),1n+S.count(text)) == True{} : Bool}) ->
  {counters(F.path(W.limited_in(loop(),W.Run{ls,W.EmptyStack{},state(z)},m,1n+Nat.add(r,x),budget))) == place(r,text,l,c,i) : W.Stack}:
  +e = Nat.add(r,i)
  +n = Nat.add(r,x)
  %Equal.sym(W.Flow,F.path(W.limited_in(loop(),W.Run{ls,W.EmptyStack{},state(z)},m,1n+n,budget)),
    steps(1n+n,q,d,text,rest,l,c,i,e,ls,state(z)),enters(ls,q,d,text,rest,l,c,i,e,z,n,budget,m,hp,hl,hc,hi,he)) :
    {counters(_) == place(r,text,l,c,i) : W.Stack}
  reaches(r,x,q,d,text,rest,l,c,i,e,ls,state(z),{==},small,fits)
