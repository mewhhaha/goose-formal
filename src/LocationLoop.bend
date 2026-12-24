import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Target.bend as T

# The loop over a signed range, wherever it stands in the quoted body.
def first(x: W.Code, y: W.Code) -> W.Code:
  match x:
    case W.End{}: y
    case found: found

def ranged(c: W.Code) -> W.Code:
  match c:
    case W.Step{W.Get{14n},W.Step{W.Get{15n},W.Step{W.GeS64{},rest}}}: W.Step{W.Get{14n},W.Step{W.Get{15n},W.Step{W.GeS64{},rest}}}
    case _: W.End{}

def search(c: W.Code) -> W.Code:
  match c:
    case W.Step{i,t}: search(t)
    case W.Call{i,a,b,t}: search(t)
    case W.Block{+b,t}: first(search(b),search(t))
    case W.Loop{+b,t}: first(ranged(b),search(t))
    case W.If32{a,b,t}: search(t)
    case W.If64{a,b,t}: search(t)
    case W.IfElse{a,b,t}: search(t)
    case W.IfVoid{a,t}: search(t)
    case W.End{}: W.End{}

def body() -> W.Code: search(T.code())

# The program record with its text. Later fields are arbitrary.
def program(+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+rest: W.Slot) -> W.Slot:
  W.Record{q,0n,W.Cell{0n,W.Header{hd,W.Packed{d,S.count(text),text}},rest}}

# The locals at the loop header. All but five come from arbitrary older
# locals, so the statement below holds again after an iteration.
def held(+j: Nat,+p: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Slot:
  Bool.pick(W.Slot,Nat.is_eq(j,0n),p,Bool.pick(W.Slot,Nat.is_eq(j,12n),W.Long{l},
    Bool.pick(W.Slot,Nat.is_eq(j,13n),W.Long{c},Bool.pick(W.Slot,Nat.is_eq(j,14n),W.Long{i},
      Bool.pick(W.Slot,Nat.is_eq(j,15n),W.Long{e},W.get(o,j))))))

def filled(n: Nat,+p: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  match n:
    case 0n: o
    case 1n+j:
      +j = j
      W.SetAt{j,held(j,p,l,c,i,e,o),filled(j,p,l,c,i,e,o)}

def frame(+p: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  filled(17n,p,l,c,i,e,o)

def seen(+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  +view : W.Slot = W.Packed{d,S.count(text),text}
  W.SetAt{17n,view,W.SetAt{4n,W.Header{hd,view},W.SetAt{16n,W.Long{i},frame(program(q,d,hd,text,r),l,c,i,e,o)}}}

# The two ways to reach the header again.
def newline(+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Long{S.sum(64n,i,1n)},W.SetAt{13n,W.Long{1n},W.SetAt{12n,W.Long{S.sum(64n,l,1n)},seen(q,d,hd,text,r,l,c,i,e,o)}}}

def other(+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Long{S.sum(64n,i,1n)},W.SetAt{13n,W.Long{S.sum(64n,c,1n)},seen(q,d,hd,text,r,l,c,i,e,o)}}

# The loop leaves these states unchanged. The buffer lies apart from the
# records, so their text can be read whatever has been written.
type Quiet is Data:
  Written{sp: W.Slot,old: List<&2,Nat>,more: List<&2,Nat>,len: Nat,cursor: Nat,spare: Nat,top: Nat,mem: W.Locals}

def state(z: Quiet) -> W.State:
  match z:
    case Written{sp,old,more,len,cursor,spare,top,mem}: W.Writing{sp,old,more,len,cursor,spare,W.Area{top,mem,W.Apart{}}}

def choice(a: Bool,b: Bool,c: Bool,d: Bool,last: W.Flow,no: W.Flow,yes: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,a,last,Bool.pick(W.Flow,b,W.Trap{},Bool.pick(W.Flow,c,Bool.pick(W.Flow,Bool.not(d),no,yes),W.Trap{})))

def ended(+i: Nat,+e: Nat) -> Bool: Cmp.is_ge(Z.compare(i,e))
def beyond(+text: List<&2,Nat>,+i: Nat) -> Bool: Nat.is_ge(i,S.count(text))
def within(+text: List<&2,Nat>,+i: Nat) -> Bool: Nat.is_lt(i,S.count(text))
def breaks(+text: List<&2,Nat>,+i: Nat) -> Bool: Nat.is_eq(W.byte(text,i),10n)

def turn(+k: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+z: Quiet,+m: Nat) ->
  {F.path(W.scheduled(k,body(),frame(program(q,d,hd,text,r),l,c,i,e,o),state(z),m)) ==
   choice(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),W.Jump{1n,frame(program(q,d,hd,text,r),l,c,i,e,o),state(z)},
     W.Jump{0n,other(q,d,hd,text,r,l,c,i,e,o),state(z)},W.Jump{0n,newline(q,d,hd,text,r,l,c,i,e,o),state(z)}) : W.Flow}:
  match k z:
    case 0n Written{sp,old,more,0n,cursor,spare,top,mem}: {==}
    case 0n Written{sp,old,more,1n+len,cursor,spare,top,mem}: {==}
    case 1n+j Written{sp,old,more,0n,cursor,spare,top,mem}: {==}
    case 1n+j Written{sp,old,more,1n+len,cursor,spare,top,mem}: {==}

def again(+k: Nat,+f: W.Flow,+m: Nat) -> W.Flow:
  F.path(W.rounds(k,body(),f,m))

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
def steps(n: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+st: W.State) -> W.Flow:
  match n:
    case 0n: W.Trap{}
    case 1n+k:
      +k = k
      +after = S.sum(64n,i,1n)
      choice(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),W.Jump{0n,frame(program(q,d,hd,text,r),l,c,i,e,o),st},
        steps(k,q,d,hd,text,r,l,S.sum(64n,c,1n),after,e,other(q,d,hd,text,r,l,c,i,e,o),st),
        steps(k,q,d,hd,text,r,S.sum(64n,l,1n),1n,after,e,newline(q,d,hd,text,r,l,c,i,e,o),st))

def resumed(+k: Nat,+ls: W.Locals,+st: W.State,+m: Nat) -> W.Flow:
  again(k,W.scheduled(k,body(),ls,st,m),m)

def once(+k: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+z: Quiet,+m: Nat) ->
  {resumed(k,frame(program(q,d,hd,text,r),l,c,i,e,o),state(z),m) ==
   choice(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),W.Jump{0n,frame(program(q,d,hd,text,r),l,c,i,e,o),state(z)},
     again(k,W.Jump{0n,other(q,d,hd,text,r,l,c,i,e,o),state(z)},m),
     again(k,W.Jump{0n,newline(q,d,hd,text,r,l,c,i,e,o),state(z)},m)) : W.Flow}:
  +ls = frame(program(q,d,hd,text,r),l,c,i,e,o)
  +f = W.scheduled(k,body(),ls,state(z),m)
  +x : W.Flow = W.Jump{0n,other(q,d,hd,text,r,l,c,i,e,o),state(z)}
  +y : W.Flow = W.Jump{0n,newline(q,d,hd,text,r,l,c,i,e,o),state(z)}
  +a = ended(i,e)
  +b = beyond(text,i)
  +g = within(text,i)
  +h = breaks(text,i)
  +want = choice(a,b,g,h,W.Jump{0n,ls,state(z)},again(k,x,m),again(k,y,m))
  %Equal.sym(W.Flow,again(k,f,m),again(k,F.path(f),m),through(k,f,m)) : {_ == want : W.Flow}
  %Equal.sym(W.Flow,F.path(f),choice(a,b,g,h,W.Jump{1n,ls,state(z)},x,y),turn(k,q,d,hd,text,r,l,c,i,e,o,z,m)) : {again(k,_,m) == want : W.Flow}
  choose(k,a,b,g,h,ls,x,y,state(z),m)

def both(+f: Bool,+b: Bool,+g: Bool,+h: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+u: W.Flow,+v: W.Flow,
         left: {x == u : W.Flow},right: {y == v : W.Flow}) -> {choice(f,b,g,h,last,x,y) == choice(f,b,g,h,last,u,v) : W.Flow}:
  %left : {choice(f,b,g,h,last,x,y) == choice(f,b,g,h,last,_,v) : W.Flow}
  %right : {choice(f,b,g,h,last,x,y) == choice(f,b,g,h,last,x,_) : W.Flow}
  {==}

# For every remaining budget the quoted loop computes exactly steps.
def follows(+k: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+z: Quiet,+m: Nat) ->
  {resumed(k,frame(program(q,d,hd,text,r),l,c,i,e,o),state(z),m) == steps(1n+k,q,d,hd,text,r,l,c,i,e,o,state(z)) : W.Flow}:
  match k:
    case 0n: once(0n,q,d,hd,text,r,l,c,i,e,o,z,m)
    case 1n+ +j:
      +o1 = other(q,d,hd,text,r,l,c,i,e,o)
      +o2 = newline(q,d,hd,text,r,l,c,i,e,o)
      +after = S.sum(64n,i,1n)
      +want = steps(2n+j,q,d,hd,text,r,l,c,i,e,o,state(z))
      +x = again(1n+j,W.Jump{0n,o1,state(z)},m)
      +y = again(1n+j,W.Jump{0n,o2,state(z)},m)
      +last : W.Flow = W.Jump{0n,frame(program(q,d,hd,text,r),l,c,i,e,o),state(z)}
      %Equal.sym(W.Flow,resumed(1n+j,frame(program(q,d,hd,text,r),l,c,i,e,o),state(z),m),
        choice(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),last,x,y),once(1n+j,q,d,hd,text,r,l,c,i,e,o,z,m)) : {_ == want : W.Flow}
      both(ended(i,e),beyond(text,i),within(text,i),breaks(text,i),last,x,y,
        steps(1n+j,q,d,hd,text,r,l,S.sum(64n,c,1n),after,e,o1,state(z)),
        steps(1n+j,q,d,hd,text,r,S.sum(64n,l,1n),1n,after,e,o2,state(z)),
        follows(j,q,d,hd,text,r,l,S.sum(64n,c,1n),after,e,o1,z,m),
        follows(j,q,d,hd,text,r,S.sum(64n,l,1n),1n,after,e,o2,z,m))

def loop() -> W.Code:
  W.Loop{body(),W.End{}}

# Enter with any locals that hold the program, both counters, the cursor
# and the limit. The first header visit refreshes all kept locals.
def slots(n: Nat,+p: W.Slot,+l: W.Slot,+c: W.Slot,+i: W.Slot,+e: W.Slot,+o: W.Locals) -> W.Locals:
  match n:
    case 0n: o
    case 1n+j:
      +j = j
      v = Bool.pick(W.Slot,Nat.is_eq(j,0n),p,Bool.pick(W.Slot,Nat.is_eq(j,12n),l,Bool.pick(W.Slot,Nat.is_eq(j,13n),c,
        Bool.pick(W.Slot,Nat.is_eq(j,14n),i,Bool.pick(W.Slot,Nat.is_eq(j,15n),e,W.get(o,j))))))
      W.SetAt{j,v,slots(j,p,l,c,i,e,o)}

def Holds(+ls: W.Locals,+j: Nat,+v: W.Slot) -> Type:
  {W.get(ls,j) == v : W.Slot}

def enters(+ls: W.Locals,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+rest: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+z: Quiet,+n: Nat,+budget: Nat,+m: Nat,
           hp: Holds(ls,0n,program(q,d,hd,text,rest)),hl: Holds(ls,12n,W.Long{l}),hc: Holds(ls,13n,W.Long{c}),
           hi: Holds(ls,14n,W.Long{i}),+he: {W.get(ls,15n) == W.Long{e} : W.Slot}) ->
  {F.path(W.limited_in(loop(),W.Run{ls,W.EmptyStack{},state(z)},m,1n+n,budget)) == steps(1n+n,q,d,hd,text,rest,l,c,i,e,ls,state(z)) : W.Flow}:
  +p = program(q,d,hd,text,rest)
  +want = steps(1n+n,q,d,hd,text,rest,l,c,i,e,ls,state(z))
  +first = W.machine(~W.bounded,body(),W.Run{ls,W.EmptyStack{},state(z)},m,1n+n,1n+n,budget)
  +after = W.signed_rounds(W.get(ls,15n),body(),ls,state(z),first,m,1n+n)
  %Equal.sym(W.Flow,W.limited_in(W.End{},after,m,1n+n,budget),after,F.end_limit(after,m,budget,1n+n)) :
    {F.path(_) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{e},he) :
    {F.path(W.signed_rounds(_,body(),ls,state(z),first,m,1n+n)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{e},he) :
    {resumed(n,slots(17n,W.get(ls,0n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n),_,ls),state(z),m) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,14n),W.Long{i},hi) :
    {resumed(n,slots(17n,W.get(ls,0n),W.get(ls,12n),W.get(ls,13n),_,W.Long{e},ls),state(z),m) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,13n),W.Long{c},hc) :
    {resumed(n,slots(17n,W.get(ls,0n),W.get(ls,12n),_,W.Long{i},W.Long{e},ls),state(z),m) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{l},hl) :
    {resumed(n,slots(17n,W.get(ls,0n),_,W.Long{c},W.Long{i},W.Long{e},ls),state(z),m) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,hp) :
    {resumed(n,slots(17n,_,W.Long{l},W.Long{c},W.Long{i},W.Long{e},ls),state(z),m) == want : W.Flow}
  follows(n,q,d,hd,text,rest,l,c,i,e,ls,z,m)

