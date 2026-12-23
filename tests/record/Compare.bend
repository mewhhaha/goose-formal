import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Residue.bend as R
import ./RowBound.bend as H
import ./Threshold.bend as Th
import ./Target.bend as T

def held(+j: Nat,+a: W.Slot,+b: W.Slot,+i: Nat,+n: Nat,+o: W.Locals) -> W.Slot:
  Bool.pick(W.Slot,Nat.is_eq(j,11n),W.Flag{False{}},Bool.pick(W.Slot,Nat.is_eq(j,12n),a,Bool.pick(W.Slot,Nat.is_eq(j,17n),b,Bool.pick(W.Slot,
      Nat.is_eq(j,18n),W.Index{i,n},
    Bool.pick(W.Slot,Nat.is_eq(j,19n),W.Length{n},W.get(o,j))))))

def filled(k: Nat,+a: W.Slot,+b: W.Slot,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  match k:
    case 0n: o
    case 1n+j:
      +j = j
      W.SetAt{j,held(j,a,b,i,n,o),filled(j,a,b,i,n,o)}

def frame(+a: W.Slot,+b: W.Slot,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals: filled(20n,a,b,i,n,o)

# One visit compares byte i of both views. A mismatch clears the result,
# restores the alias list and leaves four enclosing labels.
def scratch(+x: Nat,+a: W.Slot,+b: W.Slot,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Index{i,n},W.SetAt{13n,W.Small{x},frame(a,b,i,n,o)}}

def next(+x: Nat,+a: W.Slot,+b: W.Slot,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{18n,W.Index{1n+i,n},scratch(x,a,b,i,n,o)}

def differs(+x: Nat,+a: W.Slot,+b: W.Slot,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Flag{False{}},scratch(x,a,b,i,n,o)}

def choice(a: Bool,b: Bool,c: Bool,d: Bool,g: Bool,last: W.Flow,no: W.Flow,yes: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,a,last,Bool.pick(W.Flow,b,Bool.pick(W.Flow,c,Bool.pick(W.Flow,d,Bool.pick(W.Flow,g,yes,W.Trap{}),no),W.Trap{}),W.Trap{}))

def same(+xs: List<&2,Nat>,+off: Nat,+ys: List<&2,Nat>,+i: Nat) -> Bool:
  Nat.is_eq(W.byte(xs,Nat.add(off,i)),W.byte(ys,i))

def left(+u: Nat,+off: Nat,+xs: List<&2,Nat>) -> W.Slot: W.Address{u,off,xs}
def right(+q: Nat,+w: Nat,+ys: List<&2,Nat>) -> W.Slot: W.Packed{q,w,ys}

def at(+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  frame(left(u,off,xs),right(q,w,ys),i,n,o)

def on(+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  next(W.byte(xs,Nat.add(off,i)),left(u,off,xs),right(q,w,ys),i,n,o)

def off_by(+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  differs(W.byte(xs,Nat.add(off,i)),left(u,off,xs),right(q,w,ys),i,n,o)

def turn(+k: Nat,+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals,+sp: W.Slot,+top: Nat,
    +row: W.Slot,+m: Nat) ->
  {F.path(W.scheduled(k,T.bytes(),at(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row},m)) ==
   choice(Nat.is_ge(i,n),Nat.is_lt(Nat.add(off,i),S.count(xs)),Nat.is_lt(i,S.count(ys)),same(xs,off,ys,i),Nat.is_lt(i,n),
     W.Jump{1n,at(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row}},
     W.Jump{2n,off_by(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row}},
     W.Jump{0n,on(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row}}) : W.Flow}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

def again(+k: Nat,+f: W.Flow,+m: Nat) -> W.Flow:
  F.path(W.rounds(k,T.bytes(),f,m))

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

def choose(+k: Nat,+a: Bool,+b: Bool,+c: Bool,+d: Bool,+g: Bool,+last: W.Locals,+no: W.Locals,+yes: W.Flow,+st: W.State,+m: Nat) ->
  {again(k,choice(a,b,c,d,g,W.Jump{1n,last,st},W.Jump{2n,no,st},yes),m) ==
   choice(a,b,c,d,g,W.Jump{0n,last,st},W.Jump{1n,no,st},again(k,yes,m)) : W.Flow}:
  match k a b c d g:
    case 0n True{} _ _ _ _: {==}
    case 1n+j True{} _ _ _ _: {==}
    case 0n False{} False{} _ _ _: {==}
    case 1n+j False{} False{} _ _ _: {==}
    case 0n False{} True{} False{} _ _: {==}
    case 1n+j False{} True{} False{} _ _: {==}
    case 0n False{} True{} True{} False{} _: {==}
    case 1n+j False{} True{} True{} False{} _: {==}
    case 0n False{} True{} True{} True{} False{}: {==}
    case 1n+j False{} True{} True{} True{} False{}: {==}
    case _ False{} True{} True{} True{} True{}: {==}

# The meaning of the comparison on its locals. Label zero means the views
# agree. Label one means they differ, and local 7 is false.
def steps(v: Nat,+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals,+st: W.State) -> W.Flow:
  match v:
    case 0n: W.Trap{}
    case 1n+k:
      +k = k
      choice(Nat.is_ge(i,n),Nat.is_lt(Nat.add(off,i),S.count(xs)),Nat.is_lt(i,S.count(ys)),same(xs,off,ys,i),Nat.is_lt(i,n),
        W.Jump{0n,at(u,off,xs,q,w,ys,i,n,o),st},W.Jump{1n,off_by(u,off,xs,q,w,ys,i,n,o),st},
        steps(k,u,off,xs,q,w,ys,1n+i,n,on(u,off,xs,q,w,ys,i,n,o),st))

def resumed(+k: Nat,+ls: W.Locals,+st: W.State,+m: Nat) -> W.Flow:
  again(k,W.scheduled(k,T.bytes(),ls,st,m),m)

def once(+k: Nat,+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals,+sp: W.Slot,+top: Nat,
    +row: W.Slot,+m: Nat) ->
  {resumed(k,at(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row},m) ==
   choice(Nat.is_ge(i,n),Nat.is_lt(Nat.add(off,i),S.count(xs)),Nat.is_lt(i,S.count(ys)),same(xs,off,ys,i),Nat.is_lt(i,n),
     W.Jump{0n,at(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row}},W.Jump{1n,off_by(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row}},
     again(k,W.Jump{0n,on(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row}},m)) : W.Flow}:
  +st : W.State = W.Copying{sp,top,row}
  +ls = at(u,off,xs,q,w,ys,i,n,o)
  +no = off_by(u,off,xs,q,w,ys,i,n,o)
  +x : W.Flow = W.Jump{0n,on(u,off,xs,q,w,ys,i,n,o),st}
  +f = W.scheduled(k,T.bytes(),ls,st,m)
  +a = Nat.is_ge(i,n)
  +b = Nat.is_lt(Nat.add(off,i),S.count(xs))
  +c = Nat.is_lt(i,S.count(ys))
  +d = same(xs,off,ys,i)
  +g = Nat.is_lt(i,n)
  +want = choice(a,b,c,d,g,W.Jump{0n,ls,st},W.Jump{1n,no,st},again(k,x,m))
  %Equal.sym(W.Flow,again(k,f,m),again(k,F.path(f),m),through(k,f,m)) : {_ == want : W.Flow}
  %Equal.sym(W.Flow,F.path(f),choice(a,b,c,d,g,W.Jump{1n,ls,st},W.Jump{2n,no,st},x),turn(k,u,off,xs,q,w,ys,i,n,o,sp,top,row,m)) : {again(k,_,
      m) == want : W.Flow}
  choose(k,a,b,c,d,g,ls,no,x,st,m)

# For every remaining budget the quoted comparison computes exactly steps.
def follows(+k: Nat,+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals,+sp: W.Slot,+top: Nat,
    +row: W.Slot,+m: Nat) ->
  {resumed(k,at(u,off,xs,q,w,ys,i,n,o),W.Copying{sp,top,row},m) == steps(1n+k,u,off,xs,q,w,ys,i,n,o,W.Copying{sp,top,row}) : W.Flow}:
  match k:
    case 0n: once(0n,u,off,xs,q,w,ys,i,n,o,sp,top,row,m)
    case 1n+ +j:
      +st : W.State = W.Copying{sp,top,row}
      +o1 = on(u,off,xs,q,w,ys,i,n,o)
      %follows(j,u,off,xs,q,w,ys,1n+i,n,o1,sp,top,row,m) :
        {resumed(1n+j,at(u,off,xs,q,w,ys,i,n,o),st,m) ==
         choice(Nat.is_ge(i,n),Nat.is_lt(Nat.add(off,i),S.count(xs)),Nat.is_lt(i,S.count(ys)),same(xs,off,ys,i),Nat.is_lt(i,n),
           W.Jump{0n,at(u,off,xs,q,w,ys,i,n,o),st},W.Jump{1n,off_by(u,off,xs,q,w,ys,i,n,o),st},_) : W.Flow}
      once(1n+j,u,off,xs,q,w,ys,i,n,o,sp,top,row,m)

# The source rule: r more bytes of both views agree from byte i.
def agree(r: Nat,+xs: List<&2,Nat>,+off: Nat,+ys: List<&2,Nat>,+i: Nat) -> Bool:
  match r:
    case 0n: True{}
    case 1n+k:
      +k = k
      Bool.pick(Bool,same(xs,off,ys,i),agree(k,xs,off,ys,1n+i),False{})

# The exit label and its locals. A mismatch clears local 7.
def leaves(b: Bool,+ls: W.Locals,+st: W.State) -> W.Flow:
  Bool.pick(W.Flow,b,W.Jump{0n,ls,st},W.Jump{1n,W.SetAt{7n,W.Flag{False{}},ls},st})

def tried(+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  scratch(W.byte(xs,Nat.add(off,i)),left(u,off,xs),right(q,w,ys),i,n,o)

# The locals after r more bytes, up to the first difference.
def final(r: Nat,+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals) -> W.Locals:
  match r:
    case 0n: at(u,off,xs,q,w,ys,i,n,o)
    case 1n+k:
      +k = k
      Bool.pick(W.Locals,same(xs,off,ys,i),final(k,u,off,xs,q,w,ys,1n+i,n,on(u,off,xs,q,w,ys,i,n,o)),tried(u,off,xs,q,w,ys,i,n,o))

def split(+d: Bool,+last: W.Flow,+here: W.Locals,+st: W.State,+y: W.Flow,+v: Bool,+more: W.Locals,
          rest: {y == leaves(v,more,st) : W.Flow}) ->
  {choice(False{},True{},True{},d,True{},last,W.Jump{1n,W.SetAt{7n,W.Flag{False{}},here},st},y) ==
   leaves(Bool.pick(Bool,d,v,False{}),Bool.pick(W.Locals,d,more,here),st) : W.Flow}:
  match d:
    case True{}: rest
    case False{}: {==}

def chosen(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+g: Bool,+last: W.Flow,+here: W.Locals,+st: W.State,+y: W.Flow,+v: Bool,+more: W.Locals,
           go: {a == False{} : Bool},h1: {b == True{} : Bool},h2: {c == True{} : Bool},h3: {g == True{} : Bool},
           rest: {y == leaves(v,more,st) : W.Flow}) ->
  {choice(a,b,c,d,g,last,W.Jump{1n,W.SetAt{7n,W.Flag{False{}},here},st},y) ==
   leaves(Bool.pick(Bool,d,v,False{}),Bool.pick(W.Locals,d,more,here),st) : W.Flow}:
  +no : W.Flow = W.Jump{1n,W.SetAt{7n,W.Flag{False{}},here},st}
  +want = leaves(Bool.pick(Bool,d,v,False{}),Bool.pick(W.Locals,d,more,here),st)
  %Equal.sym(Bool,a,False{},go) : {choice(_,b,c,d,g,last,no,y) == want : W.Flow}
  %Equal.sym(Bool,b,True{},h1) : {choice(False{},_,c,d,g,last,no,y) == want : W.Flow}
  %Equal.sym(Bool,c,True{},h2) : {choice(False{},True{},_,d,g,last,no,y) == want : W.Flow}
  %Equal.sym(Bool,g,True{},h3) : {choice(False{},True{},True{},d,_,last,no,y) == want : W.Flow}
  split(d,last,here,st,y,v,more,rest)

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

def equal(n: Nat) -> {Nat.is_ge(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: equal(k)

def none(x: Nat,less: {Nat.is_lt(x,0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match x:
    case 0n: less
    case 1n+k: less

def shift(+off: Nat,+i: Nat,+n: Nat,+c: Nat,less: {Nat.is_lt(i,n) == True{} : Bool},+fits: {Nat.is_lt(Nat.add(off,n),1n+c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(off,i),c) == True{} : Bool}:
  match off:
    case 0n: R.smaller(i,c,Th.grow(i,n,c,H.less(i,n,less),H.less(n,1n+c,fits)))
    case 1n+ +k:
      match c:
        case 0n: none(Nat.add(k,n),fits)
        case 1n+ +c1: shift(k,i,n,c1,less,fits)

# From byte i with r bytes left, the comparison leaves by the label that
# the source rule selects, with known locals.
def reaches(+r: Nat,+x: Nat,+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals,+st: W.State,
    +sum: {Nat.add(r,i) == n : Nat},
            +fl: {Nat.is_lt(Nat.add(off,n),1n+S.count(xs)) == True{} : Bool},+fr: {Nat.is_lt(n,1n+S.count(ys)) == True{} : Bool}) ->
  {steps(1n+Nat.add(r,x),u,off,xs,q,w,ys,i,n,o,st) == leaves(agree(r,xs,off,ys,i),final(r,u,off,xs,q,w,ys,i,n,o),st) : W.Flow}:
  match r:
    case 0n:
      stop : {Nat.is_ge(i,n) == True{} : Bool} = %sum : {Nat.is_ge(i,_) == True{} : Bool} equal(i)
      %Equal.sym(Bool,Nat.is_ge(i,n),True{},stop) :
        {choice(_,Nat.is_lt(Nat.add(off,i),S.count(xs)),Nat.is_lt(i,S.count(ys)),same(xs,off,ys,i),Nat.is_lt(i,n),
          W.Jump{0n,at(u,off,xs,q,w,ys,i,n,o),st},W.Jump{1n,off_by(u,off,xs,q,w,ys,i,n,o),st},
          steps(x,u,off,xs,q,w,ys,1n+i,n,on(u,off,xs,q,w,ys,i,n,o),st)) == W.Jump{0n,at(u,off,xs,q,w,ys,i,n,o),st} : W.Flow}
      {==}
    case 1n+ +k:
      +inside = before(k,i,n,sum)
      +o1 = on(u,off,xs,q,w,ys,i,n,o)
      moved : {Nat.add(k,1n+i) == n : Nat} = %Equal.sym(Nat,Nat.add(k,1n+i),1n+Nat.add(k,i),A.right_succ(k,i)) : {_ == n : Nat} sum
      +moved = moved
      chosen(Nat.is_ge(i,n),Nat.is_lt(Nat.add(off,i),S.count(xs)),Nat.is_lt(i,S.count(ys)),same(xs,off,ys,i),Nat.is_lt(i,n),
        W.Jump{0n,at(u,off,xs,q,w,ys,i,n,o),st},tried(u,off,xs,q,w,ys,i,n,o),st,
        steps(1n+Nat.add(k,x),u,off,xs,q,w,ys,1n+i,n,o1,st),agree(k,xs,off,ys,1n+i),final(k,u,off,xs,q,w,ys,1n+i,n,o1),
        opposite(i,n,inside),shift(off,i,n,S.count(xs),inside,fl),shift(0n,i,n,S.count(ys),inside,fr),inside,
        reaches(k,x,u,off,xs,q,w,ys,1n+i,n,o1,st,moved,fl,fr))

# The comparison writes only locals 7, 13, 14 and 18.
def list(+ls: W.Locals,ks: List<&2,Nat>) -> List<&2,W.Slot>:
  match ks:
    case Nil{}: Nil{}
    case k <> rest: W.get(ls,k) <> list(ls,rest)

def kept(+ls: W.Locals) -> List<&2,W.Slot>:
  list(ls,[0n,1n,2n,3n,4n,5n,6n,8n,9n,10n,11n,15n,16n])

def keeps_by(+d: Bool,+x: W.Locals,+y: W.Locals,+v: List<&2,W.Slot>,
             left: {kept(x) == v : List<&2,W.Slot>},right: {kept(y) == v : List<&2,W.Slot>}) ->
  {kept(Bool.pick(W.Locals,d,x,y)) == v : List<&2,W.Slot>}:
  match d:
    case True{}: left
    case False{}: right

def keeps(+r: Nat,+u: Nat,+off: Nat,+xs: List<&2,Nat>,+q: Nat,+w: Nat,+ys: List<&2,Nat>,+i: Nat,+n: Nat,+o: W.Locals) -> {kept(final(r,u,off,xs,q,w,
    ys,i,n,o)) == kept(at(u,off,xs,q,w,ys,i,n,o)) : List<&2,W.Slot>}:
  match r:
    case 0n: {==}
    case 1n+ +k:
      keeps_by(same(xs,off,ys,i),final(k,u,off,xs,q,w,ys,1n+i,n,on(u,off,xs,q,w,ys,i,n,o)),tried(u,off,xs,q,w,ys,i,n,o),kept(at(u,off,xs,q,w,ys,i,n,
          o)),
        keeps(k,u,off,xs,q,w,ys,1n+i,n,on(u,off,xs,q,w,ys,i,n,o)),{==})
