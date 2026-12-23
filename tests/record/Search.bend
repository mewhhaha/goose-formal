import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Bounds.bend as A
import ./RowRange.bend as D
import ./Target.bend as T
import ./LineCount.bend as L
import ./Compare.bend as C
import ./Visit.bend as V

# W.rounds_by with a budget for the loop inside each visit. A copy here
# keeps a specialized version out of the audited interpreter.
def visits(+fuel: Nat,f: W.Flow,+m: Nat) -> W.Flow:
  match fuel f:
    case k W.Fork{b,yes,no}:
      +k : Nat = k
      W.Fork{b,visits(k,yes,m),visits(k,no,m)}
    case 0n W.Jump{0n,ls,st}: W.Trap{}
    case 1n+n W.Jump{0n,ls,st}:
      +n = n
      visits(n,V.step(n,T.visit(),W.resume_locals(T.visit(),ls),st,m),m)
    case _ W.Jump{1n+d,ls,st}: W.Jump{d,ls,st}
    case _ other: other

def again(+k: Nat,+f: W.Flow,+m: Nat) -> W.Flow:
  F.path(visits(k,f,m))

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

# Each argument, the row base, the cursor and the limit.
def slots(+ls: W.Locals) -> List<&2,W.Slot>: C.list(ls,[0n,1n,2n,3n,4n,5n,6n,8n,9n,10n,15n,16n])

def args(+s: V.Site,+i: Nat) -> List<&2,W.Slot>:
  slots(V.frame(s,i,W.BaseLocals{}))

def filled(+vs: List<&2,W.Slot>,+ls: W.Locals) -> W.Locals:
  W.SetAt{16n,V.item(11n,vs),W.SetAt{15n,V.item(10n,vs),W.SetAt{14n,W.get(ls,14n),W.SetAt{13n,W.get(ls,13n),W.SetAt{12n,W.get(ls,12n),W.SetAt{11n,
      W.get(ls,11n),W.SetAt{10n,V.item(9n,vs),W.SetAt{9n,V.item(8n,vs),W.SetAt{8n,V.item(7n,vs),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,V.item(6n,vs),
      W.SetAt{5n,V.item(5n,vs),W.SetAt{4n,V.item(4n,vs),W.SetAt{3n,V.item(3n,vs),W.SetAt{2n,V.item(2n,vs),W.SetAt{1n,V.item(1n,vs),W.SetAt{0n,
      V.item(0n,vs),ls}}}}}}}}}}}}}}}}}

def refreshed(+s: V.Site,+i: Nat,+ls: W.Locals,held: {slots(ls) == args(s,i) : List<&2,W.Slot>}) ->
  {W.prefix(17n,ls) == V.frame(s,i,ls) : W.Locals}:
  %Equal.sym(List<&2,W.Slot>,slots(ls),args(s,i),held) : {filled(_,ls) == V.frame(s,i,ls) : W.Locals}
  {==}

# One visit with the inner comparison replaced by the source rule.
def outcome(+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot) -> W.Flow:
  V.pick(Nat.is_ge(i,S.rows(V.rows(s))),Nat.is_lt(i,S.rows(V.rows(s))),Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,
      1n),V.start(s)),Bool.or(W.greater(V.off(V.rows(s),i),V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),
      Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),
    W.Jump{1n,V.frame(s,i,o),V.copying(row)},W.Jump{0n,V.moved(i,V.copied(s,i,o)),V.copying(V.copy(V.rows(s),i))},W.Jump{0n,V.moved(i,W.SetAt{7n,
        W.Flag{False{}},V.cut(s,i,o)}),V.copying(V.copy(V.rows(s),i))},
    V.verdict(V.agrees(s,i,o),i,V.ended(s,i,o),V.copying(V.copy(V.rows(s),i))))

def replaced(+z: Bool,+h: Bool,+s: Bool,+b: Bool,+t: Bool,+f: Bool,+l: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+u: W.Flow,+v: W.Flow,+fv: Bool,
    +lv: Bool,
             ok: {Bool.pick(W.Flow,f,Bool.pick(W.Flow,l,u,y),W.Trap{}) == Bool.pick(W.Flow,f,Bool.pick(W.Flow,l,v,y),W.Trap{}) : W.Flow}) ->
  {V.pick(z,h,s,b,t,f,l,last,x,y,u) == V.pick(z,h,s,b,t,f,l,last,x,y,v) : W.Flow}:
  %ok : {V.pick(z,h,s,b,t,f,l,last,x,y,u) == Bool.pick(W.Flow,z,last,Bool.pick(W.Flow,h,Bool.pick(W.Flow,s,Bool.pick(W.Flow,b,Bool.pick(W.Flow,t,
      W.Trap{},_),x),x),W.Trap{})) : W.Flow}
  {==}

def looked(+f: Bool,+l: Bool,+s: V.Site,+i: Nat,+o: W.Locals,+m: Nat,+y: W.Flow,
           ef: {Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))) == f : Bool},el: {Nat.is_eq(V.size(V.rows(s),i),
               S.count(V.message(s))) == l : Bool}) ->
  {Bool.pick(W.Flow,f,Bool.pick(W.Flow,l,V.after(V.compared(V.bytes_at(s),V.messages(s),V.message_at(s),V.message(s),V.rows(s),i,V.begun(s,i,o),m),
      m),y),W.Trap{}) ==
   Bool.pick(W.Flow,f,Bool.pick(W.Flow,l,V.verdict(V.agrees(s,i,o),i,V.ended(s,i,o),V.copying(V.copy(V.rows(s),i))),y),W.Trap{}) : W.Flow}:
  match f l:
    case True{} True{}: V.looked(s,i,o,m,ef,el)
    case True{} False{}: {==}
    case False{} _: {==}

def visited(+n: Nat,+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+m: Nat) ->
  {F.path(V.step(n,T.visit(),V.frame(s,i,o),V.copying(row),m)) == outcome(s,i,o,row) : W.Flow}:
  %Equal.sym(W.Flow,F.path(V.step(n,T.visit(),V.frame(s,i,o),V.copying(row),m)),V.outcome(s,i,o,row,m),V.turn(n,s,i,o,row,m)) : {_ == outcome(s,i,o,
      row) : W.Flow}
  +f = Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s)))
  +l = Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s)))
  replaced(Nat.is_ge(i,S.rows(V.rows(s))),Nat.is_lt(i,S.rows(V.rows(s))),Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,
      1n),V.start(s)),Bool.or(W.greater(V.off(V.rows(s),i),V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),
      Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),
    W.Jump{1n,V.frame(s,i,o),V.copying(row)},W.Jump{0n,V.moved(i,V.copied(s,i,o)),V.copying(V.copy(V.rows(s),i))},W.Jump{0n,V.moved(i,W.SetAt{7n,
        W.Flag{False{}},V.cut(s,i,o)}),V.copying(V.copy(V.rows(s),i))},
    V.after(V.compared(V.bytes_at(s),V.messages(s),V.message_at(s),V.message(s),V.rows(s),i,V.begun(s,i,o),m),m),V.verdict(V.agrees(s,i,o),i,
        V.ended(s,i,o),V.copying(V.copy(V.rows(s),i))),f,l,
    looked(f,l,s,i,o,m,W.Jump{0n,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.cut(s,i,o)}),V.copying(V.copy(V.rows(s),i))},{==},{==}))

# Entering a visit with the arguments in place, by any older locals.
def entered(+n: Nat,+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+m: Nat,held: {slots(o) == args(s,i) : List<&2,W.Slot>}) ->
  {again(1n+n,W.Jump{0n,o,V.copying(row)},m) == again(n,outcome(s,i,o,row),m) : W.Flow}:
  +want = again(n,outcome(s,i,o,row),m)
  %Equal.sym(W.Locals,W.prefix(17n,o),V.frame(s,i,o),refreshed(s,i,o,held)) : {again(n,V.step(n,T.visit(),_,V.copying(row),m),m) == want : W.Flow}
  +f = V.step(n,T.visit(),V.frame(s,i,o),V.copying(row),m)
  %Equal.sym(W.Flow,again(n,f,m),again(n,F.path(f),m),through(n,f,m)) : {_ == want : W.Flow}
  %Equal.sym(W.Flow,F.path(f),outcome(s,i,o,row),visited(n,s,i,o,row,m)) : {again(n,_,m) == want : W.Flow}
  {==}

def ends(+n: Nat,+ls: W.Locals,+st: W.State,+d: Nat,+m: Nat) -> {again(n,W.Jump{1n+d,ls,st},m) == W.Jump{d,ls,st} : W.Flow}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def stuck(+n: Nat,+m: Nat) -> {again(n,W.Trap{},m) == W.Trap{} : W.Flow}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def next(+b: Bool,+hit: W.Locals,+st: W.State,z: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,b,W.Jump{1n,hit,st},z)

# The three ways to go on, after the remaining visits.
def choose(+n: Nat,+s: Bool,+b: Bool,+t: Bool,+f: Bool,+l: Bool,+g: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+hit: W.Locals,+st: W.State,+z: W.Flow,
    +m: Nat) ->
  {again(n,V.pick(False{},True{},s,b,t,f,l,last,x,y,Bool.pick(W.Flow,g,W.Jump{2n,hit,st},z)),m) ==
   V.pick(False{},True{},s,b,t,f,l,last,again(n,x,m),again(n,y,m),next(g,hit,st,again(n,z,m))) : W.Flow}:
  match s b t f l g:
    case False{} _ _ _ _ _: {==}
    case True{} False{} _ _ _ _: {==}
    case True{} True{} True{} _ _ _: stuck(n,m)
    case True{} True{} False{} False{} _ _: stuck(n,m)
    case True{} True{} False{} True{} False{} _: {==}
    case True{} True{} False{} True{} True{} True{}: ends(n,hit,st,1n,m)
    case True{} True{} False{} True{} True{} False{}: {==}

# The search over r more rows, by the source rule. Label one means that an
# equal diagnostic exists, label zero that there is none.
def searched(r: Nat,+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot) -> W.Flow:
  match r:
    case 0n: W.Jump{0n,V.frame(s,i,o),V.copying(row)}
    case 1n+k0:
      +k0 = k0
      V.pick(False{},True{},Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),
          Bool.or(W.greater(V.off(V.rows(s),i),V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),
          Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),
          W.Trap{},
        searched(k0,s,1n+i,V.moved(i,V.copied(s,i,o)),V.copy(V.rows(s),i)),searched(k0,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.cut(s,i,o)}),
            V.copy(V.rows(s),i)),
        next(V.agrees(s,i,o),W.SetAt{7n,W.Flag{True{}},V.ended(s,i,o)},V.copying(V.copy(V.rows(s),i)),searched(k0,s,1n+i,V.moved(i,W.SetAt{7n,
            W.Flag{False{}},V.ended(s,i,o)}),V.copy(V.rows(s),i))))

def joined(+s: Bool,+b: Bool,+t: Bool,+f: Bool,+l: Bool,+g: Bool,+last: W.Flow,+last2: W.Flow,+x: W.Flow,+y: W.Flow,+z: W.Flow,+u: W.Flow,
    +v: W.Flow,+w: W.Flow,+hit: W.Locals,+st: W.State,
           h1: {x == u : W.Flow},h2: {y == v : W.Flow},h3: {z == w : W.Flow}) ->
  {V.pick(False{},True{},s,b,t,f,l,last,x,y,next(g,hit,st,z)) == V.pick(False{},True{},s,b,t,f,l,last2,u,v,next(g,hit,st,w)) : W.Flow}:
  %h1 : {V.pick(False{},True{},s,b,t,f,l,last,x,y,next(g,hit,st,z)) == V.pick(False{},True{},s,b,t,f,l,last2,_,v,next(g,hit,st,w)) : W.Flow}
  %h2 : {V.pick(False{},True{},s,b,t,f,l,last,x,y,next(g,hit,st,z)) == V.pick(False{},True{},s,b,t,f,l,last2,x,_,next(g,hit,st,w)) : W.Flow}
  %h3 : {V.pick(False{},True{},s,b,t,f,l,last,x,y,next(g,hit,st,z)) == V.pick(False{},True{},s,b,t,f,l,last2,x,y,next(g,hit,st,_)) : W.Flow}
  {==}

def stays(+s: V.Site,+i: Nat,+o: W.Locals,one: {S.sum(64n,i,1n) == 1n+i : Nat}) ->
  {slots(V.moved(i,W.SetAt{7n,W.Flag{False{}},V.ended(s,i,o)})) == args(s,1n+i) : List<&2,W.Slot>}:
  +ls = V.ended(s,i,o)
  %one : {slots(V.moved(i,W.SetAt{7n,W.Flag{False{}},ls})) == slots(V.frame(s,_,W.BaseLocals{})) : List<&2,W.Slot>}
  +vs = C.kept(ls)
  +want = slots(V.frame(s,S.sum(64n,i,1n),W.BaseLocals{}))
  %Equal.sym(List<&2,W.Slot>,C.kept(ls),C.kept(V.begun(s,i,o)),V.keeps(s,i,o)) :
    {[V.item(0n,_),V.item(1n,_),V.item(2n,_),V.item(3n,_),V.item(4n,_),V.item(5n,_),V.item(6n,_),V.item(7n,_),V.item(8n,_),V.item(9n,_),
        W.Long{S.sum(64n,i,1n)},V.item(12n,_)] == want : List<&2,W.Slot>}
  {==}

# From row i with r rows left, the visits compute exactly the search.
def scans(+r: Nat,+x: Nat,+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+m: Nat,+sum: {Nat.add(r,i) == S.rows(V.rows(s)) : Nat},
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(s)))) == True{} : Bool},held: {slots(o) == args(s,i) : List<&2,W.Slot>}) ->
  {again(1n+Nat.add(r,x),W.Jump{0n,o,V.copying(row)},m) == searched(r,s,i,o,row) : W.Flow}:
  match r:
    case 0n:
      %Equal.sym(W.Flow,again(1n+x,W.Jump{0n,o,V.copying(row)},m),again(x,outcome(s,i,o,row),m),entered(x,s,i,o,row,m,held)) : {_ == searched(0n,s,
          i,o,row) : W.Flow}
      stop : {Nat.is_ge(i,S.rows(V.rows(s))) == True{} : Bool} = %sum : {Nat.is_ge(i,_) == True{} : Bool} C.equal(i)
      %Equal.sym(Bool,Nat.is_ge(i,S.rows(V.rows(s))),True{},stop) :
        {again(x,V.pick(_,Nat.is_lt(i,S.rows(V.rows(s))),Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),
            Bool.or(W.greater(V.off(V.rows(s),i),V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),
            Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),
          W.Jump{1n,V.frame(s,i,o),V.copying(row)},W.Jump{0n,V.moved(i,V.copied(s,i,o)),V.copying(V.copy(V.rows(s),i))},W.Jump{0n,V.moved(i,
              W.SetAt{7n,W.Flag{False{}},V.cut(s,i,o)}),V.copying(V.copy(V.rows(s),i))},
          V.verdict(V.agrees(s,i,o),i,V.ended(s,i,o),V.copying(V.copy(V.rows(s),i)))),m) == searched(0n,s,i,o,row) : W.Flow}
      ends(x,V.frame(s,i,o),V.copying(row),0n,m)
    case 1n+ +j:
      +n : Nat = 1n+Nat.add(j,x)
      +c = S.rows(V.rows(s))
      +inside = C.before(j,i,c,sum)
      +one = D.incremented(i,L.after(i,c,Z.weight(63n),inside,L.positive(c,small)))
      moved : {Nat.add(j,1n+i) == c : Nat} = %Equal.sym(Nat,Nat.add(j,1n+i),1n+Nat.add(j,i),A.right_succ(j,i)) : {_ == c : Nat} sum
      +moved = moved
      +want = searched(1n+j,s,i,o,row)
      %Equal.sym(W.Flow,again(1n+n,W.Jump{0n,o,V.copying(row)},m),again(n,outcome(s,i,o,row),m),entered(n,s,i,o,row,m,held)) : {_ == want : W.Flow}
      +last : W.Flow = W.Jump{1n,V.frame(s,i,o),V.copying(row)}
      +fx : W.Flow = W.Jump{0n,V.moved(i,V.copied(s,i,o)),V.copying(V.copy(V.rows(s),i))}
      +fy : W.Flow = W.Jump{0n,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.cut(s,i,o)}),V.copying(V.copy(V.rows(s),i))}
      +fz : W.Flow = W.Jump{0n,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.ended(s,i,o)}),V.copying(V.copy(V.rows(s),i))}
      %Equal.sym(Bool,Nat.is_ge(i,c),False{},C.opposite(i,c,inside)) :
        {again(n,V.pick(_,Nat.is_lt(i,S.rows(V.rows(s))),Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),
            Bool.or(W.greater(V.off(V.rows(s),i),V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),
            Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),
            last,fx,fy,V.verdict(V.agrees(s,i,o),i,V.ended(s,i,o),V.copying(V.copy(V.rows(s),i)))),m) == want : W.Flow}
      %Equal.sym(Bool,Nat.is_lt(i,c),True{},inside) :
        {again(n,V.pick(False{},_,Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),
            Bool.or(W.greater(V.off(V.rows(s),i),V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),
            Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),
            last,fx,fy,V.verdict(V.agrees(s,i,o),i,V.ended(s,i,o),V.copying(V.copy(V.rows(s),i)))),m) == want : W.Flow}
      %Equal.sym(W.Flow,again(n,V.pick(False{},True{},Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),
          Bool.or(W.greater(V.off(V.rows(s),i),V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),
          Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),
          last,fx,fy,Bool.pick(W.Flow,V.agrees(s,i,o),W.Jump{2n,W.SetAt{7n,W.Flag{True{}},V.ended(s,i,o)},V.copying(V.copy(V.rows(s),i))},fz)),m),
        V.pick(False{},True{},Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),
            Bool.or(W.greater(V.off(V.rows(s),i),V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),
            Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),
            last,again(n,fx,m),again(n,fy,m),next(V.agrees(s,i,o),W.SetAt{7n,W.Flag{True{}},V.ended(s,i,o)},V.copying(V.copy(V.rows(s),i)),again(n,
            fz,m))),
        choose(n,Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),Bool.or(W.greater(V.off(V.rows(s),i),
            V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),
            S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),V.agrees(s,i,o),last,fx,fy,W.SetAt{7n,W.Flag{True{}},
            V.ended(s,i,o)},V.copying(V.copy(V.rows(s),i)),fz,m)) : {_ == want : W.Flow}
      joined(Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),Bool.or(W.greater(V.off(V.rows(s),i),
          V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),
          S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),V.agrees(s,i,o),last,W.Trap{},again(n,fx,m),again(n,fy,m),
          again(n,fz,m),
        searched(j,s,1n+i,V.moved(i,V.copied(s,i,o)),V.copy(V.rows(s),i)),searched(j,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.cut(s,i,o)}),
            V.copy(V.rows(s),i)),searched(j,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.ended(s,i,o)}),V.copy(V.rows(s),i)),W.SetAt{7n,
            W.Flag{True{}},V.ended(s,i,o)},V.copying(V.copy(V.rows(s),i)),
        scans(j,x,s,1n+i,V.moved(i,V.copied(s,i,o)),V.copy(V.rows(s),i),m,moved,small,%one : {slots(V.moved(i,V.copied(s,i,o))) == slots(V.frame(s,
            _,W.BaseLocals{})) : List<&2,W.Slot>} {==}),
        scans(j,x,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.cut(s,i,o)}),V.copy(V.rows(s),i),m,moved,small,%one : {slots(V.moved(i,W.SetAt{7n,
            W.Flag{False{}},V.cut(s,i,o)})) == slots(V.frame(s,_,W.BaseLocals{})) : List<&2,W.Slot>} {==}),
        scans(j,x,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.ended(s,i,o)}),V.copy(V.rows(s),i),m,moved,small,stays(s,i,o,one)))
