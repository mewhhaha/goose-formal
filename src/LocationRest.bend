import Base
import ./Arithmetic.bend as Add
import ./Bits.bend as B
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationLine.bend as Li
import ./LocationLoop.bend as Lo
import ./LocationSign.bend as N
import ./LocationTrip.bend as Q
import ./SelectedFlow.bend as F
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The result for a line and a column, or for a loop that failed.
def shown(+xs: List<&2,Nat>,+ys: List<&2,Nat>,v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Pair{S.Word{+l},S.Word{+c}}}: S.Good{S.Buffer{xs,Li.tailed(ys,l,c)}}
    case _: S.Fault{}

def opposite(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def not(+b: Bool,no: {True{} == Bool.not(b) : Bool},yes: A.Truth(b)) -> Empty:
  match b:
    case True{}: %no : A.Truth(_) Unit{}
    case False{}: yes

# Both sides of the loop take the same branch.
def decided(-go: W.Flow -> S.Value,-see: S.Value -> S.Value,+a: Bool,+b: Bool,+g: Bool,+h: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+end: S.Value,+u: S.Value,+v: S.Value,
            bad: {go(W.Trap{}) == see(S.Fault{}) : S.Value},side: {b == Bool.not(g) : Bool},done: {go(last) == see(end) : S.Value},
            left: {go(x) == see(u) : S.Value},right: {go(y) == see(v) : S.Value}) ->
  {go(Lo.choice(a,b,g,h,last,x,y)) == see(Q.pick(a,g,h,end,u,v)) : S.Value}:
  match a b g h:
    case True{} _ _ _: done
    case False{} True{} False{} _: bad
    case False{} False{} False{} _: bad
    case False{} True{} True{} _: Empty.absurd({go(W.Trap{}) == see(Q.pick(False{},True{},h,end,u,v)) : S.Value},not(True{},side,Unit{}))
    case False{} False{} True{} True{}: right
    case False{} False{} True{} False{}: left

def quiet(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals) -> Lo.Quiet:
  Lo.Written{W.Saved{},xs,ys,S.count(ys),S.count(ys),cap,64n,mem}

def resume(+m: Nat,+limit: Nat,f: W.Flow) -> S.Value:
  L.from(C.after(242n,L.line()),W.leave(f),m,limit)

# A bound as a test result, which can be used more than once.
def Fits(+k: Nat,+x: Nat) -> Data: {Nat.is_lt(x,Z.weight(k)) == True{} : Bool}

def bounded(+k: Nat,+x: Nat,fit: Fits(k,x)) -> Z.Below(x,Z.weight(k)):
  R.below(x,Z.weight(k),%Equal.sym(Bool,Nat.is_lt(x,Z.weight(k)),True{},fit) : A.Truth(_)
    Unit{})

def summed(+k: Nat,+a: Nat,+b: Nat) -> Fits(k,S.sum(k,a,b)):
  %Equal.sym(Nat,S.sum(k,a,b),Nat.mod(Nat.add(a,b),Z.weight(k)),Add.addition(k,a,b)) : {Nat.is_lt(_,Z.weight(k)) == True{} : Bool}
  R.smaller(Nat.mod(Nat.add(a,b),Z.weight(k)),Z.weight(k),R.fits(Z.mask(k),Nat.add(a,b)))

def one(+k: Nat) -> Fits(1n+k,1n):
  {==}

# The loop and everything after it, for any number of visits.
def looped(n: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,
           +ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+z: Nat,
           +rounds: {Nat.add(limit,11n) == Nat.add(20n,z) : Nat},+low: Fits(64n,l),+high: Fits(64n,c),+out: O.Holds(o,2n,O.out(ptr,xs,cap)),
           +frame: O.Holds(o,3n,W.Frame{0n}),+room: Li.Free(ys,cap,44n)) ->
  {resume(m,limit,Lo.steps(n,q,d,hd,text,r,l,c,i,e,o,Lo.state(quiet(xs,ys,cap,mem)))) == shown(xs,ys,Q.trip(n,63n,text,l,c,i,e)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +st = Lo.state(quiet(xs,ys,cap,mem))
      +after = S.sum(64n,i,1n)
      +o1 = Lo.other(q,d,hd,text,r,l,c,i,e,o)
      +o2 = Lo.newline(q,d,hd,text,r,l,c,i,e,o)
      decided(f => resume(m,limit,f),v => shown(xs,ys,v),Lo.ended(i,e),Lo.beyond(text,i),Lo.within(text,i),Lo.breaks(text,i),
        W.Jump{0n,Lo.frame(Lo.program(q,d,hd,text,r),l,c,i,e,o),st},
        Lo.steps(k,q,d,hd,text,r,l,S.sum(64n,c,1n),after,e,o1,st),Lo.steps(k,q,d,hd,text,r,S.sum(64n,l,1n),1n,after,e,o2,st),
        S.Good{S.Pair{S.Word{l},S.Word{c}}},Q.trip(k,63n,text,l,S.sum(64n,c,1n),after,e),Q.trip(k,63n,text,S.sum(64n,l,1n),1n,after,e),
        {==},opposite(Nat.cmp(i,S.count(text))),
        Li.numbers(l,c,Lo.frame(Lo.program(q,d,hd,text,r),l,c,i,e,o),ptr,xs,ys,cap,mem,m,limit,z,rounds,(bounded(64n,l,low),bounded(64n,c,high)),out,frame,{==},{==},room),
        looped(k,q,d,hd,text,r,l,S.sum(64n,c,1n),after,e,o1,ptr,xs,ys,cap,mem,m,limit,z,rounds,low,summed(64n,c,1n),out,frame,room),
        looped(k,q,d,hd,text,r,S.sum(64n,l,1n),1n,after,e,o2,ptr,xs,ys,cap,mem,m,limit,z,rounds,summed(64n,l,1n),one(63n),out,frame,room))

# A flow and its chosen path continue in the same way.
def followed(+tail: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) -> {L.from(tail,f,m,limit) == L.from(tail,F.path(f),m,limit) : S.Value}:
  +a = L.part(tail,f,m,limit)
  +b = L.part(tail,F.path(f),m,limit)
  %Equal.sym(S.Value,L.ending(a,m,limit),L.ending(F.path(a),m,limit),L.chosen(a,m,limit)) : {_ == L.ending(b,m,limit) : S.Value}
  %Equal.sym(S.Value,L.ending(b,m,limit),L.ending(F.path(b),m,limit),L.chosen(b,m,limit)) : {L.ending(F.path(a),m,limit) == _ : S.Value}
  %F.through_limit(tail,f,m,L.budget(),limit) : {L.ending(F.path(a),m,limit) == L.ending(_,m,limit) : S.Value}
  {==}

def left(+tail: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+limit: Nat,ok: {F.path(f) == g : W.Flow}) ->
  {L.from(tail,W.leave(f),m,limit) == L.from(tail,W.leave(g),m,limit) : S.Value}:
  %Equal.sym(S.Value,L.from(tail,W.leave(f),m,limit),L.from(tail,F.path(W.leave(f)),m,limit),followed(tail,W.leave(f),m,limit)) :
    {_ == L.from(tail,W.leave(g),m,limit) : S.Value}
  %Equal.sym(S.Value,L.from(tail,W.leave(g),m,limit),L.from(tail,F.path(W.leave(g)),m,limit),followed(tail,W.leave(g),m,limit)) :
    {L.from(tail,F.path(W.leave(f)),m,limit) == _ : S.Value}
  %F.leave(f,g,ok) : {L.from(tail,F.path(W.leave(f)),m,limit) == L.from(tail,_,m,limit) : S.Value}
  {==}

def block(+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat) ->
  {L.from(C.after(241n,L.line()),O.running(ls,st),m,limit) == resume(m,limit,L.part(Lo.loop(),O.running(ls,st),m,limit)) : S.Value}:
  {==}

# The loop, both numbers and the end, from any locals that hold the values
# the loop reads.
def visited(+n: Nat,+ls: W.Locals,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,
            +ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+z: Nat,
            rounds: {Nat.add(1n+n,11n) == Nat.add(20n,z) : Nat},low: Fits(64n,l),high: Fits(64n,c),
            hp: O.Holds(ls,0n,Lo.program(q,d,hd,text,r)),hl: O.Holds(ls,12n,W.Long{l}),hc: O.Holds(ls,13n,W.Long{c}),
            hi: O.Holds(ls,14n,W.Long{i}),he: O.Holds(ls,15n,W.Long{e}),
            out: O.Holds(ls,2n,O.out(ptr,xs,cap)),frame: O.Holds(ls,3n,W.Frame{0n}),room: Li.Free(ys,cap,44n)) ->
  {L.from(C.after(241n,L.line()),O.running(ls,O.state(xs,ys,cap,mem)),m,1n+n) == shown(xs,ys,Q.trip(1n+n,63n,text,l,c,i,e)) : S.Value}:
  +z0 = quiet(xs,ys,cap,mem)
  +f = L.part(Lo.loop(),O.running(ls,Lo.state(z0)),m,1n+n)
  +g = Lo.steps(1n+n,q,d,hd,text,r,l,c,i,e,ls,Lo.state(z0))
  +want = shown(xs,ys,Q.trip(1n+n,63n,text,l,c,i,e))
  Equal.trans(S.Value,L.from(C.after(241n,L.line()),O.running(ls,Lo.state(z0)),m,1n+n),resume(m,1n+n,f),want,block(ls,Lo.state(z0),m,1n+n),
    Equal.trans(S.Value,resume(m,1n+n,f),resume(m,1n+n,g),want,
      left(C.after(242n,L.line()),f,g,m,1n+n,Lo.enters(ls,q,d,hd,text,r,l,c,i,e,z0,n,L.budget(),m,hp,hl,hc,hi,he)),
      looped(1n+n,q,d,hd,text,r,l,c,i,e,ls,ptr,xs,ys,cap,mem,m,1n+n,z,rounds,low,high,out,frame,room)))

# The two rows that hold the start of the text and the token's position.
def source_row(+at: Nat,+a: Nat,+b: Nat,+s: Nat) -> W.Slot:
  W.Record{at,0n,W.RowData{65n,W.Cell{0n,W.Long{a},W.Cell{8n,W.Long{b},W.Cell{16n,W.Long{s},W.Unknown{}}}}}}

def token_row(+at: Nat,+p: Nat,+k: Nat) -> W.Slot:
  W.Record{at,0n,W.RowData{32n,W.Cell{8n,W.Full32{p},W.Cell{28n,W.Half{k},W.Unknown{}}}}}

def counted(+ls: W.Locals,+s: Nat,+p: Nat) -> W.Locals:
  W.SetAt{15n,W.Long{B.extend(31n,32n,p)},W.SetAt{14n,W.Long{s},W.SetAt{13n,W.Long{1n},W.SetAt{12n,W.Long{1n},ls}}}}

def prepares(+ls: W.Locals,+at: Nat,+a: Nat,+b: Nat,+s: Nat,+to: Nat,+p: Nat,+k: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
             token: O.Holds(ls,4n,token_row(to,p,k)),row: O.Holds(ls,5n,source_row(at,a,b,s))) ->
  {F.path(L.part(J.emit(J.prefix(L.piece(214n,27n)),W.End{}),O.running(ls,O.state(xs,ys,cap,mem)),m,limit)) ==
   O.running(counted(ls,s,p),O.state(xs,ys,cap,mem)) : W.Flow}:
  +st = O.state(xs,ys,cap,mem)
  +want = O.running(counted(ls,s,p),st)
  +l2 : W.Locals = W.SetAt{13n,W.Long{1n},W.SetAt{12n,W.Long{1n},ls}}
  %Equal.sym(W.Slot,W.get(ls,5n),source_row(at,a,b,s),row) :
    {F.path(L.part(J.emit(J.prefix(L.piece(219n,22n)),W.End{}),W.push(_,l2,W.EmptyStack{},st),m,limit)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,4n),token_row(to,p,k),token) :
    {F.path(L.part(J.emit(J.prefix(L.piece(230n,11n)),W.End{}),W.push(_,W.SetAt{14n,W.Long{s},l2},W.EmptyStack{},st),m,limit)) == want : W.Flow}
  {==}
