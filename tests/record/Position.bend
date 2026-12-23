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
import ./Arithmetic.bend as Ar
import ./Target.bend as T
import ./LineCount.bend as L
import ./Compare.bend as C
import ./Visit.bend as V
import ./Write.bend as O

# The locals after r more bytes of the line loop.
def final(r: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+rest: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) -> W.Locals:
  match r:
    case 0n: L.frame(L.program(q,d,text,rest),l,c,i,e,o)
    case 1n+k:
      +k = k
      Bool.pick(W.Locals,Bool.not(L.breaks(text,i)),
        final(k,q,d,text,rest,l,S.sum(64n,c,1n),1n+i,e,L.other(q,d,text,rest,l,c,i,e,o)),
        final(k,q,d,text,rest,S.sum(64n,l,1n),1n,1n+i,e,L.newline(q,d,text,rest,l,c,i,e,o)))

def split(+h: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+u: W.Locals,+v: W.Locals,+st: W.State,
          left: {x == W.Jump{0n,u,st} : W.Flow},right: {y == W.Jump{0n,v,st} : W.Flow}) ->
  {L.choice(False{},False{},True{},h,last,x,y) == W.Jump{0n,Bool.pick(W.Locals,Bool.not(h),u,v),st} : W.Flow}:
  match h:
    case True{}: right
    case False{}: left

def chosen(+a: Bool,+b: Bool,+g: Bool,+h: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+u: W.Locals,+v: W.Locals,+st: W.State,
           go: {a == False{} : Bool},safe: {b == False{} : Bool},valid: {g == True{} : Bool},
           left: {x == W.Jump{0n,u,st} : W.Flow},right: {y == W.Jump{0n,v,st} : W.Flow}) ->
  {L.choice(a,b,g,h,last,x,y) == W.Jump{0n,Bool.pick(W.Locals,Bool.not(h),u,v),st} : W.Flow}:
  +want : W.Flow = W.Jump{0n,Bool.pick(W.Locals,Bool.not(h),u,v),st}
  %Equal.sym(Bool,a,False{},go) : {L.choice(_,b,g,h,last,x,y) == want : W.Flow}
  %Equal.sym(Bool,b,False{},safe) : {L.choice(False{},_,g,h,last,x,y) == want : W.Flow}
  %Equal.sym(Bool,g,True{},valid) : {L.choice(False{},False{},_,h,last,x,y) == want : W.Flow}
  split(h,last,x,y,u,v,st,left,right)

# With enough budget the loop ends in exactly these locals.
def ends(+r: Nat,+x: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+rest: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,+st: W.State,
         +sum: {Nat.add(r,i) == e : Nat},+small: {Bool.not(Z.high(63n,e)) == True{} : Bool},+fits: {Nat.is_lt(e,
             1n+S.count(text)) == True{} : Bool}) ->
  {L.steps(1n+Nat.add(r,x),q,d,text,rest,l,c,i,e,o,st) == W.Jump{0n,final(r,q,d,text,rest,l,c,i,e,o),st} : W.Flow}:
  match r:
    case 0n:
      +last : W.Flow = W.Jump{0n,L.frame(L.program(q,d,text,rest),l,c,i,e,o),st}
      +on = L.steps(x,q,d,text,rest,l,S.sum(64n,c,1n),S.sum(64n,i,1n),e,L.other(q,d,text,rest,l,c,i,e,o),st)
      +nl = L.steps(x,q,d,text,rest,S.sum(64n,l,1n),1n,S.sum(64n,i,1n),e,L.newline(q,d,text,rest,l,c,i,e,o),st)
      +low : {Bool.not(Z.high(63n,i)) == True{} : Bool} = %Equal.sym(Nat,i,e,sum) : {Bool.not(Z.high(63n,_)) == True{} : Bool} small
      stop : {L.ended(i,e) == True{} : Bool} = %sum : {L.ended(i,_) == True{} : Bool}
        %Equal.sym(Bool,L.ended(i,i),Nat.is_ge(i,i),L.signed(i,i,L.positive(i,low),L.positive(i,low))) : {_ == True{} : Bool} L.equal(i)
      %Equal.sym(Bool,L.ended(i,e),True{},stop) :
        {L.choice(_,L.beyond(text,i),L.within(text,i),L.breaks(text,i),last,on,nl) == last : W.Flow}
      {==}
    case 1n+ +k:
      +next = S.sum(64n,i,1n)
      +o1 = L.other(q,d,text,rest,l,c,i,e,o)
      +o2 = L.newline(q,d,text,rest,l,c,i,e,o)
      +n : Nat = 1n+Nat.add(k,x)
      +inside = L.before(k,i,e,sum)
      +end : Nat = 1n+S.count(text)
      +valid = R.smaller(i,S.count(text),Th.grow(i,e,S.count(text),H.less(i,e,inside),H.less(e,end,fits)))
      +one = D.incremented(i,L.after(i,e,Z.weight(63n),inside,L.positive(e,small)))
      moved : {Nat.add(k,1n+i) == e : Nat} = %Equal.sym(Nat,Nat.add(k,1n+i),1n+Nat.add(k,i),A.right_succ(k,i)) : {_ == e : Nat} sum
      +moved = moved
      +u = final(k,q,d,text,rest,l,S.sum(64n,c,1n),1n+i,e,o1)
      +v = final(k,q,d,text,rest,S.sum(64n,l,1n),1n,1n+i,e,o2)
      go : {L.ended(i,e) == False{} : Bool} = %Equal.sym(Bool,L.ended(i,e),Nat.is_ge(i,e),L.signed(i,e,L.under(i,e,Z.weight(63n),inside,
          L.positive(e,small)),L.positive(e,small))) :
        {_ == False{} : Bool} L.opposite(i,e,inside)
      chosen(L.ended(i,e),L.beyond(text,i),L.within(text,i),L.breaks(text,i),W.Jump{0n,L.frame(L.program(q,d,text,rest),l,c,i,e,o),st},
        L.steps(n,q,d,text,rest,l,S.sum(64n,c,1n),next,e,o1,st),L.steps(n,q,d,text,rest,S.sum(64n,l,1n),1n,next,e,o2,st),u,v,st,
        go,L.opposite(i,S.count(text),valid),valid,
        %Equal.sym(Nat,next,1n+i,one) : {L.steps(n,q,d,text,rest,l,S.sum(64n,c,1n),_,e,o1,st) == W.Jump{0n,u,st} : W.Flow}
          ends(k,x,q,d,text,rest,l,S.sum(64n,c,1n),1n+i,e,o1,st,moved,small,fits),
        %Equal.sym(Nat,next,1n+i,one) : {L.steps(n,q,d,text,rest,S.sum(64n,l,1n),1n,_,e,o2,st) == W.Jump{0n,v,st} : W.Flow}
          ends(k,x,q,d,text,rest,S.sum(64n,l,1n),1n,1n+i,e,o2,st,moved,small,fits))

# The loop leaves the program and every argument alone.
def kept(+ls: W.Locals) -> List<&2,W.Slot>: C.list(ls,[0n,1n,2n,3n,4n,5n,6n,8n])

def keeps_by(+b: Bool,+x: W.Locals,+y: W.Locals,+v: List<&2,W.Slot>,
             left: {kept(x) == v : List<&2,W.Slot>},right: {kept(y) == v : List<&2,W.Slot>}) ->
  {kept(Bool.pick(W.Locals,b,x,y)) == v : List<&2,W.Slot>}:
  match b:
    case True{}: left
    case False{}: right

def keeps(+r: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+rest: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) ->
  {kept(final(r,q,d,text,rest,l,c,i,e,o)) == kept(L.frame(L.program(q,d,text,rest),l,c,i,e,o)) : List<&2,W.Slot>}:
  match r:
    case 0n: {==}
    case 1n+ +k:
      keeps_by(Bool.not(L.breaks(text,i)),final(k,q,d,text,rest,l,S.sum(64n,c,1n),1n+i,e,L.other(q,d,text,rest,l,c,i,e,o)),
        final(k,q,d,text,rest,S.sum(64n,l,1n),1n,1n+i,e,L.newline(q,d,text,rest,l,c,i,e,o)),kept(L.frame(L.program(q,d,text,rest),l,c,i,e,o)),
        keeps(k,q,d,text,rest,l,S.sum(64n,c,1n),1n+i,e,L.other(q,d,text,rest,l,c,i,e,o)),
        keeps(k,q,d,text,rest,S.sum(64n,l,1n),1n,1n+i,e,L.newline(q,d,text,rest,l,c,i,e,o)))

# Line and column at the exit follow the source rule.
def pair(+ls: W.Locals) -> List<&2,W.Slot>: C.list(ls,[14n,15n])

def count(r: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat) -> List<&2,Nat>:
  match r:
    case 0n: [l,c]
    case 1n+k:
      +k = k
      Bool.pick(List<&2,Nat>,Bool.not(L.breaks(text,i)),count(k,text,l,S.sum(64n,c,1n),1n+i),count(k,text,S.sum(64n,l,1n),1n,1n+i))

def longs(xs: List<&2,Nat>) -> List<&2,W.Slot>:
  match xs:
    case Nil{}: Nil{}
    case x <> rest: W.Long{x} <> longs(rest)

def counts_by(+b: Bool,+x: W.Locals,+y: W.Locals,+u: List<&2,Nat>,+v: List<&2,Nat>,
              left: {pair(x) == longs(u) : List<&2,W.Slot>},right: {pair(y) == longs(v) : List<&2,W.Slot>}) ->
  {pair(Bool.pick(W.Locals,b,x,y)) == longs(Bool.pick(List<&2,Nat>,b,u,v)) : List<&2,W.Slot>}:
  match b:
    case True{}: left
    case False{}: right

def counts(+r: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+rest: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals) ->
  {pair(final(r,q,d,text,rest,l,c,i,e,o)) == longs(count(r,text,l,c,i)) : List<&2,W.Slot>}:
  match r:
    case 0n: {==}
    case 1n+ +k:
      counts_by(Bool.not(L.breaks(text,i)),final(k,q,d,text,rest,l,S.sum(64n,c,1n),1n+i,e,L.other(q,d,text,rest,l,c,i,e,o)),
        final(k,q,d,text,rest,S.sum(64n,l,1n),1n,1n+i,e,L.newline(q,d,text,rest,l,c,i,e,o)),
        count(k,text,l,S.sum(64n,c,1n),1n+i),count(k,text,S.sum(64n,l,1n),1n,1n+i),
        counts(k,q,d,text,rest,l,S.sum(64n,c,1n),1n+i,e,L.other(q,d,text,rest,l,c,i,e,o)),
        counts(k,q,d,text,rest,S.sum(64n,l,1n),1n,1n+i,e,L.newline(q,d,text,rest,l,c,i,e,o)))

def unplaced(+s: V.Site,+i: Nat,+o: W.Locals) -> W.Locals: W.SetAt{15n,W.Long{1n},W.SetAt{14n,W.Long{1n},V.frame(s,i,o)}}
def tested(+s: V.Site,+i: Nat,+o: W.Locals) -> W.Locals: W.SetAt{7n,W.Header{V.files_at(s),W.Rows{V.files_data(s),65n,W.Column{0n,0n,W.Word{},
    W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},V.more(s)}}},V.sources(s)}},unplaced(s,i,o)}
def begun(+s: V.Site,+i: Nat,+o: W.Locals) -> W.Locals:
  W.SetAt{17n,W.Long{V.start(s)},W.SetAt{16n,W.Long{S.cell(S.row_at(V.sources(s),V.source(s)),2n)},W.SetAt{17n,W.Long{V.source(s)},W.SetAt{16n,
      W.Rows{V.files_data(s),65n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},V.more(s)}}},V.sources(s)},
    W.SetAt{7n,W.Header{V.files_at(s),W.Rows{V.files_data(s),65n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},
        V.more(s)}}},V.sources(s)}},tested(s,i,o)}}}}}

def ready(+ls: W.Locals,+row: W.Slot) -> W.Flow: W.Run{ls,W.EmptyStack{},V.copying(row)}

def out(f: W.Flow,+n: Nat,+m: Nat) -> W.Flow:
  F.path(W.leave(W.limited_in(W.End{},W.leave(W.limited_in(W.End{},f,m,1n+n,128n)),m,1n+n,128n)))

def counted(+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+n: Nat,+m: Nat) -> W.Flow:
  +ls = L.frame(L.program(V.owner(s),V.text_at(s),V.text(s),W.Cell{4n,W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),
      V.messages(s)}},V.rest(s)}),1n,1n,S.cell(S.row_at(V.sources(s),V.source(s)),2n),V.start(s),begun(s,i,o))
  W.rounds(n,T.body(),W.scheduled(n,T.body(),ls,V.copying(row),m),m)

def placed(+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+n: Nat,+m: Nat) ->
  {F.path(W.limited_in(T.place(),ready(V.frame(s,i,o),row),m,1n+n,128n)) ==
   Bool.pick(W.Flow,Cmp.is_ge(Z.compare(V.source(s),0n)),Bool.pick(W.Flow,Bool.not(Cmp.is_lt(Z.compare(V.source(s),S.rows(V.sources(s))))),
       ready(tested(s,i,o),row),
     Bool.pick(W.Flow,Nat.is_lt(V.source(s),S.rows(V.sources(s))),out(counted(s,i,o,row,n,m),n,m),W.Trap{})),ready(unplaced(s,i,o),row)) : W.Flow}:
  {==}

def leaves(+x: W.Flow,+ls: W.Locals,+st: W.State,+n: Nat,+m: Nat,ok: {F.path(x) == W.Jump{0n,ls,st} : W.Flow}) ->
  {out(x,n,m) == W.Run{ls,W.EmptyStack{},st} : W.Flow}:
  +want : W.Flow = W.Run{ls,W.EmptyStack{},st}
  +y : W.Flow = W.Jump{0n,ls,st}
  +g = W.leave(W.limited_in(W.End{},x,m,1n+n,128n))
  %Equal.sym(W.Flow,W.limited_in(W.End{},g,m,1n+n,128n),g,F.end_limit(g,m,128n,1n+n)) : {F.path(W.leave(_)) == want : W.Flow}
  %Equal.sym(W.Flow,W.limited_in(W.End{},x,m,1n+n,128n),x,F.end_limit(x,m,128n,1n+n)) : {F.path(W.leave(W.leave(_))) == want : W.Flow}
  V.leave_by(W.leave(x),W.leave(y),V.leave_by(x,y,ok))

def inside(+srcs: List<&2,List<&2,Nat>>,+src: Nat) -> Bool: Bool.and(Cmp.is_ge(Z.compare(src,0n)),Cmp.is_lt(Z.compare(src,S.rows(srcs))))

# A position inside a known source lies in its part of the text.
def fits(+text: List<&2,Nat>,+from: Nat,+start: Nat) -> Bool:
  Bool.and(Nat.is_le(from,start),Bool.and(Nat.is_le(start,S.count(text)),Bool.not(Z.high(63n,start))))

def valid(+text: List<&2,Nat>,+srcs: List<&2,List<&2,Nat>>,+src: Nat,+start: Nat) -> Bool:
  Bool.pick(Bool,inside(srcs,src),fits(text,S.cell(S.row_at(srcs,src),2n),start),True{})

def place(+b: Bool,+text: List<&2,Nat>,+srcs: List<&2,List<&2,Nat>>,+src: Nat,+start: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,b,count(Nat.sub(start,S.cell(S.row_at(srcs,src),2n)),text,1n,1n,S.cell(S.row_at(srcs,src),2n)),[1n,1n])

def position(+text: List<&2,Nat>,+srcs: List<&2,List<&2,Nat>>,+src: Nat,+start: Nat) -> List<&2,Nat>:
  place(inside(srcs,src),text,srcs,src,start)

def first(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def second(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case _ True{}: {==}
    case True{} False{}: ok
    case False{} False{}: ok

def spot(low: Bool,high: Bool,+s: V.Site,+i: Nat,+o: W.Locals) -> W.Locals:
  Bool.pick(W.Locals,low,Bool.pick(W.Locals,high,final(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),V.owner(s),V.text_at(s),
      V.text(s),W.Cell{4n,W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),V.messages(s)}},V.rest(s)},1n,1n,
      S.cell(S.row_at(V.sources(s),V.source(s)),2n),V.start(s),begun(s,i,o)),tested(s,i,o)),unplaced(s,i,o))

def impossible(-A: Type,bad: {False{} == True{} : Bool}) -> A:
  %bad : Bool.pick(Type,_,A,Unit) Unit{}

def natural(+s: Bool,+t: Bool,+i: Nat,+n: Nat,
            low: {Cmp.is_ge(Z.order(s,False{},i,0n)) == True{} : Bool},
            high: {Cmp.is_lt(Z.order(s,t,i,n)) == True{} : Bool}) ->
  {Nat.is_lt(i,n) == True{} : Bool}:
  match s t:
    case True{} _: impossible({Nat.is_lt(i,n) == True{} : Bool},low)
    case False{} True{}: impossible({Nat.is_lt(i,n) == True{} : Bool},high)
    case False{} False{}: high

def Lands(+low: Bool,+high: Bool,+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+n: Nat,+m: Nat) -> Type:
  {Bool.pick(W.Flow,low,Bool.pick(W.Flow,Bool.not(high),ready(tested(s,i,o),row),
     Bool.pick(W.Flow,Nat.is_lt(V.source(s),S.rows(V.sources(s))),out(counted(s,i,o,row,n,m),n,m),W.Trap{})),ready(unplaced(s,i,o),row)) ==
   ready(spot(low,high,s,i,o),row) : W.Flow}

def looped(+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+x: Nat,+m: Nat,+ok: {fits(V.text(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n),
    V.start(s)) == True{} : Bool}) ->
  {F.path(counted(s,i,o,row,Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),m)) == W.Jump{0n,final(Nat.sub(V.start(s),
      S.cell(S.row_at(V.sources(s),V.source(s)),2n)),V.owner(s),V.text_at(s),V.text(s),W.Cell{4n,W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),
      S.count(V.messages(s)),V.messages(s)}},V.rest(s)},1n,1n,S.cell(S.row_at(V.sources(s),V.source(s)),2n),V.start(s),begun(s,i,o)),
      V.copying(row)} : W.Flow}:
  +from = S.cell(S.row_at(V.sources(s),V.source(s)),2n)
  +r = Nat.sub(V.start(s),from)
  +n = Nat.add(r,x)
  +rs : W.Slot = W.Cell{4n,W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),V.messages(s)}},V.rest(s)}
  +st = V.copying(row)
  +want : W.Flow = W.Jump{0n,final(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),V.owner(s),V.text_at(s),V.text(s),W.Cell{4n,
      W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),V.messages(s)}},V.rest(s)},1n,1n,S.cell(S.row_at(V.sources(s),
      V.source(s)),2n),V.start(s),begun(s,i,o)),st}
  +ls = L.frame(L.program(V.owner(s),V.text_at(s),V.text(s),rs),1n,1n,from,V.start(s),begun(s,i,o))
  +upper = second(Nat.is_le(from,V.start(s)),Bool.and(Nat.is_le(V.start(s),S.count(V.text(s))),Bool.not(Z.high(63n,V.start(s)))),ok)
  +upper = upper
  %Equal.sym(W.Flow,L.resumed(n,ls,st,m),L.steps(1n+n,V.owner(s),V.text_at(s),V.text(s),rs,1n,1n,from,V.start(s),begun(s,i,o),st),
    L.follows(n,V.owner(s),V.text_at(s),V.text(s),rs,1n,1n,from,V.start(s),begun(s,i,o),L.Framed{W.Saved{},128n,row},m)) : {_ == want : W.Flow}
  ends(r,x,V.owner(s),V.text_at(s),V.text(s),rs,1n,1n,from,V.start(s),begun(s,i,o),st,
    Ar.restore(V.start(s),from,H.less(from,1n+V.start(s),V.within(from,V.start(s),first(Nat.is_le(from,V.start(s)),Bool.and(Nat.is_le(V.start(s),
        S.count(V.text(s))),Bool.not(Z.high(63n,V.start(s)))),ok)))),
    second(Nat.is_le(V.start(s),S.count(V.text(s))),Bool.not(Z.high(63n,V.start(s))),upper),
    V.within(V.start(s),S.count(V.text(s)),first(Nat.is_le(V.start(s),S.count(V.text(s))),Bool.not(Z.high(63n,V.start(s))),upper)))

def lands(+low: Bool,+high: Bool,+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+x: Nat,+m: Nat,
          el: {Cmp.is_ge(Z.compare(V.source(s),0n)) == low : Bool},eh: {Cmp.is_lt(Z.compare(V.source(s),S.rows(V.sources(s)))) == high : Bool},
          ok: {Bool.pick(Bool,Bool.and(low,high),fits(V.text(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n),V.start(s)),
              True{}) == True{} : Bool}) ->
  Lands(low,high,s,i,o,row,Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),m):
  match low high:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +n = Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x)
      +want = ready(final(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),V.owner(s),V.text_at(s),V.text(s),W.Cell{4n,
          W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),V.messages(s)}},V.rest(s)},1n,1n,S.cell(S.row_at(V.sources(s),
          V.source(s)),2n),V.start(s),begun(s,i,o)),row)
      %Equal.sym(Bool,Nat.is_lt(V.source(s),S.rows(V.sources(s))),True{},natural(Z.high(63n,V.source(s)),Z.high(63n,S.rows(V.sources(s))),
          V.source(s),S.rows(V.sources(s)),el,eh)) :
        {Bool.pick(W.Flow,_,out(counted(s,i,o,row,n,m),n,m),W.Trap{}) == want : W.Flow}
      leaves(counted(s,i,o,row,n,m),final(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),V.owner(s),V.text_at(s),V.text(s),
          W.Cell{4n,W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),V.messages(s)}},V.rest(s)},1n,1n,
          S.cell(S.row_at(V.sources(s),V.source(s)),2n),V.start(s),begun(s,i,o)),V.copying(row),n,m,looped(s,i,o,row,x,m,ok))

def two(+b: Bool,+u: List<&2,Nat>,+v: List<&2,Nat>,
        left: {u == [S.cell(u,0n),S.cell(u,1n)] : List<&2,Nat>},right: {v == [S.cell(v,0n),S.cell(v,1n)] : List<&2,Nat>}) ->
  {Bool.pick(List<&2,Nat>,b,u,v) == [S.cell(Bool.pick(List<&2,Nat>,b,u,v),0n),S.cell(Bool.pick(List<&2,Nat>,b,u,v),1n)] : List<&2,Nat>}:
  match b:
    case True{}: left
    case False{}: right

def shape(+r: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat) ->
  {count(r,text,l,c,i) == [S.cell(count(r,text,l,c,i),0n),S.cell(count(r,text,l,c,i),1n)] : List<&2,Nat>}:
  match r:
    case 0n: {==}
    case 1n+ +k:
      two(Bool.not(L.breaks(text,i)),count(k,text,l,S.sum(64n,c,1n),1n+i),count(k,text,S.sum(64n,l,1n),1n,1n+i),
        shape(k,text,l,S.sum(64n,c,1n),1n+i),shape(k,text,S.sum(64n,l,1n),1n,1n+i))

def pieces(+u: List<&2,W.Slot>,+v: List<&2,W.Slot>) -> List<&2,W.Slot>:
  [V.item(0n,u),V.item(1n,u),V.item(2n,u),V.item(3n,u),V.item(4n,u),V.item(5n,u),V.item(6n,u),V.item(7n,u),V.item(0n,v),V.item(1n,v)]

# After either way through the block, the locals hold the arguments and the
# position that the source computes.
def holds(+low: Bool,+high: Bool,+s: V.Site,+i: Nat,+o: W.Locals) ->
  {O.list(spot(low,high,s,i,o)) ==
   O.values(V.program(s),V.table(s),V.source(s),V.start(s),V.end(s),V.argument(s),V.severity(s),
     S.cell(place(Bool.and(low,high),V.text(s),V.sources(s),V.source(s),V.start(s)),0n),S.cell(place(Bool.and(low,high),V.text(s),V.sources(s),
         V.source(s),V.start(s)),1n)) : List<&2,W.Slot>}:
  match low high:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +from = S.cell(S.row_at(V.sources(s),V.source(s)),2n)
      +r = Nat.sub(V.start(s),from)
      +rs : W.Slot = W.Cell{4n,W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),V.messages(s)}},V.rest(s)}
      +o1 = begun(s,i,o)
      +ls = final(r,V.owner(s),V.text_at(s),V.text(s),rs,1n,1n,from,V.start(s),o1)
      +pp = count(r,V.text(s),1n,1n,from)
      +want = O.values(V.program(s),V.table(s),V.source(s),V.start(s),V.end(s),V.argument(s),V.severity(s),S.cell(pp,0n),S.cell(pp,1n))
      %Equal.sym(List<&2,W.Slot>,kept(ls),kept(L.frame(L.program(V.owner(s),V.text_at(s),V.text(s),rs),1n,1n,from,V.start(s),o1)),keeps(r,
          V.owner(s),V.text_at(s),V.text(s),rs,1n,1n,from,V.start(s),o1)) :
        {pieces(_,pair(ls)) == want : List<&2,W.Slot>}
      %Equal.sym(List<&2,W.Slot>,pair(ls),longs(pp),counts(r,V.owner(s),V.text_at(s),V.text(s),rs,1n,1n,from,V.start(s),o1)) :
        {pieces(kept(L.frame(L.program(V.owner(s),V.text_at(s),V.text(s),rs),1n,1n,from,V.start(s),o1)),_) == want : List<&2,W.Slot>}
      %Equal.sym(List<&2,Nat>,pp,[S.cell(pp,0n),S.cell(pp,1n)],shape(r,V.text(s),1n,1n,from)) :
        {pieces(kept(L.frame(L.program(V.owner(s),V.text_at(s),V.text(s),rs),1n,1n,from,V.start(s),o1)),longs(_)) == want : List<&2,W.Slot>}
      {==}
