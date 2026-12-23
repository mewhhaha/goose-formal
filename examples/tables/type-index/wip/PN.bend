import Base
import ./MemoRows.bend as R
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeLink.bend as T
import ./TypeIndexMachine.bend as X
import ./TypeLinkMachine.bend as M
import ./Wasm.bend as W

def left(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +p: Nat, +at: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat,
      +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, +tail: W.Locals, +m: Nat, +limit: Nat) ->
  {M.resumed(Target.callee180(),W.Jump{0n,M.frame(i,k,W.Long{p},at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)}},m,limit) ==
   M.ending(a,ys,i,k,S.Good{S.Pair{S.Word{p},S.Word{at}}}) : S.Value}:
  Equal.sym(S.Value,M.ending(a,ys,i,k,S.Good{S.Pair{S.Word{p},S.Word{at}}}),
   M.resumed(Target.callee180(),W.Jump{0n,M.frame(i,k,W.Long{p},at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)}},m,limit),
   T.ends_row(a,ys,i,k,p,at))

def running(n: Nat, +i: Nat, +k: Nat, p: W.Slot, +at: Nat, +r: Nat, +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, tail: W.Locals,
            +a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat, +limit: Nat) -> S.Value:
  +n = n
  M.resumed(Target.callee180(),W.rounds_by(~W.scheduled,n,M.body(Target.callee180()),W.scheduled(n,M.body(Target.callee180()),
    M.frame(i,k,p,at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)},m),m),m,limit)

def loop(n: Nat, +i: Nat, +k: Nat, +p: Nat, +at: Nat, +r: Nat, +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, +tail: W.Locals,
         +a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat, +limit: Nat) ->
  {running(n,i,k,W.Long{p},at,r,old,x,y,z,w,tail,a,ys,d0,h0,d1,h1,m,limit) ==
   M.ending(a,ys,i,k,S.trail_from(1n+n,ys,0n,True{},i,S.Word{p},at)) : S.Value}:
  match n:
    case 0n:
      M.same(Z.compare(at,0n),Z.compare(at,i),Nat.cmp(at,S.rows(ys)),
        T.closed(a,ys,i,k,S.Word{p},at),S.Fault{},a,ys,i,k,S.Good{S.Pair{S.Word{p},S.Word{at}}},S.Fault{},
        left(a,ys,i,k,p,at,r,d0,h0,d1,h1,old,x,y,z,w,tail,m,limit),{==})
    case 1n+j:
      +j = j
      +next = S.cell(S.row_at(ys,at),0n)
      +head : W.Slot = M.table(72n,d1,h1,ys)
      +row : W.Slot = W.Rows{d1,16n,W.SliceAt{72n,M.columns()},ys}
      +after : W.Locals = W.SetAt{5n,W.Long{next},W.SetAt{6n,row,W.SetAt{2n,head,W.SetAt{4n,W.Long{at},M.frame(i,k,W.Long{p},at,r,old,x,y,z,w,tail)}}}}
      M.same(Z.compare(at,0n),Z.compare(at,i),Nat.cmp(at,S.rows(ys)),
        T.closed(a,ys,i,k,S.Word{p},at),running(j,i,k,W.Long{at},next,r,old,head,row,z,w,after,a,ys,d0,h0,d1,h1,m,limit),
        a,ys,i,k,S.Good{S.Pair{S.Word{p},S.Word{at}}},S.trail_from(1n+j,ys,0n,True{},i,S.Word{at},next),
        left(a,ys,i,k,p,at,r,d0,h0,d1,h1,old,x,y,z,w,tail,m,limit),
        loop(j,i,k,at,next,r,old,head,row,z,w,after,a,ys,d0,h0,d1,h1,m,limit))

def entered(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +at: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat,
      +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, +tail: W.Locals, +m: Nat, +limit: Nat) ->
  {M.resumed(Target.callee180(),W.Jump{0n,M.frame(i,k,W.Limit{True{},0n},at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)}},m,limit) ==
   M.ending(a,ys,i,k,S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}}) : S.Value}:
  Equal.sym(S.Value,M.ending(a,ys,i,k,S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}}),
   M.resumed(Target.callee180(),W.Jump{0n,M.frame(i,k,W.Limit{True{},0n},at,r,old,x,y,z,w,tail),W.Editing{W.Saved{},M.fields(a,ys,d0,h0,d1,h1)}},m,limit),
   T.ends_none(a,ys,i,k,at))

# The first visit has no previous row. Its index is the constant -1.
def search(n: Nat, +i: Nat, +k: Nat, +at: Nat, +r: Nat, +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, +tail: W.Locals,
         +a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat, +limit: Nat) ->
  {running(n,i,k,W.Limit{True{},0n},at,r,old,x,y,z,w,tail,a,ys,d0,h0,d1,h1,m,limit) ==
   M.ending(a,ys,i,k,S.trail_from(1n+n,ys,0n,True{},i,S.Limit{True{},0n},at)) : S.Value}:
  match n:
    case 0n:
      M.same(Z.compare(at,0n),Z.compare(at,i),Nat.cmp(at,S.rows(ys)),
        T.closed(a,ys,i,k,S.Limit{True{},0n},at),S.Fault{},a,ys,i,k,S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}},S.Fault{},
        entered(a,ys,i,k,at,r,d0,h0,d1,h1,old,x,y,z,w,tail,m,limit),{==})
    case 1n+j:
      +j = j
      +next = S.cell(S.row_at(ys,at),0n)
      +head : W.Slot = M.table(72n,d1,h1,ys)
      +row : W.Slot = W.Rows{d1,16n,W.SliceAt{72n,M.columns()},ys}
      +after : W.Locals = W.SetAt{5n,W.Long{next},W.SetAt{6n,row,W.SetAt{2n,head,W.SetAt{4n,W.Long{at},M.frame(i,k,W.Limit{True{},0n},at,r,old,x,y,z,w,tail)}}}}
      M.same(Z.compare(at,0n),Z.compare(at,i),Nat.cmp(at,S.rows(ys)),
        T.closed(a,ys,i,k,S.Limit{True{},0n},at),running(j,i,k,W.Long{at},next,r,old,head,row,z,w,after,a,ys,d0,h0,d1,h1,m,limit),
        a,ys,i,k,S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}},S.trail_from(1n+j,ys,0n,True{},i,S.Word{at},next),
        entered(a,ys,i,k,at,r,d0,h0,d1,h1,old,x,y,z,w,tail,m,limit),
        loop(j,i,k,at,next,r,old,head,row,z,w,after,a,ys,d0,h0,d1,h1,m,limit))

# The locals when the search starts. The values left by the code before
# it are only read back through the first nine slots.
def entry(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat) -> W.Locals:
  +old = M.fields(a,b,d0,h0,d1,h1)
  +head : W.Slot = M.table(68n,d0,h0,a)
  +row : W.Slot = W.Rows{d0,16n,W.SliceAt{68n,M.columns()},a}
  +links : W.Slot = M.table(72n,d1,h1,b)
  +link : W.Slot = W.Rows{d1,16n,W.SliceAt{72n,M.columns()},b}
  W.SetAt{5n,W.Long{S.cell(S.row_at(a,k),0n)},W.SetAt{6n,W.Long{k},W.SetAt{5n,row,W.SetAt{2n,head,W.SetAt{4n,W.Limit{True{},0n},
  W.SetAt{4n,W.Long{S.cell(S.row_at(a,k),1n)},W.SetAt{4n,row,W.SetAt{2n,head,W.SetAt{4n,W.Limit{True{},0n},
  W.SetAt{2n,W.Existing{i,W.RowData{16n,W.SliceAt{72n,M.columns()}},0n},W.SetAt{5n,W.Long{i},W.SetAt{4n,link,W.SetAt{2n,links,
  W.SetAt{3n,W.Long{k},W.SetAt{2n,head,W.SetAt{3n,link,W.SetAt{2n,links,W.SetAt{1n,W.Long{i},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}}}}}}}}}}}}}}

def scan(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) -> W.Flow:
  +n = S.rows(b)
  W.rounds_by(~W.scheduled,n,M.body(Target.callee180()),W.scheduled(n,M.body(Target.callee180()),
    M.frame(i,k,W.Limit{True{},0n},S.cell(S.row_at(a,k),0n),r,M.fields(a,b,d0,h0,d1,h1),M.table(68n,d0,h0,a),W.Long{k},W.Unknown{},W.Unknown{},
      entry(a,b,i,k,r,d0,h0,d1,h1)),W.Editing{W.Saved{},M.fields(a,S.replaced(b,i,0n,S.all_ones(b)),d0,h0,d1,h1)},m),m)

def gap(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) -> S.Value:
  +limit : Nat = 1n+S.rows(b)
  M.resumed(Target.callee180(),M.drive(W.End{},scan(a,b,i,O.bucket(a,b,i),r,d0,h0,d1,h1,m),m,limit),m,limit)

def split(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) ->
  {X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m) ==
   T.inserted(a,b,i,S.all_ones(b),Nat.cmp(i,S.rows(b)),gap(a,b,i,r,d0,h0,d1,h1,m)) : S.Value}:
  {==}

def bounded(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +n: Nat, same: {S.rows(ys) == n : Nat}) ->
  {M.ending(a,ys,i,k,S.trail_from(1n+n,ys,0n,True{},i,S.Limit{True{},0n},S.cell(S.row_at(a,k),0n))) == T.search(a,ys,i,k) : S.Value}:
  %same : {M.ending(a,ys,i,k,S.trail_from(1n+_,ys,0n,True{},i,S.Limit{True{},0n},S.cell(S.row_at(a,k),0n))) == T.search(a,ys,i,k) : S.Value}
  {==}

def found(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) ->
  {gap(a,b,i,r,d0,h0,d1,h1,m) == T.search(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i)) : S.Value}:
  +k = O.bucket(a,b,i)
  +ys = S.replaced(b,i,0n,S.all_ones(b))
  +at = S.cell(S.row_at(a,k),0n)
  +limit : Nat = 1n+S.rows(b)
  +flow = scan(a,b,i,k,r,d0,h0,d1,h1,m)
  %Equal.sym(W.Flow,M.drive(W.End{},flow,m,limit),flow,M.finished(flow,m,limit)) :
    {M.resumed(Target.callee180(),_,m,limit) == T.search(a,ys,i,k) : S.Value}
  %Equal.sym(S.Value,M.resumed(Target.callee180(),flow,m,limit),
    M.ending(a,ys,i,k,S.trail_from(1n+S.rows(b),ys,0n,True{},i,S.Limit{True{},0n},at)),
    search(S.rows(b),i,k,at,r,M.fields(a,b,d0,h0,d1,h1),M.table(68n,d0,h0,a),W.Long{k},W.Unknown{},W.Unknown{},
      entry(a,b,i,k,r,d0,h0,d1,h1),a,ys,d0,h0,d1,h1,m,limit)) : {_ == T.search(a,ys,i,k) : S.Value}
  bounded(a,ys,i,k,S.rows(b),R.length(b,i,0n,S.all_ones(b)))

def linked(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) ->
  {X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m) ==
   T.inserted(a,b,i,S.all_ones(b),Nat.cmp(i,S.rows(b)),T.search(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i))) : S.Value}:
  +minus = S.all_ones(b)
  +c = Nat.cmp(i,S.rows(b))
  %found(a,b,i,r,d0,h0,d1,h1,m) : {X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m) == T.inserted(a,b,i,minus,c,_) : S.Value}
  split(a,b,i,r,d0,h0,d1,h1,m)

def called(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat) ->
  {T.source(S.Good{O.owner(a,b)},S.word(i),S.Modulo{m}) ==
   T.inserted(a,b,i,S.all_ones(b),Nat.cmp(i,S.rows(b)),T.search(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i))) : S.Value}:
  T.opened(a,b,i,S.all_ones(b),S.word(S.difference(64n,S.rows(a),1n)),{==})
