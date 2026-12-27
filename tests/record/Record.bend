import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./Compare.bend as C
import ./Visit.bend as V
import ./Search.bend as N
import ./Write.bend as O
import ./Position.bend as P

# The quoted parts are the whole body, in this order.
def split() ->
  {J.emit(J.prefix(T.frame()),W.Block{J.emit(J.prefix(T.before()),W.Block{W.Loop{T.visit(),W.End{}},
     J.emit(J.prefix(T.place()),J.emit(J.prefix(T.size()),J.emit(J.prefix(T.append()),T.push())))}),T.close()}) == T.record_body() : W.Code}:
  {==}

def quit(f: W.Flow) -> O.Left:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}: O.Kept{}
    case _: O.Broken{}

# Label zero of the search runs the rest of the block. Label one leaves
# the block and runs only the epilogue.
def finish(f: W.Flow,+n: Nat,+spare: Nat,+m: Nat) -> O.Left:
  match f:
    case W.Jump{0n,ls,st}: O.write(F.path(W.limited_in(T.place(),W.Run{ls,W.EmptyStack{},st},m,1n+n,128n)),spare,m)
    case W.Jump{1n,ls,st}: quit(O.on(T.close(),W.Run{ls,W.EmptyStack{},st},m))
    case _: O.Broken{}

def rule_step(s: Bool,b: Bool,t: Bool,f: Bool,l: Bool,g: Bool,+x: O.Left) -> O.Left:
  Bool.pick(O.Left,s,Bool.pick(O.Left,b,Bool.pick(O.Left,t,O.Broken{},Bool.pick(O.Left,f,Bool.pick(O.Left,l,Bool.pick(O.Left,g,O.Kept{},x),x),
      O.Broken{})),x),x)

# The source function. A row with the same source, start and message
# keeps everything. Otherwise one message and one row are added.
def source(r: Nat,+text: List<&2,Nat>,+msgs: List<&2,Nat>,+srcs: List<&2,List<&2,Nat>>,+src: Nat,+start: Nat,+end: Nat,+msg: List<&2,Nat>,+sev: Nat,
    +rows: List<&2,List<&2,Nat>>,+i: Nat) -> O.Left:
  match r:
    case 0n: O.fresh(msgs,rows,src,start,end,msg,sev,P.position(text,srcs,src,start))
    case 1n+j: rule_step(Nat.is_eq(V.cell(rows,i,0n),src),Nat.is_eq(V.cell(rows,i,1n),start),Bool.or(W.greater(V.off(rows,i),V.stop(rows,i)),
        W.greater(V.stop(rows,i),S.count(msgs))),Nat.is_le(Nat.add(V.off(rows,i),V.size(rows,i)),S.count(msgs)),Nat.is_eq(V.size(rows,i),
        S.count(msg)),C.agree(V.size(rows,i),msgs,V.off(rows,i),msg,0n),source(j,text,msgs,srcs,src,start,end,msg,sev,rows,1n+i))

def spread(+s: Bool,+b: Bool,+t: Bool,+f: Bool,+l: Bool,+g: Bool,+u: W.Flow,+v: W.Flow,+w: W.Flow,+hit: W.Locals,+st: W.State,+x: O.Left,+n: Nat,
    +spare: Nat,+m: Nat,
           h1: {finish(u,n,spare,m) == x : O.Left},h2: {finish(v,n,spare,m) == x : O.Left},h3: {finish(w,n,spare,m) == x : O.Left},
           h4: {finish(W.Jump{1n,hit,st},n,spare,m) == O.Kept{} : O.Left}) ->
  {finish(V.pick(False{},True{},s,b,t,f,l,W.Trap{},u,v,N.next(g,hit,st,w)),n,spare,m) == rule_step(s,b,t,f,l,g,x) : O.Left}:
  match s b t f l g:
    case False{} _ _ _ _ _: h1
    case True{} False{} _ _ _ _: h1
    case True{} True{} True{} _ _ _: {==}
    case True{} True{} False{} False{} _ _: {==}
    case True{} True{} False{} True{} False{} _: h2
    case True{} True{} False{} True{} True{} True{}: h4
    case True{} True{} False{} True{} True{} False{}: h3

def adds(+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+x: Nat,+spare: Nat,+m: Nat,
         +ok: {P.valid(V.text(s),V.sources(s),V.source(s),V.start(s)) == True{} : Bool},+room: {Nat.is_le(S.count(V.message(s)),
             spare) == True{} : Bool}) ->
  {finish(W.Jump{0n,V.frame(s,i,o),V.copying(row)},Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),spare,
      m) == O.fresh(V.messages(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message(s),V.severity(s),P.position(V.text(s),V.sources(s),
      V.source(s),V.start(s))) : O.Left}:
  +n = Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x)
  +want = O.fresh(V.messages(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message(s),V.severity(s),P.position(V.text(s),V.sources(s),V.source(s),
      V.start(s)))
  +low = Cmp.is_ge(Z.compare(V.source(s),0n))
  +high = Cmp.is_lt(Z.compare(V.source(s),S.rows(V.sources(s))))
  +at = P.position(V.text(s),V.sources(s),V.source(s),V.start(s))
  +f = F.path(W.limited_in(T.place(),P.ready(V.frame(s,i,o),row),m,1n+n,128n))
  +g = Bool.pick(W.Flow,low,Bool.pick(W.Flow,Bool.not(high),P.ready(P.tested(s,i,o),row),
     Bool.pick(W.Flow,Nat.is_lt(V.source(s),S.rows(V.sources(s))),P.out(P.counted(s,i,o,row,n,m),n,m),W.Trap{})),P.ready(P.unplaced(s,i,o),row))
  %Equal.sym(W.Flow,f,g,P.placed(s,i,o,row,n,m)) : {O.write(_,spare,m) == want : O.Left}
  %Equal.sym(W.Flow,g,P.ready(P.spot(low,high,s,i,o),row),P.lands(low,high,s,i,o,row,x,m,{==},{==},ok)) : {O.write(_,spare,m) == want : O.Left}
  O.written(s,S.cell(at,0n),S.cell(at,1n),
    P.spot(low,high,s,i,o),row,spare,m,room,P.holds(low,high,s,i,o))

def stops(+s: V.Site,+i: Nat,+o: W.Locals,+n: Nat,+spare: Nat,+m: Nat) ->
  {finish(W.Jump{1n,W.SetAt{7n,W.Flag{True{}},V.ended(s,i,o)},V.copying(V.copy(V.rows(s),i))},n,spare,m) == O.Kept{} : O.Left}:
  +ls = V.ended(s,i,o)
  found : V.value(ls,8n,W.Frame{0n}) = %Equal.sym(List<&2,W.Slot>,C.kept(ls),C.kept(V.begun(s,i,o)),V.keeps(s,i,o)) : {V.item(7n,
      _) == W.Frame{0n} : W.Slot} {==}
  %Equal.sym(W.Slot,W.get(ls,8n),W.Frame{0n},found) :
    {quit(O.on(W.Step{W.WriteFrame{},W.End{}},W.push(_,W.SetAt{7n,W.Flag{True{}},V.ended(s,i,o)},W.EmptyStack{},V.copying(V.copy(V.rows(s),i))),
        m)) == O.Kept{} : O.Left}
  {==}

def follows(+r: Nat,+s: V.Site,+i: Nat,+o: W.Locals,+row: W.Slot,+x: Nat,+spare: Nat,+m: Nat,
            +ok: {P.valid(V.text(s),V.sources(s),V.source(s),V.start(s)) == True{} : Bool},+room: {Nat.is_le(S.count(V.message(s)),
                spare) == True{} : Bool}) ->
  {finish(N.searched(r,s,i,o,row),Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),spare,m) == source(r,V.text(s),
      V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),V.message(s),V.severity(s),V.rows(s),i) : O.Left}:
  match r:
    case 0n: adds(s,i,o,row,x,spare,m,ok,room)
    case 1n+ +j:
      +n = Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x)
      +copy = V.copy(V.rows(s),i)
      spread(Nat.is_eq(V.cell(V.rows(s),i,0n),V.source(s)),Nat.is_eq(V.cell(V.rows(s),i,1n),V.start(s)),Bool.or(W.greater(V.off(V.rows(s),i),
          V.stop(V.rows(s),i)),W.greater(V.stop(V.rows(s),i),S.count(V.messages(s)))),Nat.is_le(Nat.add(V.off(V.rows(s),i),V.size(V.rows(s),i)),
          S.count(V.messages(s))),Nat.is_eq(V.size(V.rows(s),i),S.count(V.message(s))),C.agree(V.size(V.rows(s),i),V.messages(s),V.off(V.rows(s),i),
          V.message(s),0n),
        N.searched(j,s,1n+i,V.moved(i,V.copied(s,i,o)),copy),N.searched(j,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.cut(s,i,o)}),copy),
            N.searched(j,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.ended(s,i,o)}),copy),
        W.SetAt{7n,W.Flag{True{}},V.ended(s,i,o)},V.copying(V.copy(V.rows(s),i)),source(j,V.text(s),V.messages(s),V.sources(s),V.source(s),
            V.start(s),V.end(s),V.message(s),V.severity(s),V.rows(s),1n+i),n,spare,m,
        follows(j,s,1n+i,V.moved(i,V.copied(s,i,o)),copy,x,spare,m,ok,room),follows(j,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.cut(s,i,o)}),
            copy,x,spare,m,ok,room),
        follows(j,s,1n+i,V.moved(i,W.SetAt{7n,W.Flag{False{}},V.ended(s,i,o)}),copy,x,spare,m,ok,room),stops(s,i,o,n,spare,m))

def inputs(+s: V.Site) -> W.Locals:
  W.SetAt{6n,W.Long{V.severity(s)},W.SetAt{5n,V.argument(s),W.SetAt{4n,W.Long{V.end(s)},W.SetAt{3n,W.Long{V.start(s)},W.SetAt{2n,W.Long{V.source(s)},
    W.SetAt{1n,V.table(s),W.SetAt{0n,V.program(s),W.BaseLocals{}}}}}}}}

# Run the search with the rows that are present and y spare visits.
def searches(f: W.Flow,+limit: Nat,+n: Nat,+spare: Nat,+m: Nat) -> O.Left:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: finish(N.again(limit,W.Jump{0n,ls,st},m),n,spare,m)
    case _: O.Broken{}

def runs(+ls: W.Locals,+limit: Nat,+n: Nat,+spare: Nat,+m: Nat) -> O.Left:
  searches(O.on(T.before(),O.on(T.frame(),W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m),m),limit,n,spare,m)

def begun(+s: V.Site) -> W.Locals:
  +ls = inputs(s)
  W.SetAt{10n,W.RowBase{V.rows_at(s),64n,V.cols(),V.rows(s)},W.SetAt{16n,W.Long{S.rows(V.rows(s))},W.SetAt{15n,W.Long{0n},W.SetAt{14n,
      W.Rows{V.rows_at(s),64n,V.cols(),V.rows(s)},
    W.SetAt{10n,V.table(s),W.SetAt{9n,W.Frame{0n},W.SetAt{9n,W.Frame{128n},W.SetAt{8n,W.Frame{0n},ls}}}}}}}}

def starts(+s: V.Site,+m: Nat) ->
  {O.on(T.before(),O.on(T.frame(),W.Run{inputs(s),W.EmptyStack{},W.Plain{W.Saved{}}},m),m) ==
   W.Run{begun(s),W.EmptyStack{},V.copying(W.Unknown{})} : W.Flow}:
  {==}

# For every program, table, position and message, the body adds the
# diagnostic exactly when the source does, with the same line and column.
def recorded(+s: V.Site,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(s)))) == True{} : Bool},
             +ok: {P.valid(V.text(s),V.sources(s),V.source(s),V.start(s)) == True{} : Bool},+room: {Nat.is_le(S.count(V.message(s)),
                 spare) == True{} : Bool}) ->
  {runs(inputs(s),1n+Nat.add(S.rows(V.rows(s)),y),Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),spare,
      m) == source(S.rows(V.rows(s)),V.text(s),V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),V.message(s),V.severity(s),V.rows(s),
      0n) : O.Left}:
  +c = S.rows(V.rows(s))
  +n = Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x)
  +want = source(c,V.text(s),V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),V.message(s),V.severity(s),V.rows(s),0n)
  +ls = begun(s)
  +st = V.copying(W.Unknown{})
  %Equal.sym(W.Flow,O.on(T.before(),O.on(T.frame(),W.Run{inputs(s),W.EmptyStack{},W.Plain{W.Saved{}}},m),m),
    W.Run{ls,W.EmptyStack{},st},starts(s,m)) : {searches(_,1n+Nat.add(c,y),n,spare,m) == want : O.Left}
  %Equal.sym(W.Flow,N.again(1n+Nat.add(c,y),W.Jump{0n,ls,st},m),N.searched(c,s,0n,ls,W.Unknown{}),
    N.scans(c,y,s,0n,ls,W.Unknown{},m,A.right_zero(c),small,{==})) : {finish(_,n,spare,m) == want : O.Left}
  follows(c,s,0n,ls,W.Unknown{},x,spare,m,ok,room)
