import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as Path
import ./Target.bend as T
import ./TextCopy.bend as C
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticParser.bend as P
import ./DiagnosticToken.bend as I
import ./DiagnosticSplice.bend as X
import ./Token.bend as K
import ./TokenMachine.bend as M
import ./Goose.bend as G
import ./TokenSource.bend as Q
import ./LocationEntry.bend as L

# parse_ns_error has its own 24-byte frame. The first, second and
# third appends use the prefix, inline token_text result and suffix.
def ran(+code: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  Path.path(W.dispatch(~W.text_step,~W.text_loop,~W.text_call,code,f,m,10n,10n,W.allowance(T.ns_code())))

type Args is Data:
  Words{p: Nat,left: List<&2,Nat>,token: Nat,s: Nat,right: List<&2,Nat>}

def front(a: Args) -> List<&2,Nat>:
  match a:
    case Words{_,xs,_,_,_}: xs

def back(a: Args) -> List<&2,Nat>:
  match a:
    case Words{_,_,_,_,ys}: ys

def index(a: Args) -> Nat:
  match a:
    case Words{_,_,i,_,_}: i

def left(a: Args) -> W.Slot:
  match a:
    case Words{p,xs,_,_,_}: D.view(p,xs)

def right(a: Args) -> W.Slot:
  match a:
    case Words{_,_,_,q,ys}: D.view(q,ys)

def inputs(+a: Args,n: N.Context,c: P.Cursor) -> W.Locals:
  W.SetAt{4n,right(a),W.SetAt{3n,W.Long{index(a)},W.SetAt{2n,left(a),
    W.SetAt{1n,P.pointer(c,0n),W.SetAt{0n,N.program(n),W.BaseLocals{}}}}}}

def base() -> W.State:
  W.Copying{W.Saved{},24n,W.Unknown{}}

def start(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},D.before(W.Plain{W.Saved{}})}

def frame(ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Frame{0n},W.SetAt{10n,W.Listed{W.ListChannels{}},W.SetAt{10n,W.Frame{24n},W.SetAt{9n,W.Frame{0n},ls}}}}

def allocated(+ls: W.Locals,+m: Nat) ->
  {ran(T.ns_alloc(),start(ls),m) == W.Run{frame(ls),W.EmptyStack{},D.before(base())} : W.Flow}:
  {==}

def opened(ls: W.Locals) -> W.Locals:
  W.SetAt{13n,W.Frame{0n},W.SetAt{14n,W.Listed{W.ListInitial{}},W.SetAt{15n,W.Listed{W.ListStart{}},
    W.SetAt{6n,W.Unknown{},W.SetAt{16n,W.Unknown{},W.SetAt{14n,W.Frame{0n},W.SetAt{13n,W.Frame{0n},
    W.SetAt{12n,W.Listed{W.ListChannels{}},frame(ls)}}}}}}}}

def copied(+a: Args,n: N.Context,c: P.Cursor) -> W.Locals:
  W.SetAt{16n,W.Unknown{},W.SetAt{17n,W.Unknown{},W.SetAt{18n,W.Unknown{},W.SetAt{7n,W.Unknown{},
    W.SetAt{14n,W.Unknown{},W.SetAt{15n,W.Unknown{},W.SetAt{6n,left(a),opened(inputs(a,n,c))}}}}}}}

def held(xs: List<&2,Nat>,v: Nat) -> W.State:
  W.text_state(S.Good{S.Buffer{Nil{},xs}},v,base())

def run(ls: W.Locals,xs: List<&2,Nat>) -> W.Flow:
  W.Run{ls,W.EmptyStack{},held(xs,1n)}

def appended(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_init(),W.Run{frame(inputs(a,n,c)),W.EmptyStack{},D.before(base())},m) ==
   W.Run{copied(a,n,c),W.EmptyStack{},W.text_state(S.apply(~S.splice,S.buffer(Nil{}),S.part(S.view(front(a)))),1n,base())} : W.Flow}:
  match a:
    case Words{p,xs,i,q,ys}: {==}

def began(ls: W.Locals,+m: Nat) -> W.Flow:
  ran(T.ns_init(),ran(T.ns_alloc(),start(ls),m),m)

def prefixed(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {began(inputs(a,n,c),m) == run(copied(a,n,c),front(a)) : W.Flow}:
  +ls = inputs(a,n,c)
  +end = copied(a,n,c)
  +xs = front(a)
  +fresh : W.Flow = W.Run{frame(ls),W.EmptyStack{},D.before(base())}
  %Equal.sym(W.Flow,ran(T.ns_alloc(),start(ls),m),fresh,allocated(ls,m)) :
    {ran(T.ns_init(),_,m) == run(end,xs) : W.Flow}
  %D.fragment(xs) : {ran(T.ns_init(),fresh,m) == run(end,_) : W.Flow}
  %C.whole(xs) : {ran(T.ns_init(),fresh,m) ==
    W.Run{end,W.EmptyStack{},W.text_state(S.apply(~S.splice,S.buffer(Nil{}),_),1n,base())} : W.Flow}
  appended(a,n,c,m)

def saved(+a: Args,+n: N.Context,c: P.Cursor) -> W.Locals:
  W.SetAt{16n,W.Flag{False{}},W.SetAt{15n,W.Listed{W.TextLive{}},W.SetAt{6n,W.Long{index(a)},
    W.SetAt{14n,N.program(n),W.SetAt{13n,W.Frame{0n},copied(a,n,c)}}}}}

def prepared(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_prepare(),run(copied(a,n,c),front(a)),m) == run(saved(a,n,c),front(a)) : W.Flow}:
  {==}

def low(i: Nat) -> Bool:
  Cmp.is_lt(Z.compare(i,0n))

def high(n: N.Context,i: Nat) -> Bool:
  Cmp.is_ge(Z.compare(i,S.rows(N.tokens(n))))

def result(ls: W.Locals,b: Bool,xs: List<&2,Nat>) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},held(xs,1n)}

def counted(a: Args,+n: N.Context,c: P.Cursor) -> W.Locals:
  W.SetAt{17n,N.rows(n),saved(a,n,c)}

def signed(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_sign(),run(saved(a,n,c),front(a)),m) == result(saved(a,n,c),low(index(a)),front(a)) : W.Flow}:
  {==}

def tested(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_past(),result(saved(a,n,c),False{},front(a)),m) == result(counted(a,n,c),high(n,index(a)),front(a)) : W.Flow}:
  {==}

def row(+n: N.Context,i: Nat) -> W.Slot:
  W.row_pointer(N.base(n),32n,N.token_fields(),N.tokens(n),i)

def entry(n: N.Context,i: Nat) -> List<&2,Nat>:
  S.row_at(N.tokens(n),i)

def found(+a: Args,+n: N.Context,c: P.Cursor) -> W.Locals:
  W.SetAt{17n,row(n,index(a)),W.SetAt{7n,N.entries(n),W.SetAt{17n,N.rows(n),counted(a,n,c)}}}

def inside(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_row(),run(counted(a,n,c),front(a)),m) ==
   Bool.pick(W.Flow,Nat.is_ge(index(a),S.rows(N.tokens(n))),W.Trap{},
     Bool.pick(W.Flow,Nat.is_lt(index(a),S.rows(N.tokens(n))),run(found(a,n,c),front(a)),W.Trap{})) : W.Flow}:
  {==}

def bounds(+a: Args,+n: N.Context,c: P.Cursor) -> W.Locals:
  +r = entry(n,index(a))
  W.SetAt{8n,W.Long{K.stop(r)},W.SetAt{7n,W.Long{K.start(r)},W.SetAt{6n,I.text(n),
    W.SetAt{14n,W.Header{I.ptr(n),I.text(n)},found(a,n,c)}}}}

def loaded(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_text(),run(found(a,n,c),front(a)),m) == run(bounds(a,n,c),front(a)) : W.Flow}:
  {==}

def outside(+n: N.Context,i: Nat) -> Bool:
  +r = entry(n,i)
  Bool.or(W.greater(K.start(r),K.stop(r)),W.greater(K.stop(r),S.count(I.data(n))))

def checked(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_span(),run(bounds(a,n,c),front(a)),m) ==
   Bool.pick(W.Flow,outside(n,index(a)),W.Trap{},run(bounds(a,n,c),front(a))) : W.Flow}:
  {==}

def view(+n: N.Context,i: Nat) -> W.Slot:
  +r = entry(n,i)
  W.Region{I.ptr(n),K.start(r),I.len(r),I.data(n)}

def packed(+a: Args,+n: N.Context,c: P.Cursor) -> W.Locals:
  W.SetAt{5n,view(n,index(a)),bounds(a,n,c)}

def fits(+n: N.Context,i: Nat) -> Bool:
  +r = entry(n,i)
  Nat.is_le(Nat.add(K.start(r),I.len(r)),S.count(I.data(n)))

def formed(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_pack(),run(bounds(a,n,c),front(a)),m) ==
   Bool.pick(W.Flow,fits(n,index(a)),W.Jump{0n,packed(a,n,c),held(front(a),1n)},W.Trap{}) : W.Flow}:
  {==}

# The packed slot is already in local 5 when the second append
# executes. The last append takes its input from local 4.
def moved(ls: W.Locals,piece: W.Slot) -> W.Locals:
  W.SetAt{16n,W.Unknown{},W.SetAt{17n,W.Unknown{},W.SetAt{18n,W.Unknown{},W.SetAt{6n,W.Unknown{},
   W.SetAt{14n,W.Unknown{},W.SetAt{15n,W.Unknown{},W.SetAt{5n,piece,ls}}}}}}}

def add(xs: List<&2,Nat>,part: S.Value) -> S.Value:
  S.apply(~S.splice,S.Good{S.Buffer{Nil{},xs}},S.part(part))

def value(v: W.Slot) -> S.Value:
  W.result(W.Push{v,W.EmptyStack{}})

def named(+a: Args,+n: N.Context,c: P.Cursor) -> W.Locals:
  moved(packed(a,n,c),view(n,index(a)))

def added(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_add(),run(packed(a,n,c),front(a)),m) ==
   W.Run{named(a,n,c),W.EmptyStack{},W.text_state(add(front(a),value(view(n,index(a)))),2n,base())} : W.Flow}:
  {==}

def last(+a: Args,n: N.Context,c: P.Cursor) -> W.Locals:
  moved(W.SetAt{13n,W.Frame{0n},named(a,n,c)},right(a))

def suffixed(+a: Args,+n: N.Context,+c: P.Cursor,+xs: List<&2,Nat>,+m: Nat) ->
  {ran(T.ns_suffix(),W.Run{named(a,n,c),W.EmptyStack{},held(xs,2n)},m) ==
   W.Run{last(a,n,c),W.EmptyStack{},W.text_state(add(xs,S.view(back(a))),3n,base())} : W.Flow}:
  match a:
    case Words{p,left,i,s,right}: {==}

def stack(n: N.Context,c: P.Cursor) -> W.Stack:
  W.Push{W.Listed{W.TextView{3n}},W.Push{P.pointer(c,0n),W.Push{N.program(n),W.EmptyStack{}}}}

def final(a: Args,n: N.Context,c: P.Cursor) -> W.Locals:
  W.SetAt{11n,W.Frame{0n},last(a,n,c)}

def forwarded(+a: Args,+n: N.Context,+c: P.Cursor,+xs: List<&2,Nat>,+m: Nat) ->
  {ran(T.ns_args(),W.Run{last(a,n,c),W.EmptyStack{},held(xs,3n)},m) ==
   W.Run{final(a,n,c),stack(n,c),held(xs,3n)} : W.Flow}:
  {==}

# This handoff takes an in-range name token. Its two byte offsets are
# signed i32 fields. The widened start and end must name a valid slice.
def NamedToken(+n: N.Context,+i: Nat) -> Type:
  +r = entry(n,i)
  {low(i) == False{} : Bool} & {high(n,i) == False{} : Bool} &
  {Nat.is_lt(i,S.rows(N.tokens(n))) == True{} : Bool} &
  {Nat.is_le(K.start(r),K.stop(r)) == True{} : Bool} &
  {Nat.is_le(K.stop(r),S.count(I.data(n))) == True{} : Bool}

def source(+n: N.Context,i: Nat) -> S.Value:
  G.eval(Q.tree(),Q.inputs(I.data(n),N.tokens(n),i),S.Exact{})

def origin(+n: N.Context,+i: Nat) ->
  {source(n,i) == K.expected(I.data(n),N.tokens(n),i) : S.Value}:
  K.branches(low(i),high(n,i),I.data(n),entry(n,i),Nat.is_lt(i,S.rows(N.tokens(n))))

def captured(+n: N.Context,+i: Nat,word: NamedToken(n,i)) ->
  {source(n,i) == S.Good{K.span(I.data(n),entry(n,i))} : S.Value}:
  (first,last,hit,order,end) = word
  +text = I.data(n)
  +rows = N.tokens(n)
  +r = entry(n,i)
  +goal : S.Value = S.Good{K.span(text,r)}
  %Equal.sym(S.Value,source(n,i),K.expected(text,rows,i),origin(n,i)) : {_ == goal : S.Value}
  +size = S.count(text)
  +ok = K.fits(r,size)
  +in_range = Nat.is_lt(i,S.rows(rows))
  %Equal.sym(Bool,K.missing(i,S.rows(rows)),False{},
    %Equal.sym(Bool,low(i),False{},first) : {Bool.or(_,high(n,i)) == False{} : Bool} last) :
    {S.within(Bool.or(_,Bool.and(in_range,ok)),
      S.Good{Bool.pick(S.Atom,_,S.View{0n,0n,Nil{}},K.span(text,r))}) == goal : S.Value}
  %Equal.sym(Bool,in_range,True{},hit) : {S.within(Bool.and(_,ok),goal) == goal : S.Value}
  %Equal.sym(Bool,ok,True{},X.sized(r,size,(order,end))) : {S.within(_,goal) == goal : S.Value}
  {==}

def safe(+n: N.Context,+i: Nat,order: X.ordered(entry(n,i),S.count(I.data(n)))) ->
  {fits(n,i) == True{} : Bool}:
  (ok,end) = order
  +r = entry(n,i)
  +a = K.start(r)
  +b = K.stop(r)
  %Equal.sym(Nat,Nat.add(a,I.len(r)),b,X.packed(r,X.width(a,b,ok))) :
    {Nat.is_le(_,S.count(I.data(n))) == True{} : Bool}
  end

def length(+r: List<&2,Nat>,proof: M.Difference(K.start(r),K.stop(r))) ->
  {I.len(r) == Nat.sub(K.stop(r),K.start(r)) : Nat}:
  (exact,sum) = proof
  exact

def agrees(+n: N.Context,+i: Nat,word: NamedToken(n,i)) ->
  {value(view(n,i)) == source(n,i) : S.Value}:
  (first,last,hit,+ok,end) = word
  +r = entry(n,i)
  %Equal.sym(S.Value,source(n,i),S.Good{K.span(I.data(n),r)},captured(n,i,(first,last,hit,ok,end))) :
    {value(view(n,i)) == _ : S.Value}
  %Equal.sym(Nat,I.len(r),Nat.sub(K.stop(r),K.start(r)),length(r,X.width(K.start(r),K.stop(r),ok))) :
    {S.Good{S.View{K.start(r),_,I.data(n)}} == S.Good{K.span(I.data(n),r)} : S.Value}
  {==}

def bytes(+n: N.Context,i: Nat) -> List<&2,Nat>:
  +r = entry(n,i)
  S.take_bytes(I.len(r),S.drop_bytes(K.start(r),I.data(n)))

def partial(+a: Args,n: N.Context) -> List<&2,Nat>:
  S.concat(front(a),bytes(n,index(a)))

def full(+a: Args,n: N.Context) -> List<&2,Nat>:
  S.concat(partial(a,n),back(a))

def buffer(xs: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{Nil{},xs}}

def joined(+a: Args,+n: N.Context,word: NamedToken(n,index(a))) ->
  {add(front(a),source(n,index(a))) == buffer(partial(a,n)) : S.Value}:
  (first,last,hit,+ok,end) = word
  +end : {Nat.is_le(K.stop(entry(n,index(a))),S.count(I.data(n))) == True{} : Bool} = end
  +i = index(a)
  %agrees(n,i,(first,last,hit,ok,end)) : {add(front(a),_) == buffer(partial(a,n)) : S.Value}
  %Equal.sym(Bool,fits(n,i),True{},safe(n,i,(ok,end))) :
    {S.apply(~S.splice,buffer(front(a)),S.within(_,buffer(bytes(n,i)))) == buffer(partial(a,n)) : S.Value}
  {==}

# Follow the guard in token_text, loading its length only after
# the first comparison. The first branch leaves the inner block.
def locate(f: W.Flow,+m: Nat) -> W.Flow:
  ran(T.ns_empty(),ran(T.ns_past(),ran(T.ns_sign(),ran(T.ns_prepare(),f,m),m),m),m)

def identified(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat,
               first: {low(index(a)) == False{} : Bool},last: {high(n,index(a)) == False{} : Bool}) ->
  {locate(began(inputs(a,n,c),m),m) == W.Jump{0n,counted(a,n,c),held(front(a),1n)} : W.Flow}:
  +xs = front(a)
  +s = saved(a,n,c)
  +ls = counted(a,n,c)
  +end : W.Flow = W.Jump{0n,ls,held(xs,1n)}
  %Equal.sym(W.Flow,began(inputs(a,n,c),m),run(copied(a,n,c),xs),prefixed(a,n,c,m)) :
    {locate(_,m) == end : W.Flow}
  %Equal.sym(W.Flow,ran(T.ns_prepare(),run(copied(a,n,c),xs),m),run(s,xs),prepared(a,n,c,m)) :
    {ran(T.ns_empty(),ran(T.ns_past(),ran(T.ns_sign(),_,m),m),m) == end : W.Flow}
  %Equal.sym(W.Flow,ran(T.ns_sign(),run(s,xs),m),result(s,low(index(a)),xs),signed(a,n,c,m)) :
    {ran(T.ns_empty(),ran(T.ns_past(),_,m),m) == end : W.Flow}
  %Equal.sym(Bool,low(index(a)),False{},first) :
    {ran(T.ns_empty(),ran(T.ns_past(),result(s,_,xs),m),m) == end : W.Flow}
  %Equal.sym(W.Flow,ran(T.ns_past(),result(s,False{},xs),m),result(ls,high(n,index(a)),xs),tested(a,n,c,m)) :
    {ran(T.ns_empty(),_,m) == end : W.Flow}
  %Equal.sym(Bool,high(n,index(a)),False{},last) : {ran(T.ns_empty(),result(ls,_,xs),m) == end : W.Flow}
  {==}

def rows(ls: W.Locals,+m: Nat) -> W.Flow:
  ran(T.ns_text(),ran(T.ns_row(),W.leave(locate(began(ls,m),m)),m),m)

def read(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat,
         first: {low(index(a)) == False{} : Bool},last: {high(n,index(a)) == False{} : Bool},
         +hit: {Nat.is_lt(index(a),S.rows(N.tokens(n))) == True{} : Bool}) ->
  {rows(inputs(a,n,c),m) == run(bounds(a,n,c),front(a)) : W.Flow}:
  +xs = front(a)
  +ls = counted(a,n,c)
  +i = index(a)
  +len = S.rows(N.tokens(n))
  +arrived = run(found(a,n,c),xs)
  +ok = Bool.pick(W.Flow,Nat.is_lt(i,len),arrived,W.Trap{})
  +goal = run(bounds(a,n,c),xs)
  %Equal.sym(W.Flow,locate(began(inputs(a,n,c),m),m),W.Jump{0n,ls,held(xs,1n)},identified(a,n,c,m,first,last)) :
    {ran(T.ns_text(),ran(T.ns_row(),W.leave(_),m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,ran(T.ns_row(),run(ls,xs),m),Bool.pick(W.Flow,Nat.is_ge(i,len),W.Trap{},ok),inside(a,n,c,m)) :
    {ran(T.ns_text(),_,m) == goal : W.Flow}
  %Equal.sym(Bool,Nat.is_ge(i,len),False{},L.reached(Nat.cmp(i,len),hit)) :
    {ran(T.ns_text(),Bool.pick(W.Flow,_,W.Trap{},ok),m) == goal : W.Flow}
  %Equal.sym(Bool,Nat.is_lt(i,len),True{},hit) :
    {ran(T.ns_text(),Bool.pick(W.Flow,_,arrived,W.Trap{}),m) == goal : W.Flow}
  loaded(a,n,c,m)

def slice(ls: W.Locals,+m: Nat) -> W.Flow:
  W.leave(ran(T.ns_pack(),ran(T.ns_span(),rows(ls,m),m),m))

def viewed(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat,word: NamedToken(n,index(a))) ->
  {slice(inputs(a,n,c),m) == run(packed(a,n,c),front(a)) : W.Flow}:
  (first,last,hit,+ok,end) = word
  +i = index(a)
  +r = entry(n,i)
  +end : {Nat.is_le(K.stop(r),S.count(I.data(n))) == True{} : Bool} = end
  +xs = front(a)
  +start = run(bounds(a,n,c),xs)
  +stop = run(packed(a,n,c),xs)
  +jump : W.Flow = W.Jump{0n,packed(a,n,c),held(xs,1n)}
  %Equal.sym(W.Flow,rows(inputs(a,n,c),m),start,read(a,n,c,m,first,last,hit)) :
    {W.leave(ran(T.ns_pack(),ran(T.ns_span(),_,m),m)) == stop : W.Flow}
  %Equal.sym(W.Flow,ran(T.ns_span(),start,m),Bool.pick(W.Flow,outside(n,i),W.Trap{},start),checked(a,n,c,m)) :
    {W.leave(ran(T.ns_pack(),_,m)) == stop : W.Flow}
  %Equal.sym(Bool,outside(n,i),False{},
    %Equal.sym(Bool,W.greater(K.start(r),K.stop(r)),False{},X.implied(K.start(r),K.stop(r),ok)) :
      {Bool.or(_,W.greater(K.stop(r),S.count(I.data(n)))) == False{} : Bool}
    X.implied(K.stop(r),S.count(I.data(n)),end)) :
    {W.leave(ran(T.ns_pack(),Bool.pick(W.Flow,_,W.Trap{},start),m)) == stop : W.Flow}
  %Equal.sym(W.Flow,ran(T.ns_pack(),start,m),Bool.pick(W.Flow,fits(n,i),jump,W.Trap{}),formed(a,n,c,m)) :
    {W.leave(_) == stop : W.Flow}
  %Equal.sym(Bool,fits(n,i),True{},safe(n,i,(ok,end))) :
    {W.leave(Bool.pick(W.Flow,_,jump,W.Trap{})) == stop : W.Flow}
  {==}

def append(ls: W.Locals,+m: Nat) -> W.Flow:
  ran(T.ns_add(),slice(ls,m),m)

def put(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat,word: NamedToken(n,index(a))) ->
  {append(inputs(a,n,c),m) == W.Run{named(a,n,c),W.EmptyStack{},held(partial(a,n),2n)} : W.Flow}:
  (+first,+last,+hit,+ok,end) = word
  +i = index(a)
  +end : {Nat.is_le(K.stop(entry(n,i)),S.count(I.data(n))) == True{} : Bool} = end
  +ls = named(a,n,c)
  +xs = front(a)
  +ready = run(packed(a,n,c),xs)
  +goal : W.Flow = W.Run{ls,W.EmptyStack{},held(partial(a,n),2n)}
  +next : W.Flow = W.Run{ls,W.EmptyStack{},W.text_state(add(xs,value(view(n,i))),2n,base())}
  %Equal.sym(W.Flow,slice(inputs(a,n,c),m),ready,viewed(a,n,c,m,(first,last,hit,ok,end))) :
    {ran(T.ns_add(),_,m) == goal : W.Flow}
  %Equal.sym(W.Flow,ran(T.ns_add(),ready,m),next,added(a,n,c,m)) : {_ == goal : W.Flow}
  %Equal.sym(S.Value,value(view(n,i)),source(n,i),agrees(n,i,(first,last,hit,ok,end))) :
    {W.Run{ls,W.EmptyStack{},W.text_state(add(xs,_),2n,base())} == goal : W.Flow}
  %Equal.sym(S.Value,add(xs,source(n,i)),buffer(partial(a,n)),joined(a,n,(first,last,hit,ok,end))) :
    {W.Run{ls,W.EmptyStack{},W.text_state(_,2n,base())} == goal : W.Flow}
  {==}

def complete(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {ran(T.ns_suffix(),W.Run{named(a,n,c),W.EmptyStack{},held(partial(a,n),2n)},m) ==
   W.Run{last(a,n,c),W.EmptyStack{},held(full(a,n),3n)} : W.Flow}:
  +ys = back(a)
  +xs = partial(a,n)
  +begin : W.Flow = W.Run{named(a,n,c),W.EmptyStack{},held(xs,2n)}
  +ls = last(a,n,c)
  %D.fragment(ys) : {ran(T.ns_suffix(),begin,m) ==
    W.Run{ls,W.EmptyStack{},held(S.concat(xs,_),3n)} : W.Flow}
  %C.whole(ys) : {ran(T.ns_suffix(),begin,m) ==
    W.Run{ls,W.EmptyStack{},W.text_state(S.apply(~S.splice,buffer(xs),_),3n,base())} : W.Flow}
  suffixed(a,n,c,xs,m)

def send(ls: W.Locals,+m: Nat) -> W.Flow:
  ran(T.ns_args(),ran(T.ns_suffix(),append(ls,m),m),m)

def passed(+a: Args,+n: N.Context,+c: P.Cursor,+m: Nat,word: NamedToken(n,index(a))) ->
  {send(inputs(a,n,c),m) == W.Run{final(a,n,c),stack(n,c),held(full(a,n),3n)} : W.Flow}:
  +prefix : W.Flow = W.Run{named(a,n,c),W.EmptyStack{},held(partial(a,n),2n)}
  +next : W.Flow = W.Run{last(a,n,c),W.EmptyStack{},held(full(a,n),3n)}
  +goal : W.Flow = W.Run{final(a,n,c),stack(n,c),held(full(a,n),3n)}
  %Equal.sym(W.Flow,append(inputs(a,n,c),m),prefix,put(a,n,c,m,word)) :
    {ran(T.ns_args(),ran(T.ns_suffix(),_,m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,ran(T.ns_suffix(),prefix,m),next,complete(a,n,c,m)) :
    {ran(T.ns_args(),_,m) == goal : W.Flow}
  forwarded(a,n,c,full(a,n),m)
