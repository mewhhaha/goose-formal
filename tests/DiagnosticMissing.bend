import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Token.bend as K
import ./TokenRanges.bend as R
import ./Target.bend as T
import ./DiagnosticNamespace.bend as X
import ./DiagnosticMessage.bend as D
import ./DiagnosticParser.bend as P
import ./DiagnosticSites.bend as N
import ./DiagnosticToken.bend as I
import ./TextCopy.bend as C
import ./Packing.bend as B
import ./Fields.bend as F

# The same condition as token_text. Only a token that passes both
# signed checks needs an unsigned row bound and an ordered text span.
def valid(+n: N.Context,i: Nat) -> Data:
  {K.valid(I.data(n),N.tokens(n),i) == True{} : Bool}

def missing(n: N.Context,i: Nat) -> Bool:
  K.missing(i,S.rows(N.tokens(n)))

def literal() -> W.Slot:
  W.EmptySlice{0n,92n,1n}

def agrees(+n: N.Context,+i: Nat,absent: {missing(n,i) == True{} : Bool}) ->
  {X.source(n,i) == X.value(literal()) : S.Value}:
  +text = I.data(n)
  +rows = N.tokens(n)
  +ok = Bool.and(Nat.is_lt(i,S.rows(rows)),K.fits(X.entry(n,i),S.count(text)))
  +span = K.span(text,X.entry(n,i))
  %Equal.sym(S.Value,X.source(n,i),K.expected(text,rows,i),X.origin(n,i)) : {_ == X.value(literal()) : S.Value}
  %Equal.sym(Bool,missing(n,i),True{},absent) :
    {S.within(Bool.or(_,ok),S.Good{Bool.pick(S.Atom,_,S.View{0n,0n,Nil{}},span)}) == X.value(literal()) : S.Value}
  {==}

# On a negative index the short circuit never installs the token
# header in local 17. A nonnegative miss has already read its length.
def blank(+a: X.Args,+n: N.Context,+c: P.Cursor,b: Bool) -> W.Locals:
  W.SetAt{5n,literal(),Bool.pick(W.Locals,b,X.saved(a,n,c),X.counted(a,n,c))}

def early(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat) ->
  {X.ran(T.ns_past(),X.result(X.saved(a,n,c),True{},X.front(a)),m) ==
   X.result(X.saved(a,n,c),True{},X.front(a)) : W.Flow}:
  {==}

def escaped(+a: X.Args,+n: N.Context,+c: P.Cursor,+b: Bool,+m: Nat) ->
  {X.ran(T.ns_empty(),X.result(Bool.pick(W.Locals,b,X.saved(a,n,c),X.counted(a,n,c)),True{},X.front(a)),m) ==
   W.Jump{1n,blank(a,n,c,b),X.held(X.front(a),1n)} : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rejected(+a: X.Args,+n: N.Context,+c: P.Cursor,+b: Bool,+m: Nat,
             absent: {Bool.or(b,X.high(n,X.index(a))) == True{} : Bool}) ->
  {X.ran(T.ns_empty(),X.ran(T.ns_past(),X.result(X.saved(a,n,c),b,X.front(a)),m),m) ==
   W.Jump{1n,blank(a,n,c,b),X.held(X.front(a),1n)} : W.Flow}:
  match b:
    case True{}:
      +f = X.result(X.saved(a,n,c),True{},X.front(a))
      %Equal.sym(W.Flow,X.ran(T.ns_past(),f,m),f,early(a,n,c,m)) :
        {X.ran(T.ns_empty(),_,m) == W.Jump{1n,blank(a,n,c,True{}),X.held(X.front(a),1n)} : W.Flow}
      escaped(a,n,c,True{},m)
    case False{}:
      +xs = X.front(a)
      +ls = X.counted(a,n,c)
      +past = X.high(n,X.index(a))
      +goal : W.Flow = W.Jump{1n,blank(a,n,c,False{}),X.held(xs,1n)}
      %Equal.sym(W.Flow,X.ran(T.ns_past(),X.result(X.saved(a,n,c),False{},xs),m),
        X.result(ls,past,xs),X.tested(a,n,c,m)) : {X.ran(T.ns_empty(),_,m) == goal : W.Flow}
      %Equal.sym(Bool,past,True{},absent) : {X.ran(T.ns_empty(),X.result(ls,_,xs),m) == goal : W.Flow}
      escaped(a,n,c,False{},m)

def jumped(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat,
           absent: {missing(n,X.index(a)) == True{} : Bool}) ->
  {X.locate(X.began(X.inputs(a,n,c),m),m) ==
   W.Jump{1n,blank(a,n,c,X.low(X.index(a))),X.held(X.front(a),1n)} : W.Flow}:
  +xs = X.front(a)
  +b = X.low(X.index(a))
  +ls = X.saved(a,n,c)
  +goal : W.Flow = W.Jump{1n,blank(a,n,c,b),X.held(xs,1n)}
  %Equal.sym(W.Flow,X.began(X.inputs(a,n,c),m),X.run(X.copied(a,n,c),xs),X.prefixed(a,n,c,m)) :
    {X.locate(_,m) == goal : W.Flow}
  %Equal.sym(W.Flow,X.ran(T.ns_prepare(),X.run(X.copied(a,n,c),xs),m),X.run(ls,xs),X.prepared(a,n,c,m)) :
    {X.ran(T.ns_empty(),X.ran(T.ns_past(),X.ran(T.ns_sign(),_,m),m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,X.ran(T.ns_sign(),X.run(ls,xs),m),X.result(ls,b,xs),X.signed(a,n,c,m)) :
    {X.ran(T.ns_empty(),X.ran(T.ns_past(),_,m),m) == goal : W.Flow}
  rejected(a,n,c,b,m,absent)

# The depth-one jump skips both the row load and every slice check.
def skipped(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat,
            absent: {missing(n,X.index(a)) == True{} : Bool}) ->
  {X.slice(X.inputs(a,n,c),m) == X.run(blank(a,n,c,X.low(X.index(a))),X.front(a)) : W.Flow}:
  +xs = X.front(a)
  +ls = blank(a,n,c,X.low(X.index(a)))
  %Equal.sym(W.Flow,X.locate(X.began(X.inputs(a,n,c),m),m),W.Jump{1n,ls,X.held(xs,1n)},jumped(a,n,c,m,absent)) :
    {W.leave(X.ran(T.ns_pack(),X.ran(T.ns_span(),X.ran(T.ns_text(),X.ran(T.ns_row(),W.leave(_),m),m),m),m)) ==
     X.run(ls,xs) : W.Flow}
  {==}

def moved(a: X.Args,n: N.Context,c: P.Cursor,b: Bool) -> W.Locals:
  X.moved(blank(a,n,c,b),literal())

def added(+a: X.Args,+n: N.Context,+c: P.Cursor,+b: Bool,+m: Nat) ->
  {X.ran(T.ns_add(),X.run(blank(a,n,c,b),X.front(a)),m) ==
   W.Run{moved(a,n,c,b),W.EmptyStack{},W.text_state(X.add(X.front(a),X.value(literal())),2n,X.base())} : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def joined(+a: X.Args,+n: N.Context,absent: {missing(n,X.index(a)) == True{} : Bool}) ->
  {X.add(X.front(a),X.source(n,X.index(a))) == X.buffer(X.front(a)) : S.Value}:
  +xs = X.front(a)
  %Equal.sym(S.Value,X.source(n,X.index(a)),X.value(literal()),agrees(n,X.index(a),absent)) :
    {X.add(xs,_) == X.buffer(xs) : S.Value}
  %F.empty(xs) : {X.buffer(S.concat(xs,Nil{})) == X.buffer(_) : S.Value}
  {==}

# A zero-length append preserves the bytes and advances the revision.
def copied(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat,
           +absent: {missing(n,X.index(a)) == True{} : Bool}) ->
  {X.append(X.inputs(a,n,c),m) ==
   W.Run{moved(a,n,c,X.low(X.index(a))),W.EmptyStack{},X.held(X.front(a),2n)} : W.Flow}:
  +i = X.index(a)
  +b = X.low(i)
  +xs = X.front(a)
  +ls = moved(a,n,c,b)
  +start = X.run(blank(a,n,c,b),xs)
  +next : W.Flow = W.Run{ls,W.EmptyStack{},W.text_state(X.add(xs,X.value(literal())),2n,X.base())}
  +goal : W.Flow = W.Run{ls,W.EmptyStack{},X.held(xs,2n)}
  %Equal.sym(W.Flow,X.slice(X.inputs(a,n,c),m),start,skipped(a,n,c,m,absent)) :
    {X.ran(T.ns_add(),_,m) == goal : W.Flow}
  %Equal.sym(W.Flow,X.ran(T.ns_add(),start,m),next,added(a,n,c,b,m)) : {_ == goal : W.Flow}
  %agrees(n,i,absent) : {W.Run{ls,W.EmptyStack{},W.text_state(X.add(xs,_),2n,X.base())} == goal : W.Flow}
  %Equal.sym(S.Value,X.add(xs,X.source(n,i)),X.buffer(xs),joined(a,n,absent)) :
    {W.Run{ls,W.EmptyStack{},W.text_state(_,2n,X.base())} == goal : W.Flow}
  {==}

def last(+a: X.Args,n: N.Context,c: P.Cursor,b: Bool) -> W.Locals:
  X.moved(W.SetAt{13n,W.Frame{0n},moved(a,n,c,b)},X.right(a))

def suffixed(+a: X.Args,+n: N.Context,+c: P.Cursor,+b: Bool,+m: Nat) ->
  {X.ran(T.ns_suffix(),W.Run{moved(a,n,c,b),W.EmptyStack{},X.held(X.front(a),2n)},m) ==
   W.Run{last(a,n,c,b),W.EmptyStack{},W.text_state(X.add(X.front(a),S.view(X.back(a))),3n,X.base())} : W.Flow}:
  match a b:
    case X.Words{p,left,i,s,right} True{}: {==}
    case X.Words{p,left,i,s,right} False{}: {==}

def text(+a: X.Args) -> List<&2,Nat>:
  S.concat(X.front(a),X.back(a))

def complete(+a: X.Args,+n: N.Context,+c: P.Cursor,+b: Bool,+m: Nat) ->
  {X.ran(T.ns_suffix(),W.Run{moved(a,n,c,b),W.EmptyStack{},X.held(X.front(a),2n)},m) ==
   W.Run{last(a,n,c,b),W.EmptyStack{},X.held(text(a),3n)} : W.Flow}:
  +ys = X.back(a)
  +xs = X.front(a)
  +begin : W.Flow = W.Run{moved(a,n,c,b),W.EmptyStack{},X.held(xs,2n)}
  +ls = last(a,n,c,b)
  %D.fragment(ys) : {X.ran(T.ns_suffix(),begin,m) ==
    W.Run{ls,W.EmptyStack{},X.held(S.concat(xs,_),3n)} : W.Flow}
  %C.whole(ys) : {X.ran(T.ns_suffix(),begin,m) ==
    W.Run{ls,W.EmptyStack{},W.text_state(S.apply(~S.splice,X.buffer(xs),_),3n,X.base())} : W.Flow}
  suffixed(a,n,c,b,m)

def saved(a: X.Args,n: N.Context,c: P.Cursor,b: Bool) -> W.Locals:
  W.SetAt{11n,W.Frame{0n},last(a,n,c,b)}

def forwarded(+a: X.Args,+n: N.Context,+c: P.Cursor,+b: Bool,+m: Nat) ->
  {X.ran(T.ns_args(),W.Run{last(a,n,c,b),W.EmptyStack{},X.held(text(a),3n)},m) ==
   W.Run{saved(a,n,c,b),X.stack(n,c),X.held(text(a),3n)} : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def fallback(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat,
             +absent: {missing(n,X.index(a)) == True{} : Bool}) ->
  {X.send(X.inputs(a,n,c),m) ==
   W.Run{saved(a,n,c,X.low(X.index(a))),X.stack(n,c),X.held(text(a),3n)} : W.Flow}:
  +b = X.low(X.index(a))
  +prefix : W.Flow = W.Run{moved(a,n,c,b),W.EmptyStack{},X.held(X.front(a),2n)}
  +next : W.Flow = W.Run{last(a,n,c,b),W.EmptyStack{},X.held(text(a),3n)}
  +goal : W.Flow = W.Run{saved(a,n,c,b),X.stack(n,c),X.held(text(a),3n)}
  %Equal.sym(W.Flow,X.append(X.inputs(a,n,c),m),prefix,copied(a,n,c,m,absent)) :
    {X.ran(T.ns_args(),X.ran(T.ns_suffix(),_,m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,X.ran(T.ns_suffix(),prefix,m),next,complete(a,n,c,b,m)) :
    {X.ran(T.ns_args(),_,m) == goal : W.Flow}
  forwarded(a,n,c,b,m)

# The two signed tests select the locals and message that actually
# reach parse_error. A token inside the table still has to satisfy
# every premise of the checked in-range path.
def locals(+a: X.Args,+n: N.Context,+c: P.Cursor,b: Bool) -> W.Locals:
  Bool.pick(W.Locals,b,saved(a,n,c,X.low(X.index(a))),X.final(a,n,c))

def bytes(+a: X.Args,n: N.Context,b: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,b,text(a),X.full(a,n))

def final(+a: X.Args,+n: N.Context,c: P.Cursor) -> W.Locals:
  locals(a,n,c,missing(n,X.index(a)))

def full(+a: X.Args,+n: N.Context) -> List<&2,Nat>:
  bytes(a,n,missing(n,X.index(a)))

def named(+n: N.Context,+i: Nat,first: {X.low(i) == False{} : Bool},last: {X.high(n,i) == False{} : Bool},
          +ok: {Bool.and(Nat.is_lt(i,S.rows(N.tokens(n))),K.fits(X.entry(n,i),S.count(I.data(n)))) == True{} : Bool}) ->
  X.NamedToken(n,i):
  +hit = Nat.is_lt(i,S.rows(N.tokens(n)))
  +size = S.count(I.data(n))
  +r = X.entry(n,i)
  +a = Nat.is_le(K.start(r),K.stop(r))
  +b = Nat.is_le(K.stop(r),size)
  +span : {Bool.and(a,b) == True{} : Bool} = R.tail(hit,K.fits(r,size),ok)
  (first,last,R.head(hit,K.fits(r,size),ok),R.head(a,b,span),R.tail(a,b,span))

def selected(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat,+neg: Bool,+past: Bool,
             first: {X.low(X.index(a)) == neg : Bool},last: {X.high(n,X.index(a)) == past : Bool},
             ok: {Bool.or(Bool.or(neg,past),Bool.and(Nat.is_lt(X.index(a),S.rows(N.tokens(n))),
                  K.fits(X.entry(n,X.index(a)),S.count(I.data(n))))) == True{} : Bool}) ->
  {X.send(X.inputs(a,n,c),m) ==
   W.Run{locals(a,n,c,Bool.or(neg,past)),X.stack(n,c),X.held(bytes(a,n,Bool.or(neg,past)),3n)} : W.Flow}:
  match neg past:
    case True{} _:
      fallback(a,n,c,m,%Equal.sym(Bool,X.low(X.index(a)),True{},first) :
        {Bool.or(_,X.high(n,X.index(a))) == True{} : Bool} {==})
    case False{} True{}:
      fallback(a,n,c,m,%Equal.sym(Bool,X.low(X.index(a)),False{},first) :
        {Bool.or(_,X.high(n,X.index(a))) == True{} : Bool} last)
    case False{} False{}:
      X.passed(a,n,c,m,named(n,X.index(a),first,last,ok))

def passed(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat,ok: valid(n,X.index(a))) ->
  {X.send(X.inputs(a,n,c),m) == W.Run{final(a,n,c),X.stack(n,c),X.held(full(a,n),3n)} : W.Flow}:
  selected(a,n,c,m,X.low(X.index(a)),X.high(n,X.index(a)),{==},{==},ok)

def restored(+a: X.Args,+n: N.Context,+c: P.Cursor,+b: Bool,+sign: Bool) ->
  {W.get(Bool.pick(W.Locals,b,saved(a,n,c,sign),X.final(a,n,c)),12n) == W.Listed{W.ListChannels{}} : W.Slot} &
  {W.get(Bool.pick(W.Locals,b,saved(a,n,c,sign),X.final(a,n,c)),10n) == W.Listed{W.ListChannels{}} : W.Slot} &
  {W.get(Bool.pick(W.Locals,b,saved(a,n,c,sign),X.final(a,n,c)),9n) == W.Frame{0n} : W.Slot}:
  match b sign:
    case True{} True{}: ({==},{==},{==})
    case True{} False{}: ({==},{==},{==})
    case False{} _: ({==},{==},{==})

# A present row with invalid bounds is a different case. The span
# guard traps before the second append and before parse_error.
def invalid(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat,
            low: {X.low(X.index(a)) == False{} : Bool},high: {X.high(n,X.index(a)) == False{} : Bool},
            +hit: {Nat.is_lt(X.index(a),S.rows(N.tokens(n))) == True{} : Bool},
            bad: {X.outside(n,X.index(a)) == True{} : Bool}) ->
  {X.slice(X.inputs(a,n,c),m) == W.Trap{} : W.Flow}:
  +loaded = X.run(X.bounds(a,n,c),X.front(a))
  +outside = X.outside(n,X.index(a))
  %Equal.sym(W.Flow,X.rows(X.inputs(a,n,c),m),loaded,X.read(a,n,c,m,low,high,hit)) :
    {W.leave(X.ran(T.ns_pack(),X.ran(T.ns_span(),_,m),m)) == W.Trap{} : W.Flow}
  %Equal.sym(W.Flow,X.ran(T.ns_span(),loaded,m),Bool.pick(W.Flow,outside,W.Trap{},loaded),X.checked(a,n,c,m)) :
    {W.leave(X.ran(T.ns_pack(),_,m)) == W.Trap{} : W.Flow}
  %Equal.sym(Bool,outside,True{},bad) :
    {W.leave(X.ran(T.ns_pack(),Bool.pick(W.Flow,_,W.Trap{},loaded),m)) == W.Trap{} : W.Flow}
  {==}

def rejected_span(+a: Bool,+b: Bool,bad: {Bool.and(a,b) == False{} : Bool}) ->
  {Bool.or(Bool.not(a),Bool.not(b)) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,b,False{},bad) : {Bool.not(_) == True{} : Bool}
      {==}

def outside(+n: N.Context,+i: Nat,bad: {K.fits(X.entry(n,i),S.count(I.data(n))) == False{} : Bool}) ->
  {X.outside(n,i) == True{} : Bool}:
  +a = K.start(X.entry(n,i))
  +b = K.stop(X.entry(n,i))
  +size = S.count(I.data(n))
  %Equal.sym(Bool,W.greater(a,b),Bool.not(Nat.is_le(a,b)),B.greater(a,b)) :
    {Bool.or(_,W.greater(b,size)) == True{} : Bool}
  %Equal.sym(Bool,W.greater(b,size),Bool.not(Nat.is_le(b,size)),B.greater(b,size)) :
    {Bool.or(Bool.not(Nat.is_le(a,b)),_) == True{} : Bool}
  rejected_span(Nat.is_le(a,b),Nat.is_le(b,size),bad)

def faulty(+n: N.Context,+i: Nat,low: {X.low(i) == False{} : Bool},high: {X.high(n,i) == False{} : Bool},
           hit: {Nat.is_lt(i,S.rows(N.tokens(n))) == True{} : Bool},
           bad: {K.fits(X.entry(n,i),S.count(I.data(n))) == False{} : Bool}) ->
  {X.source(n,i) == S.Fault{} : S.Value}:
  +text = I.data(n)
  +rows = N.tokens(n)
  +fit = K.fits(X.entry(n,i),S.count(text))
  +inside = Nat.is_lt(i,S.rows(rows))
  +spell : S.Value = S.Good{K.answer(text,rows,i)}
  %Equal.sym(S.Value,X.source(n,i),K.expected(text,rows,i),X.origin(n,i)) : {_ == S.Fault{} : S.Value}
  %Equal.sym(Bool,missing(n,i),False{},
    %Equal.sym(Bool,X.low(i),False{},low) : {Bool.or(_,X.high(n,i)) == False{} : Bool} high) :
    {S.within(Bool.or(_,Bool.and(inside,fit)),spell) == S.Fault{} : S.Value}
  %Equal.sym(Bool,inside,True{},hit) : {S.within(Bool.and(_,fit),spell) == S.Fault{} : S.Value}
  %Equal.sym(Bool,fit,False{},bad) : {S.within(_,spell) == S.Fault{} : S.Value}
  {==}

# A malformed range in the same row faults in both readings.
def denied(+a: X.Args,+n: N.Context,+c: P.Cursor,+m: Nat,
           +low: {X.low(X.index(a)) == False{} : Bool},+high: {X.high(n,X.index(a)) == False{} : Bool},
           +hit: {Nat.is_lt(X.index(a),S.rows(N.tokens(n))) == True{} : Bool},
           +bad: {K.fits(X.entry(n,X.index(a)),S.count(I.data(n))) == False{} : Bool}) ->
  {X.source(n,X.index(a)) == S.Fault{} : S.Value} & {X.slice(X.inputs(a,n,c),m) == W.Trap{} : W.Flow}:
  (faulty(n,X.index(a),low,high,hit,bad),invalid(a,n,c,m,low,high,hit,outside(n,X.index(a),bad)))
