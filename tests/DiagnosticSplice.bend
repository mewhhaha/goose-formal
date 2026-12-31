import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Token.bend as K
import ./TokenMachine.bend as M
import ./Packing.bend as P
import ./Bounds.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticMessage.bend as D
import ./DiagnosticToken.bend as I
import ./TokenSource.bend as Q
import ./Target.bend as T

# The spelling comes from the independently captured token_text.
# Its source start and end are signed byte offsets, widened to words.
def source(+c: N.Context,tok: Nat) -> S.Value:
  G.eval(Q.tree(),Q.inputs(I.data(c),N.tokens(c),I.index(tok)),S.Exact{})

def origin(+c: N.Context,+tok: Nat) ->
  {source(c,tok) == K.expected(I.data(c),N.tokens(c),I.index(tok)) : S.Value}:
  K.branches(I.sign(tok),I.high(c,tok),I.data(c),I.entry(c,tok),Nat.is_lt(I.index(tok),S.rows(N.tokens(c))))

def ordered(+r: List<&2,Nat>,n: Nat) -> Type:
  {Nat.is_le(K.start(r),K.stop(r)) == True{} : Bool} & {Nat.is_le(K.stop(r),n) == True{} : Bool}

def sized(+r: List<&2,Nat>,+n: Nat,order: ordered(r,n)) -> {K.fits(r,n) == True{} : Bool}:
  (ok,in_bounds) = order
  %Equal.sym(Bool,Nat.is_le(K.start(r),K.stop(r)),True{},ok) :
    {Bool.and(_,Nat.is_le(K.stop(r),n)) == True{} : Bool}
  in_bounds

def named(+c: N.Context,+tok: Nat,
          low: {I.sign(tok) == False{} : Bool},high: {I.high(c,tok) == False{} : Bool},
          hit: {Nat.is_lt(I.index(tok),S.rows(N.tokens(c))) == True{} : Bool},
          fit: {K.fits(I.entry(c,tok),S.count(I.data(c))) == True{} : Bool}) ->
  {source(c,tok) == S.Good{K.span(I.data(c),I.entry(c,tok))} : S.Value}:
  +entry = I.entry(c,tok)
  +text = I.data(c)
  +fit_row = K.fits(entry,S.count(text))
  +inside = Nat.is_lt(I.index(tok),S.rows(N.tokens(c)))
  +goal : S.Value = S.Good{K.span(text,entry)}
  %Equal.sym(S.Value,source(c,tok),K.expected(text,N.tokens(c),I.index(tok)),origin(c,tok)) : {_ == goal : S.Value}
  +neg = I.sign(tok)
  +past = I.high(c,tok)
  %Equal.sym(Bool,Bool.or(neg,past),False{},
    %Equal.sym(Bool,neg,False{},low) : {Bool.or(_,past) == False{} : Bool} high) :
    {S.within(Bool.or(_,Bool.and(inside,fit_row)),
      S.Good{Bool.pick(S.Atom,_,S.View{0n,0n,Nil{}},K.span(text,entry))}) == goal : S.Value}
  %Equal.sym(Bool,inside,True{},hit) : {S.within(Bool.and(_,fit_row),goal) == goal : S.Value}
  %Equal.sym(Bool,fit_row,True{},fit) : {S.within(_,goal) == goal : S.Value}
  {==}

def implied(+a: Nat,+b: Nat,p: {Nat.is_le(a,b) == True{} : Bool}) -> {W.greater(a,b) == False{} : Bool}:
  %Equal.sym(Bool,W.greater(a,b),Bool.not(Nat.is_le(a,b)),P.greater(a,b)) : {_ == False{} : Bool}
  %Equal.sym(Bool,Nat.is_le(a,b),True{},p) : {Bool.not(_) == False{} : Bool}
  {==}

def within(+c: N.Context,+tok: Nat,order: ordered(I.entry(c,tok),S.count(I.data(c)))) ->
  {I.outside(c,tok) == False{} : Bool}:
  (ok,end) = order
  +a = K.start(I.entry(c,tok))
  +b = K.stop(I.entry(c,tok))
  +n = S.count(I.data(c))
  %Equal.sym(Bool,W.greater(a,b),False{},implied(a,b,ok)) : {Bool.or(_,W.greater(b,n)) == False{} : Bool}
  implied(b,n,end)

def width(+a: Nat,+b: Nat,ok: {Nat.is_le(a,b) == True{} : Bool}) -> M.Difference(a,b):
  M.exact(a,b,%Equal.sym(Bool,Nat.is_le(a,b),True{},ok) : A.Truth(_) Unit{})

def packed(+r: List<&2,Nat>,exact: M.Difference(K.start(r),K.stop(r))) ->
  {Nat.add(K.start(r),I.len(r)) == K.stop(r) : Nat}:
  (len,sum) = exact
  sum

def safe(+c: N.Context,+tok: Nat,order: ordered(I.entry(c,tok),S.count(I.data(c)))) -> {I.fits(c,tok) == True{} : Bool}:
  (ok,end) = order
  +r = I.entry(c,tok)
  +a = K.start(r)
  +b = K.stop(r)
  %Equal.sym(Nat,Nat.add(a,I.len(r)),b,packed(r,width(a,b,ok))) :
    {Nat.is_le(_,S.count(I.data(c))) == True{} : Bool}
  end

def bytes(+c: N.Context,+tok: Nat) -> List<&2,Nat>:
  +r = I.entry(c,tok)
  S.take_bytes(Nat.sub(K.stop(r),K.start(r)),S.drop_bytes(K.start(r),I.data(c)))

def same(+c: N.Context,+tok: Nat,exact: M.Difference(K.start(I.entry(c,tok)),K.stop(I.entry(c,tok)))) ->
  {W.result(W.Push{I.view(c,tok),W.EmptyStack{}}) == S.Good{K.span(I.data(c),I.entry(c,tok))} : S.Value}:
  (len,sum) = exact
  +r = I.entry(c,tok)
  %Equal.sym(Nat,I.len(r),Nat.sub(K.stop(r),K.start(r)),len) :
    {S.Good{S.View{K.start(r),_,I.data(c)}} == S.Good{K.span(I.data(c),r)} : S.Value}
  {==}

def spelling(+c: N.Context,+tok: Nat,exact: M.Difference(K.start(I.entry(c,tok)),K.stop(I.entry(c,tok))),
             fit: {I.fits(c,tok) == True{} : Bool}) ->
  {S.part(W.result(W.Push{I.view(c,tok),W.EmptyStack{}})) == S.Good{S.Buffer{Nil{},bytes(c,tok)}} : S.Value}:
  (len,sum) = exact
  +r = I.entry(c,tok)
  +suffix = S.drop_bytes(K.start(r),I.data(c))
  +out : S.Value = S.Good{S.Buffer{Nil{},bytes(c,tok)}}
  %Equal.sym(Bool,I.fits(c,tok),True{},fit) :
    {S.within(_,S.Good{S.Buffer{Nil{},S.take_bytes(I.len(r),suffix)}}) == out : S.Value}
  %Equal.sym(Nat,I.len(r),Nat.sub(K.stop(r),K.start(r)),len) :
    {S.Good{S.Buffer{Nil{},S.take_bytes(_,suffix)}} == out : S.Value}
  {==}

def SpellingRange(+c: N.Context,+tok: Nat) -> Type:
  {I.sign(tok) == False{} : Bool} & {I.high(c,tok) == False{} : Bool} &
  {Nat.is_ge(I.index(tok),S.rows(N.tokens(c))) == False{} : Bool} &
  {Nat.is_lt(I.index(tok),S.rows(N.tokens(c))) == True{} : Bool} &
  {Nat.is_le(K.start(I.entry(c,tok)),K.stop(I.entry(c,tok))) == True{} : Bool} &
  {Nat.is_le(K.stop(I.entry(c,tok)),S.count(I.data(c))) == True{} : Bool}

def check(+c: N.Context,+tok: Nat,+first: {I.sign(tok) == False{} : Bool},+last: {I.high(c,tok) == False{} : Bool},
          +hit: {Nat.is_lt(I.index(tok),S.rows(N.tokens(c))) == True{} : Bool},
          +ok: {Nat.is_le(K.start(I.entry(c,tok)),K.stop(I.entry(c,tok))) == True{} : Bool},
          +end: {Nat.is_le(K.stop(I.entry(c,tok)),S.count(I.data(c))) == True{} : Bool}) ->
  {W.result(W.Push{I.view(c,tok),W.EmptyStack{}}) == source(c,tok) : S.Value}:
  +r = I.entry(c,tok)
  %Equal.sym(S.Value,source(c,tok),S.Good{K.span(I.data(c),r)},
    named(c,tok,first,last,hit,sized(r,S.count(I.data(c)),(ok,end)))) :
    {W.result(W.Push{I.view(c,tok),W.EmptyStack{}}) == _ : S.Value}
  same(c,tok,width(K.start(r),K.stop(r),ok))

def consumed(+c: N.Context,+tok: Nat,+xs: List<&2,Nat>) -> S.Value:
  S.apply(~S.splice,S.Good{S.Buffer{Nil{},xs}},S.part(source(c,tok)))

def follows(+c: N.Context,+tok: Nat,+xs: List<&2,Nat>,word: SpellingRange(c,tok)) ->
  {I.value(c,tok,xs) == consumed(c,tok,xs) : S.Value}:
  (low,high,below,hit,ok,end) = word
  %check(c,tok,low,high,hit,ok,end) :
    {I.value(c,tok,xs) == S.apply(~S.splice,S.Good{S.Buffer{Nil{},xs}},S.part(_)) : S.Value}
  {==}

def called(f: W.Flow,+m: Nat) -> W.Flow:
  D.ran(T.empty_id(),D.ran(T.past_id(),D.ran(T.neg_id(),D.ran(T.prepare_id(),f,m),m),m),m)

def saved(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,
          low: {I.sign(tok) == False{} : Bool},high: {I.high(c,tok) == False{} : Bool}) ->
  {called(I.run(rev,I.after(c,tok,ls),xs,base),m) == W.Jump{0n,I.number(c,tok,ls),I.state(rev,xs,base)} : W.Flow}:
  +begin = I.run(rev,I.after(c,tok,ls),xs,base)
  +live = I.ready(c,tok,ls)
  +ready = I.run(rev,live,xs,base)
  +end = I.number(c,tok,ls)
  +goal : W.Flow = W.Jump{0n,end,I.state(rev,xs,base)}
  %Equal.sym(W.Flow,D.ran(T.prepare_id(),begin,m),ready,I.prepared(rev,c,tok,ls,xs,base,m)) :
    {D.ran(T.empty_id(),D.ran(T.past_id(),D.ran(T.neg_id(),_,m),m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.neg_id(),ready,m),I.result(rev,live,I.sign(tok),xs,base),I.signed(rev,c,tok,ls,xs,base,m)) :
    {D.ran(T.empty_id(),D.ran(T.past_id(),_,m),m) == goal : W.Flow}
  %Equal.sym(Bool,I.sign(tok),False{},low) :
    {D.ran(T.empty_id(),D.ran(T.past_id(),I.result(rev,live,_,xs,base),m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.past_id(),I.result(rev,live,False{},xs,base),m),I.result(rev,end,I.high(c,tok),xs,base),
    I.tested(rev,c,tok,ls,xs,base,m)) :
    {D.ran(T.empty_id(),_,m) == goal : W.Flow}
  %Equal.sym(Bool,I.high(c,tok),False{},high) : {D.ran(T.empty_id(),I.result(rev,end,_,xs,base),m) == goal : W.Flow}
  {==}

def got(f: W.Flow,+m: Nat) -> W.Flow:
  D.ran(T.text_id(),D.ran(T.row_id(),W.leave(called(f,m)),m),m)

def read(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,
         low: {I.sign(tok) == False{} : Bool},high: {I.high(c,tok) == False{} : Bool},
         below: {Nat.is_ge(I.index(tok),S.rows(N.tokens(c))) == False{} : Bool},
         hit: {Nat.is_lt(I.index(tok),S.rows(N.tokens(c))) == True{} : Bool}) ->
  {got(I.run(rev,I.after(c,tok,ls),xs,base),m) == I.run(rev,I.bounds(c,tok,ls),xs,base) : W.Flow}:
  +entry = I.run(rev,I.after(c,tok,ls),xs,base)
  +here = I.number(c,tok,ls)
  +run = I.run(rev,here,xs,base)
  +ge = Nat.is_ge(I.index(tok),S.rows(N.tokens(c)))
  +lt = Nat.is_lt(I.index(tok),S.rows(N.tokens(c)))
  +found = I.run(rev,I.found(c,tok,ls),xs,base)
  +inside = Bool.pick(W.Flow,lt,found,W.Trap{})
  +goal = I.run(rev,I.bounds(c,tok,ls),xs,base)
  %Equal.sym(W.Flow,called(entry,m),W.Jump{0n,here,I.state(rev,xs,base)},saved(rev,c,tok,ls,xs,base,m,low,high)) :
    {D.ran(T.text_id(),D.ran(T.row_id(),W.leave(_),m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.row_id(),run,m),Bool.pick(W.Flow,ge,W.Trap{},inside),I.inside(rev,c,tok,ls,xs,base,m)) :
    {D.ran(T.text_id(),_,m) == goal : W.Flow}
  %Equal.sym(Bool,ge,False{},below) : {D.ran(T.text_id(),Bool.pick(W.Flow,_,W.Trap{},inside),m) == goal : W.Flow}
  %Equal.sym(Bool,lt,True{},hit) : {D.ran(T.text_id(),Bool.pick(W.Flow,_,found,W.Trap{}),m) == goal : W.Flow}
  I.loaded(rev,c,tok,ls,xs,base,m)

def returned(f: W.Flow,+m: Nat) -> W.Flow:
  W.leave(D.ran(T.pack_id(),D.ran(T.span_id(),got(f,m),m),m))

def viewed(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,word: SpellingRange(c,tok)) ->
  {returned(I.run(rev,I.after(c,tok,ls),xs,base),m) == I.run(rev,I.packed(c,tok,ls),xs,base) : W.Flow}:
  (low,high,below,hit,+ok,end) = word
  +end : {Nat.is_le(K.stop(I.entry(c,tok)),S.count(I.data(c))) == True{} : Bool} = end
  +entry = I.run(rev,I.after(c,tok,ls),xs,base)
  +bounds = I.run(rev,I.bounds(c,tok,ls),xs,base)
  +pass : W.Flow = W.Jump{0n,I.packed(c,tok,ls),I.state(rev,xs,base)}
  +goal = I.run(rev,I.packed(c,tok,ls),xs,base)
  %Equal.sym(W.Flow,got(entry,m),bounds,read(rev,c,tok,ls,xs,base,m,low,high,below,hit)) :
    {W.leave(D.ran(T.pack_id(),D.ran(T.span_id(),_,m),m)) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.span_id(),bounds,m),Bool.pick(W.Flow,I.outside(c,tok),W.Trap{},bounds),
    I.checked(rev,c,tok,ls,xs,base,m)) : {W.leave(D.ran(T.pack_id(),_,m)) == goal : W.Flow}
  %Equal.sym(Bool,I.outside(c,tok),False{},within(c,tok,(ok,end))) :
    {W.leave(D.ran(T.pack_id(),Bool.pick(W.Flow,_,W.Trap{},bounds),m)) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.pack_id(),bounds,m),Bool.pick(W.Flow,I.fits(c,tok),pass,W.Trap{}),
    I.formed(rev,c,tok,ls,xs,base,m)) : {W.leave(_) == goal : W.Flow}
  %Equal.sym(Bool,I.fits(c,tok),True{},safe(c,tok,(ok,end))) :
    {W.leave(Bool.pick(W.Flow,_,pass,W.Trap{})) == goal : W.Flow}
  {==}

def value(+c: N.Context,+tok: Nat,+xs: List<&2,Nat>,word: SpellingRange(c,tok)) ->
  {consumed(c,tok,xs) == S.Good{S.Buffer{Nil{},S.concat(xs,bytes(c,tok))}} : S.Value}:
  (low,high,below,hit,+ok,end) = word
  +end : {Nat.is_le(K.stop(I.entry(c,tok)),S.count(I.data(c))) == True{} : Bool} = end
  +r = I.entry(c,tok)
  +v = W.result(W.Push{I.view(c,tok),W.EmptyStack{}})
  +buffer : S.Value = S.Good{S.Buffer{Nil{},xs}}
  +goal : S.Value = S.Good{S.Buffer{Nil{},S.concat(xs,bytes(c,tok))}}
  %check(c,tok,low,high,hit,ok,end) : {S.apply(~S.splice,buffer,S.part(_)) == goal : S.Value}
  %Equal.sym(S.Value,S.part(v),S.Good{S.Buffer{Nil{},bytes(c,tok)}},
    spelling(c,tok,width(K.start(r),K.stop(r),ok),safe(c,tok,(ok,end)))) :
    {S.apply(~S.splice,buffer,_) == goal : S.Value}
  {==}

def execute(f: W.Flow,+m: Nat) -> W.Flow:
  D.ran(T.add_id(),returned(f,m),m)

def result(+rev: Nat,+c: N.Context,+tok: Nat,ls: W.Locals,xs: List<&2,Nat>,base: W.Slot) -> W.Flow:
  +buf : S.Value = S.Good{S.Buffer{Nil{},S.concat(xs,bytes(c,tok))}}
  W.Run{I.locals(c,tok,ls),W.EmptyStack{},W.text_state(buf,3n+rev,W.Copying{W.Saved{},72n,base})}

def recorded(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,word: SpellingRange(c,tok)) ->
  {execute(I.run(rev,I.after(c,tok,ls),xs,base),m) == result(rev,c,tok,ls,xs,base) : W.Flow}:
  (+low,+high,+below,+hit,+ok,end) = word
  +end : {Nat.is_le(K.stop(I.entry(c,tok)),S.count(I.data(c))) == True{} : Bool} = end
  +begin = I.run(rev,I.after(c,tok,ls),xs,base)
  +view = I.run(rev,I.packed(c,tok,ls),xs,base)
  +out = I.locals(c,tok,ls)
  +base_state : W.State = W.Copying{W.Saved{},72n,base}
  +goal = result(rev,c,tok,ls,xs,base)
  %Equal.sym(W.Flow,returned(begin,m),view,viewed(rev,c,tok,ls,xs,base,m,(low,high,below,hit,ok,end))) :
    {D.ran(T.add_id(),_,m) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.add_id(),view,m),W.Run{out,W.EmptyStack{},W.text_state(I.value(c,tok,xs),3n+rev,base_state)},
    I.appended(rev,c,tok,ls,xs,base,m)) : {_ == goal : W.Flow}
  %Equal.sym(S.Value,I.value(c,tok,xs),consumed(c,tok,xs),follows(c,tok,xs,(low,high,below,hit,ok,end))) :
    {W.Run{out,W.EmptyStack{},W.text_state(_,3n+rev,base_state)} == goal : W.Flow}
  %Equal.sym(S.Value,consumed(c,tok,xs),S.Good{S.Buffer{Nil{},S.concat(xs,bytes(c,tok))}},
    value(c,tok,xs,(low,high,below,hit,ok,end))) :
    {W.Run{out,W.EmptyStack{},W.text_state(_,3n+rev,base_state)} == goal : W.Flow}
  {==}
