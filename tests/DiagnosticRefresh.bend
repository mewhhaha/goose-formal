import Base
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E

# Both comparisons use signed i64 words. The old index can be at the
# end or greater. Its wrapping successor must separately miss the limit.
def expired(+c: P.Cursor) -> Bool:
  Cmp.is_ge(Z.compare(P.position(c),P.limit(c)))

def terminal(+c: P.Cursor) -> Type:
  {E.past(c) == True{} : Bool} & {expired(c) == True{} : Bool}

def gate() -> W.Code:
  J.emit(J.prefix(T.angle_eof()),T.angle_scan())

def body() -> W.Code:
  J.emit(J.prefix(T.angle_snap()),W.Block{gate(),T.angle_publish()})

def split() ->
  {W.Block{body(),W.End{}} == T.angle_refresh() : W.Code}:
  {==}

# parse_next clears half_angle before choosing the refresh. Its limit
# miss leaves the index and kind unchanged and skips the row load.
def limit(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,no: {E.past(c) == True{} : Bool}) ->
  {P.run(T.angle_limit(),E.run(E.locals(c,h,a),E.cleared(c,h)),m) ==
   W.Jump{0n,E.locals(c,h,a),E.cleared(c,h)} : W.Flow}:
  +ls = E.locals(c,h,a)
  +s = E.cleared(c,h)
  %no : {P.run(T.angle_limit(),E.run(ls,s),m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},E.run(ls,s)) : W.Flow}
  E.bounded(c,h,a,m)

def missed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,no: {E.past(c) == True{} : Bool}) ->
  {P.run(E.update(),E.run(E.locals(c,h,a),E.cleared(c,h)),m) ==
   W.Jump{0n,E.locals(c,h,a),E.cleared(c,h)} : W.Flow}:
  +ls = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +jump : W.Flow = W.Jump{0n,ls,s}
  tail = J.emit(J.prefix(E.load()),W.Block{E.invalid(),T.angle_hit()})
  E.sequence(J.prefix(T.angle_limit()),tail,E.run(ls,s),jump,jump,m,limit(c,h,a,m,no),{==})

def snapshot(+c: P.Cursor,h: E.Match,a: E.Args) -> W.Locals:
  W.SetAt{4n,W.Flag{False{}},W.SetAt{12n,W.Long{P.position(c)},
    W.SetAt{11n,P.table(A.current(c,0n)),W.SetAt{10n,W.Long{P.limit(c)},E.locals(c,h,a)}}}}

def locals(+c: P.Cursor,+h: E.Match,a: E.Args) -> W.Locals:
  +t = E.original(c,h)
  W.SetAt{3n,P.pointer(t,32n),W.SetAt{10n,W.Long{P.position(c)},W.SetAt{5n,P.pointer(t,8n),snapshot(c,h,a)}}}

def state(c: P.Cursor) -> W.State:
  A.state(A.current(c,0n))

def saved(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_snap(),E.run(E.locals(c,h,a),E.cleared(c,h)),m) ==
   E.run(snapshot(c,h,a),E.cleared(c,h)) : W.Flow}:
  {==}

def tested(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_eof(),E.run(snapshot(c,h,a),E.cleared(c,h)),m) ==
   Bool.pick(W.Flow,expired(c),W.Jump{0n,snapshot(c,h,a),E.cleared(c,h)},
     E.run(snapshot(c,h,a),E.cleared(c,h))) : W.Flow}:
  {==}

def skipped(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,no: {expired(c) == True{} : Bool}) ->
  {P.run(gate(),E.run(snapshot(c,h,a),E.cleared(c,h)),m) ==
   W.Jump{0n,snapshot(c,h,a),E.cleared(c,h)} : W.Flow}:
  +ls = snapshot(c,h,a)
  +s = E.cleared(c,h)
  +jump : W.Flow = W.Jump{0n,ls,s}
  E.sequence(J.prefix(T.angle_eof()),T.angle_scan(),E.run(ls,s),jump,jump,m,
    %no : {P.run(T.angle_eof(),E.run(ls,s),m) == Bool.pick(W.Flow,_,jump,E.run(ls,s)) : W.Flow}
    tested(c,h,a,m),{==})

def published(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_publish(),E.run(snapshot(c,h,a),E.cleared(c,h)),m) ==
   E.run(locals(c,h,a),state(c)) : W.Flow}:
  {==}

def refreshed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,no: {expired(c) == True{} : Bool}) ->
  {P.run(T.angle_refresh(),E.run(E.locals(c,h,a),E.cleared(c,h)),m) ==
   E.run(locals(c,h,a),state(c)) : W.Flow}:
  +start = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +ls = snapshot(c,h,a)
  +out = E.run(locals(c,h,a),state(c))
  %split() : {P.run(_,E.run(start,s),m) == out : W.Flow}
  E.block(body(),W.End{},start,s,out,out,m,
    E.sequence(J.prefix(T.angle_snap()),W.Block{gate(),T.angle_publish()},E.run(start,s),E.run(ls,s),out,m,
      saved(c,h,a,m),E.block(gate(),T.angle_publish(),ls,s,W.Jump{0n,ls,s},out,m,
        skipped(c,h,a,m,no),{==},published(c,h,a,m))),{==},{==})

def returned(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: terminal(c)) ->
  {P.run(E.next(),E.run(E.tested(c,h,a),A.state(E.original(c,h))),m) ==
   W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},locals(c,h,a)},state(c)} : W.Flow}:
  (past,done) = ok
  +start = E.run(E.tested(c,h,a),A.state(E.original(c,h)))
  +ls = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +out = locals(c,h,a)
  +st = state(c)
  +end : W.Flow = W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},out},st}
  +hit = E.run(out,st)
  +choice : W.Code = W.Block{E.update(),T.angle_refresh()}
  E.sequence(J.prefix(T.angle_next()),W.Block{choice,T.angle_return()},start,E.run(ls,s),end,m,E.advanced(c,h,a,m),
    E.block(choice,T.angle_return(),ls,s,hit,end,m,
      E.block(E.update(),T.angle_refresh(),ls,s,W.Jump{0n,ls,s},hit,m,
        missed(c,h,a,m,past),{==},refreshed(c,h,a,m,done)),{==},{==}))

def accepted(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: terminal(c)) ->
  E.matches(h) &
  {P.run(T.angle_code(),E.begin(c,h,a),m) == E.run(E.success(c,locals(c,h,a)),state(c)) : W.Flow}:
  +ls = locals(c,h,a)
  +st = state(c)
  +out = E.success(c,ls)
  E.closed(c,h,a,out,st,m,E.leave(c,h,a,out,st,m,E.finish(c,h,a,ls,st,m,returned(c,h,a,m,ok),{==}),{==}))
