import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticSites.bend as N
import ./DiagnosticMessage.bend as D
import ./DiagnosticToken.bend as I
import ./DiagnosticSplice.bend as M
import ./DiagnosticQuote.bend as Q
import ./Target.bend as T

# Rebind the three inputs from their live slots. No earlier version
# of these locals can serve as an argument to the inlined token_text.
def bring(+ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.get(ls,24n),W.SetAt{0n,W.get(ls,0n),W.SetAt{15n,W.get(ls,15n),ls}}}

def keep(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: W.Run{bring(ls),W.EmptyStack{},st}
    case _: W.Trap{}

def base(fields: W.Slot) -> W.State:
  W.Copying{W.Saved{},72n,fields}

def entered(+rev: Nat,c: N.Context,tok: Nat,ls: W.Locals,xs: List<&2,Nat>,fields: W.Slot) -> W.Flow:
  Q.entry(I.after(c,tok,ls),xs,1n+rev,base(fields))

def opened(c: N.Context,tok: Nat,ls: W.Locals,xs: List<&2,Nat>) -> W.Locals:
  W.SetAt{15n,W.Frame{0n},Q.locals(25n,xs,I.after(c,tok,ls))}

def first(f: W.Flow,m: Nat) -> W.Flow:
  keep(Q.execute(T.tick_left(),f,m))

def started(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot,+m: Nat) ->
  {first(entered(rev,c,tok,ls,xs,fields),m) ==
   I.run(rev,I.after(c,tok,opened(c,tok,ls,xs)),S.append(xs,96n),fields) : W.Flow}:
  +entry = entered(rev,c,tok,ls,xs,fields)
  +next = I.run(rev,I.after(c,tok,opened(c,tok,ls,xs)),S.append(xs,96n),fields)
  +ini = I.after(c,tok,ls)
  %Equal.sym(W.Flow,Q.execute(T.tick_left(),entry,m),Q.finish(25n,xs,ini,1n+rev,base(fields)),
    Q.opening(xs,ini,1n+rev,base(fields),m,{==})) : {keep(_) == next : W.Flow}
  {==}

def inside(f: W.Flow,+m: Nat) -> W.Flow:
  M.execute(first(f,m),m)

def text(c: N.Context,tok: Nat,xs: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(S.append(xs,96n),M.bytes(c,tok))

def next(+c: N.Context,+tok: Nat,ls: W.Locals,xs: List<&2,Nat>) -> W.Locals:
  I.locals(c,tok,opened(c,tok,ls,xs))

def written(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot,+m: Nat,word: M.SpellingRange(c,tok)) ->
  {inside(entered(rev,c,tok,ls,xs,fields),m) == Q.entry(next(c,tok,ls,xs),text(c,tok,xs),3n+rev,base(fields)) : W.Flow}:
  +entry = entered(rev,c,tok,ls,xs,fields)
  +live = opened(c,tok,ls,xs)
  +heading = S.append(xs,96n)
  %Equal.sym(W.Flow,first(entry,m),I.run(rev,I.after(c,tok,live),heading,fields),started(rev,c,tok,ls,xs,fields,m)) :
    {M.execute(_,m) == Q.entry(next(c,tok,ls,xs),text(c,tok,xs),3n+rev,base(fields)) : W.Flow}
  M.recorded(rev,c,tok,live,heading,fields,m,word)

def execute(f: W.Flow,+m: Nat) -> W.Flow:
  D.ran(T.labelled(),Q.execute(T.tick_right(),inside(f,m),m),m)

def bytes(c: N.Context,tok: Nat,xs: List<&2,Nat>) -> List<&2,Nat>:
  S.append(text(c,tok,xs),96n)

def marked(+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>) -> W.Locals:
  W.SetAt{21n,W.Flag{True{}},W.SetAt{15n,W.Frame{0n},Q.locals(24n,text(c,tok,xs),next(c,tok,ls,xs))}}

def said(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot,+m: Nat,word: M.SpellingRange(c,tok)) ->
  {execute(entered(rev,c,tok,ls,xs,fields),m) == Q.entry(marked(c,tok,ls,xs),bytes(c,tok,xs),4n+rev,base(fields)) : W.Flow}:
  +entry = entered(rev,c,tok,ls,xs,fields)
  +goal = Q.entry(marked(c,tok,ls,xs),bytes(c,tok,xs),4n+rev,base(fields))
  +live = next(c,tok,ls,xs)
  +ys = text(c,tok,xs)
  +view = Q.entry(live,ys,3n+rev,base(fields))
  %Equal.sym(W.Flow,inside(entry,m),view,written(rev,c,tok,ls,xs,fields,m,word)) :
    {D.ran(T.labelled(),Q.execute(T.tick_right(),_,m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,Q.execute(T.tick_right(),view,m),Q.finish(24n,ys,live,3n+rev,base(fields)),
    Q.closing(ys,live,3n+rev,base(fields),m,{==})) : {D.ran(T.labelled(),_,m) == goal : W.Flow}
  {==}
