import Base
import ./KeywordMachine.bend as KM
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Backedge.bend as Edge
import ./Iteration.bend as I
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Token.bend as T
import ./TokenCompare.bend as K
import ./Capture.bend as C
import ./PROOF.bend as User
import ./Goose.bend as G
import ./TokenWindow.bend as X
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

def fast(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+f: Bool) ->
  {S.choose(S.bit(a),S.bit(True{}),S.choose(S.bit(b),S.bit(True{}),S.choose(S.bit(c),S.bit(True{}),
     S.choose(S.bit(d),S.bit(True{}),S.choose(S.bit(e),S.bit(True{}),S.bit(f)))))) ==
   S.bit(L.accepted(a,b,c,d,e,f)) : S.Value}:
  match a b c d e:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def before(+args: W.Locals) -> W.Locals:
  W.SetAt{4n,W.get(args,1n),W.SetAt{3n,W.Saved{},args}}

def hit(args: W.Locals, ptr: Nat, kinds: List<&2,List<&2,Nat>>, i: Nat, v: Nat) -> W.Locals:
  +rows : W.Slot = W.Rows{ptr,32n,W.Column{30n,7n,W.Byte{},W.Unknown{}},kinds}
  W.SetAt{5n,W.Long{v},W.SetAt{7n,W.Long{i},W.SetAt{6n,rows,before(args)}}}

def eof(args: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{0n},before(args)}

def follows(+args: W.Locals, +ptr: Nat, +kinds: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +m: Nat) ->
  {KM.post(KM.flag(True{}),hit(args,ptr,kinds,i,n),m) == L.follows(S.word(n)) : S.Value}:
  %Equal.sym(S.Value,L.follows(S.word(n)),S.bit(L.accepts(n)),L.follows_ok(n)) :
    {KM.post(KM.flag(True{}),hit(args,ptr,kinds,i,n),m) == _ : S.Value}
  fast(Nat.is_eq(n,61n),Nat.is_eq(n,65n),Nat.is_eq(n,62n),Nat.is_eq(n,64n),Nat.is_eq(n,68n),Nat.is_eq(n,1n))

def decide(+hi: Cmp, +inside: Cmp, +v: Nat, +word: S.Value, +real: S.Value, +empty: S.Value,
           ok: {real == L.test(word,S.word(v)) : S.Value},
           zero: {empty == L.test(word,S.word(0n)) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(hi)),S.choose(S.bit(Cmp.is_ge(inside)),S.Fault{},
     S.choose(S.bit(Cmp.is_lt(inside)),real,S.Fault{})),empty) ==
   L.ready(word,S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.within(Cmp.is_lt(inside),S.word(v)))) : S.Value}:
  match hi inside:
    case LT{} LT{}:
      ok
    case LT{} EQ{}:
      {==}
    case LT{} GT{}:
      {==}
    case EQ{} _:
      zero
    case GT{} _:
      zero

def Target.execution(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,m):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +record = record
  +cursor = cursor
  +p = p
  +h = h
  +token = token
  +header = header
  +ahead = ahead
  +q = q
  +m = m
  +ys = L.keyword()
  +args = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q)
  +i = S.sum(64n,id,1n)
  +v = S.cell(S.row_at(kinds,i),7n)
  +ls = hit(args,ahead,kinds,i,v)
  +zero = eof(args)
  +base : W.Locals = W.shared(args)
  +f = KM.run(KM.frame(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base),m)
  +proof = KM.word(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base,m)
  +value = L.check(kind,half,X.same(data,rows,id,ys))
  +next = L.look(S.Modulo{m},id,end,kinds)
  +actual = G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Modulo{m})
  %Equal.sym(S.Value,actual,User.expr(S.Modulo{m},data,rows,id,end,kinds,kind,half),User.exact(S.Modulo{m},data,rows,id,end,kinds,kind,half)) :
    {W.run(Target.code(),args,m) == _ : S.Value}
  %proof : {W.run(Target.code(),args,m) == L.ready(_,next) : S.Value}
  decide(Z.compare(i,end),Nat.cmp(i,S.rows(kinds)),v,KM.classify(f),KM.post(f,ls,m),KM.post(f,zero,m),
    KM.compose(f,ls,m,S.word(v),follows(args,ahead,kinds,i,v,m),{==},
    %Equal.sym(S.Value,KM.classify(f),value,proof) : KM.Known(_)
    KM.known(kind,half,T.valid(data,rows,id),V.same(X.selected(data,rows,id),V.whole(ys)))),
    KM.compose(f,zero,m,S.word(0n),{==},{==},
    %Equal.sym(S.Value,KM.classify(f),value,proof) : KM.Known(_)
    KM.known(kind,half,T.valid(data,rows,id),V.same(X.selected(data,rows,id),V.whole(ys)))))
