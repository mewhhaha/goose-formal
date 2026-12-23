import Base
import ./ByteCallCode.bend as C
import ./CodeSplit.bend as A
import ./RoundFlow.bend as R
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The frame-owner walk with its byte-record callee left open. The
# proof never opens the callee: it uses only the answer of the call.
def main() -> W.Code:
  A.body(T.code())

def original() -> W.Code:
  A.body(A.block(3n,main()))

def callee(b: W.Code,c: W.Code) -> W.Code:
  match c:
    case W.Call{i,n,_,t}: W.Call{i,n,b,t}
    case _: W.End{}

def asking(b: W.Code) -> W.Code:
  +ops = A.block(12n,original())
  A.take(2n,ops,callee(b,A.after(2n,ops)))

def ops(b: W.Code) -> W.Code:
  A.swap(12n,original(),asking(b))

def whole(b: W.Code) -> W.Code:
  A.swap(0n,T.code(),A.swap(3n,main(),W.Loop{ops(b),W.End{}}))

def linked(+depth: Nat,+visits: Nat) ->
  {W.embedded(T.code(),T.queries(),1n+depth,visits) == whole(C.whole(W.unroll(visits,C.ops()))) : W.Code}:
  {==}

# The value of the whole function, given the flow of its loop.
def value(f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,+key: Nat,+record: S.Value) -> S.Value:
  sent = W.limited_in(A.after(4n,main()),W.leave(f),m,limit,budget)
  W.revision_result(W.limited_in(A.after(1n,T.code()),W.leave(sent),m,limit,budget),key,record)

def limited(+code: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,+g: W.Flow,ok: {G.path(f) == g : W.Flow}) ->
  {G.path(W.limited_in(code,f,m,limit,budget)) == G.path(W.limited_in(code,g,m,limit,budget)) : W.Flow}:
  %ok : {G.path(W.limited_in(code,f,m,limit,budget)) == G.path(W.limited_in(code,_,m,limit,budget)) : W.Flow}
  G.through_limit(code,f,m,budget,limit)

def same(+f: W.Flow,+g: W.Flow,ok: {G.path(f) == G.path(g) : W.Flow},+k: Nat,+r: S.Value) ->
  {W.revision_result(f,k,r) == W.revision_result(g,k,r) : S.Value}:
  %Equal.sym(S.Value,W.revision_result(g,k,r),W.revision_result(G.path(g),k,r),R.table(g,k,r)) :
    {W.revision_result(f,k,r) == _ : S.Value}
  R.result(f,k,r,G.path(g),ok)

def joined(+code: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {G.path(W.limited_in(code,f,m,limit,budget)) == G.path(W.limited_in(code,g,m,limit,budget)) : W.Flow}:
  %Equal.sym(W.Flow,G.path(W.limited_in(code,g,m,limit,budget)),G.path(W.limited_in(code,G.path(g),m,limit,budget)),
    G.through_limit(code,g,m,budget,limit)) : {G.path(W.limited_in(code,f,m,limit,budget)) == _ : W.Flow}
  limited(code,f,m,limit,budget,G.path(g),ok)

def left(+f: W.Flow,+g: W.Flow,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {G.path(W.leave(f)) == G.path(W.leave(g)) : W.Flow}:
  %Equal.sym(W.Flow,G.path(W.leave(g)),G.path(W.leave(G.path(g))),G.leaving(g)) : {G.path(W.leave(f)) == _ : W.Flow}
  G.leave(f,G.path(g),ok)

# Only the selected path of the loop matters to the value.
def through(+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,+key: Nat,+record: S.Value) ->
  {value(f,m,limit,budget,key,record) == value(G.path(f),m,limit,budget,key,record) : S.Value}:
  +tail = A.after(4n,main())
  +end = A.after(1n,T.code())
  +g = G.path(f)
  +a = W.limited_in(tail,W.leave(f),m,limit,budget)
  +b = W.limited_in(tail,W.leave(g),m,limit,budget)
  same(W.limited_in(end,W.leave(a),m,limit,budget),W.limited_in(end,W.leave(b),m,limit,budget),
    joined(end,W.leave(a),W.leave(b),m,limit,budget,
      left(a,b,joined(tail,W.leave(f),W.leave(g),m,limit,budget,G.leaving(f)))),key,record)
