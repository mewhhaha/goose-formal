import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S

def checked(+guard: S.Value, +p: S.Value, +i: Nat, +k: Nat, +v: Nat, ok: {guard == S.bit(True{}) : S.Value}) ->
  {S.choose(guard,I.after(S.choose(guard,p,S.Fault{}),i,k,v),S.Fault{}) == I.after(p,i,k,v) : S.Value}:
  %Equal.sym(S.Value,guard,S.bit(True{}),ok) :
    {S.choose(_,I.after(S.choose(_,p,S.Fault{}),i,k,v),S.Fault{}) == I.after(p,i,k,v) : S.Value}
  {==}

def Safety.calls(xs,id,k,b,allowed):
  match b:
    case True{}:
      +xs = xs
      +id = id
      +k = k
      checked(G.eval(R.entry(),C.inputs(xs,id,k,True{}),S.Exact{}),
        M.run(xs,id,Nat.is_lt(id,S.rows(xs)),S.cast32(S.Exact{},S.word(id))),id,k,2n,allowed)
    case False{}:
      +xs = xs
      +id = id
      +k = k
      checked(G.eval(R.entry(),C.inputs(xs,id,k,False{}),S.Exact{}),
        M.run(xs,id,Nat.is_lt(id,S.rows(xs)),S.cast32(S.Exact{},S.word(id))),id,k,1n,allowed)
