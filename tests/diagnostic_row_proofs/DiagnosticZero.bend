import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Fragments.bend as T
import ./DiagnosticCode.bend as Q
import ./DiagnosticSource.bend as A
import ./DiagnosticRepeat.bend as D
import ./DiagnosticRows.bend as R
import ./DiagnosticInitialize.bend as I
import ./DiagnosticRotate.bend as B

# Each rewritten cell still denotes zero. This uses the actual write
# history, so a dirty prior value cannot be dropped by the observation.
def zeros(n: Nat,+i: Nat,+base: Nat) ->
  {A.row(n,base,D.zeroes(i)) == A.row(n,base,W.AllZero{}) : List<&2,List<&2,Nat>>}:
  match n:
    case 0n: {==}
    case 1n+t:
      +t = t
      +at = Nat.mul(base,8n)
      +xs = A.row(t,1n+base,D.zeroes(i))
      +ys = A.row(t,1n+base,W.AllZero{})
      %Equal.sym(Nat,W.word_value(at,D.zeroes(i)),0n,D.cleared(i,at)) :
        {[_] <> xs == [0n] <> ys : List<&2,List<&2,Nat>>}
      %zeros(t,i,1n+base) : {[0n] <> xs == [0n] <> _ : List<&2,List<&2,Nat>>}
      {==}

def reset(+i: Nat) ->
  {A.table(D.zeroes(i)) == A.table(W.AllZero{}) : S.Value}:
  %zeros(65n,i,0n) : {A.table(D.zeroes(i)) == S.table(_) : S.Value}
  {==}

# Keep both flows abstract while rewriting. This avoids unfolding the
# three concrete loops a second time under the frame observation.
def initialized(+at: Nat,+n: Nat,+start: W.Flow,+end: W.Flow,+m: Nat,+expr: G.Expr,
                done: {start == end : W.Flow},
                observed: {A.view(at,B.finished(end)) == A.table(D.zeroes(n)) : S.Value},
                source: {G.eval(expr,G.EmptyEnv{},S.Modulo{m}) == A.table(W.AllZero{}) : S.Value}) ->
  {A.view(at,B.finished(start)) == G.eval(expr,G.EmptyEnv{},S.Modulo{m}) : S.Value}:
  +expected = A.table(W.AllZero{})
  %Equal.sym(S.Value,G.eval(expr,G.EmptyEnv{},S.Modulo{m}),expected,source) :
    {A.view(at,B.finished(start)) == _ : S.Value}
  %Equal.sym(W.Flow,start,end,done) :
    {A.view(at,B.finished(_)) == expected : S.Value}
  Equal.trans(S.Value,A.view(at,B.finished(end)),A.table(D.zeroes(n)),expected,observed,reset(n))

def prev2_at(+n: Nat,+ls: W.Locals,+m: Nat,ends: {n == 65n : Nat}) ->
  {A.view(0n,B.finished(I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m))) ==
   G.eval(T.prev2(),G.EmptyEnv{},S.Modulo{m}) : S.Value}:
  initialized(0n,n,I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m),
    I.go(W.End{},I.after_c(n,ls),m),m,T.prev2(),I.cleared(n,ends,W.End{},ls,m),{==},A.init_a(m))

def prev_at(+n: Nat,+ls: W.Locals,+m: Nat,ends: {n == 65n : Nat}) ->
  {A.view(520n,B.finished(I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m))) ==
   G.eval(T.prev(),G.EmptyEnv{},S.Modulo{m}) : S.Value}:
  initialized(520n,n,I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m),
    I.go(W.End{},I.after_c(n,ls),m),m,T.prev(),I.cleared(n,ends,W.End{},ls,m),{==},A.init_b(m))

def curr_at(+n: Nat,+ls: W.Locals,+m: Nat,ends: {n == 65n : Nat}) ->
  {A.view(1040n,B.finished(I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m))) ==
   G.eval(T.curr(),G.EmptyEnv{},S.Modulo{m}) : S.Value}:
  initialized(1040n,n,I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m),
    I.go(W.End{},I.after_c(n,ls),m),m,T.curr(),I.cleared(n,ends,W.End{},ls,m),{==},A.init_c(m))

def prev2(+ls: W.Locals,+m: Nat) ->
  {A.view(0n,B.finished(I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m))) ==
   G.eval(T.prev2(),G.EmptyEnv{},S.Modulo{m}) : S.Value}:
  prev2_at(65n,ls,m,{==})

def prev(+ls: W.Locals,+m: Nat) ->
  {A.view(520n,B.finished(I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m))) ==
   G.eval(T.prev(),G.EmptyEnv{},S.Modulo{m}) : S.Value}:
  prev_at(65n,ls,m,{==})

def curr(+ls: W.Locals,+m: Nat) ->
  {A.view(1040n,B.finished(I.go(R.region(Q.clear_a(),R.region(Q.clear_b(),R.region(Q.clear_c(),W.End{}))),I.initial(ls),m))) ==
   G.eval(T.curr(),G.EmptyEnv{},S.Modulo{m}) : S.Value}:
  curr_at(65n,ls,m,{==})
