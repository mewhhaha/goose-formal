import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Iteration.bend as I

# A break crosses the loop label and its containing block. A
# return crosses the surrounding function block as well. In either
# case execute the original stack-pointer epilogue.
def leave(+limit: Nat, f: W.Flow, miss: W.Code, sp: Nat, result: Nat, +m: Nat) -> S.Value:
  rest = W.limited(miss,W.leave(f),m,limit)
  exit : W.Code = W.Step{W.Get{sp},W.Step{W.WriteSP{},W.Step{W.Get{result},W.End{}}}}
  W.observe(W.limited(exit,W.leave(rest),m,limit))

def miss() -> W.Code:
  W.Step{W.False32{},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}

def alt(limit: Nat, f: W.Flow, m: Nat) -> S.Value:
  leave(limit,f,miss(),3n,2n,m)

def terminal(+order: Cmp, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {Q.load(1n,order,v) == S.within(Cmp.is_lt(order),out) : S.Value}:
  match order:
    case LT{}: ok
    case EQ{}: {==}
    case GT{}: {==}

def base(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Inline{rows},_}}: rows
    case _: W.Unknown{}

def next(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,W.Inline{rows},_}}}: rows
    case _: W.Unknown{}

def field(p: W.Slot, k: Nat) -> W.Slot:
  match p:
    case W.Record{addr,_,cells}: W.Record{addr,k,cells}
    case _: W.Unknown{}

def resume(+limit: Nat, +f: W.Flow, +m: Nat) ->
  {alt(limit,W.limited(W.End{},f,m,limit),m) == alt(limit,f,m) : S.Value}:
  %I.ended_with(f,m,limit) :
    {alt(limit,W.limited(W.End{},f,m,limit),m) == alt(limit,_,m) : S.Value}
  {==}
