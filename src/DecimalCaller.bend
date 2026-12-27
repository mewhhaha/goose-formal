import Base
import ./DecimalCall.bend as Loop
import ./DecimalField.bend as F
import ./DecimalNumber.bend as Number
import ./DecimalParts.bend as P
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The two frames are compared before the body runs.
def same(+body: W.Code,+ls: W.Locals,+args: W.Locals,+m: Nat,+out: S.Value,
         call: {args == ls : W.Locals},ok: {W.run(body,args,m) == out : S.Value}) ->
  {W.run_with(body,ls,m,10n) == out : S.Value}:
  %call : {W.run_with(body,_,m,10n) == out : S.Value}
  ok

# Name a caller's locals a second time without running its body.
def moved(+code: W.Code,+from: W.Locals,+to: W.Locals,+m: Nat,+room: Nat,+out: S.Value,
          call: {from == to : W.Locals},ok: {W.field_writer(code,from,m,room) == out : S.Value}) ->
  {W.field_writer(code,to,m,room) == out : S.Value}:
  %call : {W.field_writer(code,_,m,room) == out : S.Value}
  ok

def number(+x: Nat,+ptr: Nat,+m: Nat) ->
  {W.run_with(T.writer0(),F.frame(x,ptr),m,10n) == P.result(Nil{},S.signed_digits(S.bits64(x))) : S.Value}:
  # Match Number.correct before comparing the two frames. Unfolding
  # W.run on a concrete caller here would execute the full digit loop.
  same(T.writer0(),F.frame(x,ptr),Loop.params(T.writer_room0(),Nil{},x,ptr),m,
    P.result(Nil{},S.signed_digits(S.bits64(x))),{==},Number.correct(Nil{},x,ptr,m))

# A caller holds the same body of cc_number, so every call is proved.
def written(calls: F.Calls,+m: Nat) -> F.Written(T.writer0(),m,calls):
  match calls:
    case F.NoneLeft{}: Unit{}
    case F.Pending{+x,+ptr,+before,+earlier}: (number(x,ptr,m),written(earlier,m))
