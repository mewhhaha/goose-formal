import Base
import ./Semantics.bend as S
import ./DecimalParts.bend as P
import ./Parts.bend as Parts
import ./Wasm.bend as W

# The calls one path of a field writer makes, latest first.
type Calls is Data:
  NoneLeft{}
  Pending{value: Nat, header: Nat, before: List<&2,Nat>, earlier: Calls}

def slots(+body: W.Code,calls: Calls) -> W.Slot:
  match calls:
    case NoneLeft{}: W.Unknown{}
    case Pending{x,ptr,before,earlier}: W.DeferredCall{body,x,ptr,before,slots(body,earlier)}

def text(calls: Calls) -> List<&2,Nat>:
  match calls:
    case NoneLeft{}: Nil{}
    case Pending{x,ptr,before,earlier}: S.concat(text(earlier),S.concat(before,S.signed_digits(S.bits64(x))))

def frame(x: Nat,ptr: Nat) -> W.Locals:
  W.SetAt{1n,W.Wide{S.bits64(x)},W.SetAt{0n,W.Output{ptr,Nil{},64n,W.Unknown{}},W.BaseLocals{}}}

# The body appends the signed decimal text of the word of every call.
def Written(+body: W.Code,+m: Nat,calls: Calls) -> Type:
  match calls:
    case NoneLeft{}: Unit
    case Pending{x,ptr,before,earlier}:
      {W.run_with(body,frame(x,ptr),m,10n) == P.result(Nil{},S.signed_digits(S.bits64(x))) : S.Value} & Written(body,m,earlier)

# The body stays opaque, so no instruction of it runs here.
law called:
  for +calls: Calls
  for +body: W.Code
  for +m: Nat
  for ok: Written(body,m,calls)
  {W.called_texts(slots(body,calls),m) == P.result(Nil{},text(calls)) : S.Value}

def called(calls,body,m,ok):
  match calls ok:
    case NoneLeft{} ok: {==}
    case Pending{+x,+ptr,+before,+earlier} ok:
      (now,others) = ok
      +args = frame(x,ptr)
      %Equal.sym(S.Value,W.called_texts(slots(body,earlier),m),P.result(Nil{},text(earlier)),called(earlier,body,m,others)) :
        {W.called_text(_,before,W.run_with(body,args,m,10n)) == P.result(Nil{},text(Pending{x,ptr,before,earlier})) : S.Value}
      %Equal.sym(S.Value,W.run_with(body,args,m,10n),P.result(Nil{},S.signed_digits(S.bits64(x))),now) :
        {W.called_text(P.result(Nil{},text(earlier)),before,_) == P.result(Nil{},text(Pending{x,ptr,before,earlier})) : S.Value}
      {==}

# The same text from the first append to the last.
def ordered(calls: Calls,rest: P.Parts) -> P.Parts:
  match calls:
    case NoneLeft{}: rest
    case Pending{x,ptr,before,earlier}: ordered(earlier,P.PlainBytes{before,P.PlainNumber{S.bits64(x),rest}})

def in_order(+calls: Calls,+rest: P.Parts) ->
  {S.concat(text(calls),P.text(rest)) == P.text(ordered(calls,rest)) : List<&2,Nat>}:
  match calls:
    case NoneLeft{}: {==}
    case Pending{+x,+ptr,+before,+earlier}:
      +next : P.Parts = P.PlainBytes{before,P.PlainNumber{S.bits64(x),rest}}
      +word = S.signed_digits(S.bits64(x))
      +tail = P.text(rest)
      %in_order(earlier,next) : {S.concat(S.concat(text(earlier),S.concat(before,word)),tail) == _ : List<&2,Nat>}
      %Parts.assoc(before,word,tail) :
        {S.concat(S.concat(text(earlier),S.concat(before,word)),tail) == S.concat(text(earlier),_) : List<&2,Nat>}
      Parts.assoc(text(earlier),S.concat(before,word),tail)

# The space tests of a path. Every failed test ends in the same fault.
def guarded(tests: List<&2,Bool>,+end: W.Ended) -> W.Ended:
  match tests:
    case Nil{}: end
    case test <> rest: Bool.pick(W.Ended,test,guarded(rest,end),W.Ended{W.Unknown{},S.Fault{}})

def spaced(times: Nat,+need: Nat,+free: Nat,rest: List<&2,Bool>) -> List<&2,Bool>:
  match times:
    case 0n: rest
    case 1n+n: Nat.is_le(need,free) <> spaced(n,need,free,rest)

# Join a finished path to the source text.
def finished(+end: W.Ended,+calls: Calls,+body: W.Code,+rest: List<&2,Nat>,+xs: List<&2,Nat>,+m: Nat,
             same: {end == W.Ended{slots(body,calls),P.result(Nil{},rest)} : W.Ended},ok: Written(body,m,calls)) ->
  {W.field_result_of(end,xs,m) == P.result(xs,S.concat(text(calls),rest)) : S.Value}:
  %Equal.sym(W.Ended,end,W.Ended{slots(body,calls),P.result(Nil{},rest)},same) :
    {W.field_result_of(_,xs,m) == P.result(xs,S.concat(text(calls),rest)) : S.Value}
  %Equal.sym(S.Value,W.called_texts(slots(body,calls),m),P.result(Nil{},text(calls)),called(calls,body,m,ok)) :
    {W.field_text(_,P.result(Nil{},rest),xs) == P.result(xs,S.concat(text(calls),rest)) : S.Value}
  {==}
