import Base
import ./Semantics.bend as S
import ./ScalarCall.bend as A
import ./SelectedFlow.bend as P
import ./Wasm.bend as W

# Unlike an observation of a finished program, this separates a trap from
# a state that has no scalar result. Both outcomes can then be carried
# through the instructions after the call.
def unknown() -> S.Value:
  S.Good{S.EmptyRecord{}}

def result(v: A.Cell,sp: A.Cell) -> S.Value:
  match v sp:
    case A.Integer{n} A.Pointer{}: S.word(n)
    case A.Boolean{b} A.Pointer{}: S.bit(b)
    case A.Edge{b,k} A.Pointer{}: S.boundary(b,k)
    case _ _: unknown()

def exact(f: W.Flow) -> S.Value:
  match f:
    case W.Fork{b,x,y}: S.choose(S.bit(b),exact(x),exact(y))
    case W.Run{ls,W.Push{v,W.EmptyStack{}},W.Plain{sp}}: result(A.cell(v),A.cell(sp))
    case W.Trap{}: S.Fault{}
    case _: unknown()

# The body of the first call along the blocks at the start of a program.
def callee(code: W.Code) -> W.Code:
  match code:
    case W.Block{body,_}: callee(body)
    case W.Step{_,tail}: callee(tail)
    case W.Call{_,_,body,_}: body
    case _: W.End{}

def Returns(value: S.Value,ls: W.Locals,s: W.Stack,f: W.Flow) -> Type:
  match value:
    case S.Fault{}: {f == W.Trap{} : W.Flow}
    case S.Good{S.Word{n}}: {f == A.push(S.Word{n},ls,s) : W.Flow}
    case S.Good{S.Bit{b}}: {f == A.push(S.Bit{b},ls,s) : W.Flow}
    case S.Good{S.Limit{b,k}}: {f == A.push(S.Limit{b,k},ls,s) : W.Flow}
    case _: Unit

def answer(+x: A.Cell,+sp: A.Cell,+ls: W.Locals,+s: W.Stack) ->
  Returns(result(x,sp),ls,s,A.restore(A.slot(x),A.slot(sp),ls,s)):
  match x sp s:
    case A.Integer{_} A.Pointer{} W.EmptyStack{}: {==}
    case A.Integer{_} A.Pointer{} W.Push{_,_}: {==}
    case A.Boolean{_} A.Pointer{} W.EmptyStack{}: {==}
    case A.Boolean{_} A.Pointer{} W.Push{_,_}: {==}
    case A.Edge{_,_} A.Pointer{} W.EmptyStack{}: {==}
    case A.Edge{_,_} A.Pointer{} W.Push{_,_}: {==}
    case A.Integer{_} A.Integer{_} _: Unit{}
    case A.Integer{_} A.Boolean{_} _: Unit{}
    case A.Integer{_} A.Edge{_,_} _: Unit{}
    case A.Integer{_} A.Other{_} _: Unit{}
    case A.Boolean{_} A.Integer{_} _: Unit{}
    case A.Boolean{_} A.Boolean{_} _: Unit{}
    case A.Boolean{_} A.Edge{_,_} _: Unit{}
    case A.Boolean{_} A.Other{_} _: Unit{}
    case A.Edge{_,_} A.Integer{_} _: Unit{}
    case A.Edge{_,_} A.Boolean{_} _: Unit{}
    case A.Edge{_,_} A.Edge{_,_} _: Unit{}
    case A.Edge{_,_} A.Other{_} _: Unit{}
    case A.Pointer{} _ _: Unit{}
    case A.Other{_} _ _: Unit{}

def plain(+x: W.Slot,+sp: W.Slot,+ls: W.Locals,+s: W.Stack) ->
  Returns(result(A.cell(x),A.cell(sp)),ls,s,A.restore(x,sp,ls,s)):
  %A.inverse(x) : Returns(result(A.cell(x),A.cell(sp)),ls,s,A.restore(_,sp,ls,s))
  %A.inverse(sp) : Returns(result(A.cell(x),A.cell(sp)),ls,s,A.restore(A.slot(A.cell(x)),_,ls,s))
  answer(A.cell(x),A.cell(sp),ls,s)

def split(+b: Bool,+x: W.Flow,+y: W.Flow,+ls: W.Locals,+s: W.Stack,
          ih: Returns(S.choose(S.bit(b),exact(x),exact(y)),ls,s,
            P.path(W.restore(s,W.resume(Bool.pick(W.Flow,b,x,y),ls))))) ->
  Returns(exact(W.Fork{b,x,y}),ls,s,P.path(W.restore(s,W.resume(W.Fork{b,x,y},ls)))):
  match b s:
    case True{} W.EmptyStack{}: ih
    case True{} W.Push{_,_}: ih
    case False{} W.EmptyStack{}: ih
    case False{} W.Push{_,_}: ih

def resume(+f: W.Flow,+ls: W.Locals,+s: W.Stack) ->
  Returns(exact(f),ls,s,P.path(W.restore(s,W.resume(f,ls)))):
  match f:
    case W.Fork{True{},+x,+y}: split(True{},x,y,ls,s,resume(x,ls,s))
    case W.Fork{False{},+x,+y}: split(False{},x,y,ls,s,resume(y,ls,s))
    case W.Run{_,W.Push{v,W.EmptyStack{}},W.Plain{sp}}: plain(v,sp,ls,s)
    case W.Run{_,W.EmptyStack{},_}: Unit{}
    case W.Run{_,W.Push{_,W.Push{_,_}},_}: Unit{}
    case W.Run{_,_,W.FinalAppend{_,_,_}}: Unit{}
    case W.Run{_,_,W.Revising{_,_,_,_}}: Unit{}
    case W.Run{_,_,W.Linking{_,_,_,_}}: Unit{}
    case W.Run{_,_,W.Copying{_,_,_}}: Unit{}
    case W.Run{_,_,W.WordFrame{_,_,_}}: Unit{}
    case W.Run{_,_,W.Editing{_,_}}: Unit{}
    case W.Run{_,_,W.Writing{_,_,_,_,_,_,_}}: Unit{}
    case W.Run{_,_,W.Borrowed{_,_,_}}: Unit{}
    case W.Run{_,_,W.Returning{_,_,_,_}}: Unit{}
    case W.Run{_,_,W.Stores{_,_}}: Unit{}
    case W.Trap{}:
      match s:
        case W.EmptyStack{}: {==}
        case W.Push{_,_}: {==}
    case W.Jump{_,_,_}: Unit{}
    case W.Exited{_,_}: Unit{}
