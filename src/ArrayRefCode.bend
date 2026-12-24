import Base
import ./BINDINGS.bend as N
import ./Target.bend as T
import ./Wasm.bend as W

# The three parts of the compiled caller.
def inside(c: W.Code) -> W.Code:
  match c:
    case W.Block{b,_}: b
    case _: W.End{}

def after(c: W.Code) -> W.Code:
  match c:
    case W.Block{_,rest}: rest
    case _: W.End{}

def cut() -> W.Asked:
  W.query_parts(inside(inside(T.code())))

def asked(c: W.Asked) -> W.Code:
  match c:
    case W.Asked{query,yes}: query
    case _: W.End{}

def chosen(c: W.Asked) -> W.Code:
  match c:
    case W.Asked{query,yes}: yes
    case _: W.End{}

# The locals at entry. The first record is the queried one.
def args(+owner: W.Slot,+receiver: W.Slot,+i: Nat,+x: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{3n,W.Long{i},W.SetAt{2n,W.Long{x},W.SetAt{1n,receiver,W.SetAt{0n,owner,N.statics(pics)}}}}
