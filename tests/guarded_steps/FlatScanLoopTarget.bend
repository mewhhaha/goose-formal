import Base
import ./CodeSplit.bend as A
import ./Target.bend as T
import ./Wasm.bend as W

# Read the two actual table projections, including columns used below
# the caller. The addresses and row contents have no bearing on them.
def header() -> W.Slot:
  W.get(T.headers([],[],0n,0n,0n,0n,0n,0n),0n)

def at_nodes(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{16n,W.Header{_,W.Rows{_,64n,W.ReadOnly{x},_}},_}}: x
    case _: W.Unknown{}

def at_types(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{20n,W.Header{_,W.Rows{_,180n,x,_}},_}}}: x
    case _: W.Unknown{}

def nodes() -> W.Slot:
  at_nodes(header())

def types() -> W.Slot:
  at_types(header())

# Recover the flat loop from the complete target. Substitution changes
# only the four call bodies. The resolver, immediates and all direct
# instructions, including both backedges, come from the original quote.
def loop(code: W.Code) -> W.Code:
  A.body(A.block(89n,A.after(42n,A.block(15n,A.body(code)))))

def ops(image: W.Code,fixed: W.Code,width: W.Code,frame: W.Code) -> W.Code:
  +raw = loop(T.code())
  +a = W.assisted(raw,T.cc_image_type_index(),image)
  +b = W.assisted(a,T.target2834(),fixed)
  +c = W.assisted(b,T.target2815(),width)
  W.assisted(c,T.target2816(),frame)
