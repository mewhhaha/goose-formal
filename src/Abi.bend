import Base

# Wasm32 library functions without captures, with each aggregate result
# returned through a caller-supplied destination. Borrow constness and
# record names do not affect the scalar machine signature.
type Source is Data:
  GoFlag{}
  GoS8{}
  GoS16{}
  GoS32{}
  GoS64{}
  GoU8{}
  GoU16{}
  GoU32{}
  GoU64{}
  GoFloat{}
  GoDouble{}
  GoSlice{}
  GoReference{}
  GoArray{}
  GoRecord{}

type Slot is Data:
  WI32{}
  WI64{}
  WF32{}
  WF64{}

def scalar(t: Source) -> Slot:
  match t:
    case GoS64{}: WI64{}
    case GoU64{}: WI64{}
    case GoFloat{}: WF32{}
    case GoDouble{}: WF64{}
    case GoSlice{}: WI64{}
    case _: WI32{}

def slots(xs: List<&2,Source>, tail: List<&2,Slot>) -> List<&2,Slot>:
  match xs:
    case Nil{}: tail
    case t <> ts: scalar(t) <> slots(ts,tail)

def destination(t: Source, tail: List<&2,Slot>) -> List<&2,Slot>:
  match t:
    case GoRecord{}: WI32{} <> tail
    case GoArray{}: WI32{} <> tail
    case _: tail

def extra(xs: List<&2,Source>) -> List<&2,Slot>:
  match xs:
    case Nil{}: Nil{}
    case t <> ts: destination(t,extra(ts))

def Agreement(args: List<&2,Source>, +results: List<&2,Source>,
              inputs: List<&2,Slot>, outputs: List<&2,Slot>) -> Type:
  {slots(args,extra(results)) == inputs : List<&2,Slot>} &
  {slots(results,Nil{}) == outputs : List<&2,Slot>}
