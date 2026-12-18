import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./RowRange.bend as D
import ./SpanInput.bend as F

def table(ptr: Nat, xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{ptr,4n,W.Column{0n,0n,W.Dword{},W.Unknown{}},xs}

def direct(ptr: Nat, +xs: List<&2,Nat>) -> W.Slot:
  W.DirectSlice{ptr,S.count(xs),xs}

# Both layouts retain the saved stack pointer, loop counter and
# immutable slice bounds. The backedge can replace every temporary.
def ready(task: F.Task,i: Nat,+p: Nat,q: Nat,+ls: W.Locals) -> W.Locals:
  match task:
    case F.Specs{+a,b}:
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
        W.SetAt{5n,W.Long{S.rows(a)},W.SetAt{4n,W.Long{i},W.SetAt{3n,W.Saved{},
        W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,table(q,b),W.SetAt{0n,table(p,a),ls}}}}}}}}}
    case F.Pattern{+buf,at,+pat}:
      W.SetAt{9n,W.Long{S.count(buf)},W.SetAt{8n,W.Long{S.count(pat)},W.SetAt{7n,W.Long{i},
        W.SetAt{6n,W.Pointer{p,buf},W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),
        W.SetAt{3n,I.packed(q,pat),W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{at},
        W.SetAt{0n,direct(p,buf),ls}}}}}}}}}}

def advance(task: F.Task,+i: Nat,ls: W.Locals) -> W.Locals:
  match task:
    case F.Specs{a,b}:
      W.SetAt{4n,W.Long{D.next(i)},W.SetAt{6n,W.Long{i},ls}}
    case F.Pattern{buf,at,pat}:
      W.SetAt{7n,W.Long{D.next(i)},W.SetAt{11n,W.Long{S.sum(64n,at,i)},W.SetAt{10n,W.Long{i},ls}}}

def initial(task: F.Task,+p: Nat,q: Nat,to: Nat) -> W.Locals:
  match task:
    case F.Specs{+a,b}:
      W.SetAt{5n,W.Long{S.rows(a)},W.SetAt{4n,W.Long{0n},W.SetAt{3n,W.Saved{},
        W.SetAt{1n,table(q,b),W.SetAt{0n,table(p,a),W.BaseLocals{}}}}}}
    case F.Pattern{+buf,at,+pat}:
      W.SetAt{9n,W.Long{S.count(buf)},W.SetAt{6n,W.Pointer{p,buf},W.SetAt{9n,direct(p,buf),
        W.SetAt{8n,W.Long{S.count(pat)},W.SetAt{7n,W.Long{0n},W.SetAt{5n,W.Saved{},
        W.SetAt{0n,direct(p,buf),W.SetAt{3n,I.packed(q,pat),W.SetAt{2n,W.Long{to},
        W.SetAt{1n,W.Long{at},W.SetAt{0n,I.packed(p,buf),W.BaseLocals{}}}}}}}}}}}}
