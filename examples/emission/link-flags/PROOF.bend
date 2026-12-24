import Base
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,win,mac):
  match win mac:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def Safety.total(xs,win,mac):
  +xs = xs
  +win = win
  +mac = mac
  (S.Buffer{xs,L.flags(win,mac)},L.emit(xs,win,mac))
