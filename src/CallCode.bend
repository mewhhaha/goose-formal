import Base
import ./GuardScanCode.bend as C
import ./GuardScanLimit.bend as Q
import ./ImageCode.bend as I
import ./ImageTypeCode.bend as Y
import ./Semantics.bend as S
import ./SizeCode.bend as V
import ./Wasm.bend as W

# Size and image queries linked below any caller have no loop left, so
# the visit limit of the caller cannot change them.
def image(+d: Nat,+n: Nat) -> W.Code:
  Y.whole(V.linked(d,n),I.linked(d,n))

def fixed(+s: S.Schedule) -> {Q.quote(I.code(s)) == I.code(s) : W.Code}:
  match s:
    case S.Query{S.Visit{+head,+tail}}:
      %Equal.sym(W.Code,Q.quote(I.code(head)),I.code(head),fixed(head)) :
        {I.whole(_,Q.quote(I.code(tail))) == I.whole(I.code(head),I.code(tail)) : W.Code}
      %Equal.sym(W.Code,Q.quote(I.code(tail)),I.code(tail),fixed(tail)) :
        {I.whole(I.code(head),_) == I.whole(I.code(head),I.code(tail)) : W.Code}
      {==}
    case S.Visit{+head,+tail}:
      %Equal.sym(W.Code,Q.quote(I.code(head)),I.code(head),fixed(head)) :
        {I.step(_,Q.quote(I.code(tail))) == I.step(I.code(head),I.code(tail)) : W.Code}
      %Equal.sym(W.Code,Q.quote(I.code(tail)),I.code(tail),fixed(tail)) :
        {I.step(I.code(head),_) == I.step(I.code(head),I.code(tail)) : W.Code}
      {==}
    case S.Query{S.Query{_}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def fields_fixed(+d: Nat,+n: Nat) -> {Q.quote(I.linked(d,n)) == I.linked(d,n) : W.Code}:
  %I.schedule(d,n) : {Q.quote(_) == _ : W.Code}
  fixed(S.schedule(d,1n+n))

def image_fixed(+d: Nat,+n: Nat) -> {Q.quote(image(d,n)) == image(d,n) : W.Code}:
  +size = V.linked(d,n)
  +fields = I.linked(d,n)
  %Equal.sym(W.Code,Q.quote(size),size,C.linked_fixed(d,n)) :
    {Y.whole(_,Q.quote(fields)) == Y.whole(size,fields) : W.Code}
  %Equal.sym(W.Code,Q.quote(fields),fields,fields_fixed(d,n)) :
    {Y.whole(size,_) == Y.whole(size,fields) : W.Code}
  {==}

# None of the callees moves the shadow stack. Pass the caller's
# allowance through both sides of every branch and every field visit.
def frame(+s: S.Schedule,+k: Nat) -> {W.forwarded_frame(I.code(s),k) == k : Nat}:
  match s:
    case S.Query{S.Visit{+head,+tail}}:
      %Equal.sym(Nat,W.forwarded_frame(I.code(tail),k),k,frame(tail,k)) :
        {W.forwarded_frame(I.code(head),_) == k : Nat}
      frame(head,k)
    case S.Visit{+head,+tail}:
      %Equal.sym(Nat,W.forwarded_frame(I.code(tail),k),k,frame(tail,k)) :
        {W.forwarded_frame(I.code(head),_) == k : Nat}
      frame(head,k)
    case S.Query{S.Query{_}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def size_frame(+d: Nat,+n: Nat,+k: Nat) -> {W.forwarded_frame(V.linked(d,n),k) == k : Nat}:
  %V.schedule(d,n) : {W.forwarded_frame(_,k) == k : Nat}
  C.frame(S.schedule(d,n),k)

def fields_frame(+d: Nat,+n: Nat,+k: Nat) -> {W.forwarded_frame(I.linked(d,n),k) == k : Nat}:
  %I.schedule(d,n) : {W.forwarded_frame(_,k) == k : Nat}
  frame(S.schedule(d,1n+n),k)

def image_frame(+size: W.Code,+fields: W.Code,+k: Nat) ->
  {W.forwarded_frame(Y.whole(size,fields),k) == W.forwarded_frame(size,W.forwarded_frame(fields,k)) : Nat}:
  {==}
