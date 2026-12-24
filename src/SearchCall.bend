import Base
import ./CallCode.bend as K
import ./GuardScanLimit.bend as Q
import ./RegionCode.bend as E
import ./RelativeCode.bend as L
import ./Semantics.bend as S
import ./StorageCode.bend as C
import ./Wasm.bend as W

# A linked search has no table-bounded loop left, so it runs the same
# below a caller with any visit limit. It never moves the shadow stack.
def storage(+s: S.Schedule,+b: Bool) -> {Q.quote(C.build(s,b)) == C.build(s,b) : W.Code}:
  match s b:
    case S.Query{+t} _:
      +x = C.build(t,True{})
      +y = C.build(t,False{})
      %Equal.sym(W.Code,Q.quote(x),x,storage(t,True{})) : {C.whole(_,Q.quote(y)) == C.whole(x,y) : W.Code}
      %Equal.sym(W.Code,Q.quote(y),y,storage(t,False{})) : {C.whole(x,_) == C.whole(x,y) : W.Code}
      {==}
    case S.Visit{+u,+t} True{}: storage(u,False{})
    case S.Visit{+u,+t} False{}:
      +x = C.build(u,False{})
      +y = C.build(t,False{})
      %Equal.sym(W.Code,Q.quote(x),x,storage(u,False{})) : {C.step(_,Q.quote(y)) == C.step(x,y) : W.Code}
      %Equal.sym(W.Code,Q.quote(y),y,storage(t,False{})) : {C.step(x,_) == C.step(x,y) : W.Code}
      {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def relative(+s: S.Schedule,+b: Bool) -> {Q.quote(L.build(s,b)) == L.build(s,b) : W.Code}:
  match s b:
    case S.Query{+t} _:
      +x = L.build(t,True{})
      +y = L.build(t,False{})
      %Equal.sym(W.Code,Q.quote(x),x,relative(t,True{})) : {L.whole(_,Q.quote(y)) == L.whole(x,y) : W.Code}
      %Equal.sym(W.Code,Q.quote(y),y,relative(t,False{})) : {L.whole(x,_) == L.whole(x,y) : W.Code}
      {==}
    case S.Visit{+u,+t} True{}: relative(u,False{})
    case S.Visit{+u,+t} False{}:
      +x = L.build(u,False{})
      +y = L.build(t,False{})
      %Equal.sym(W.Code,Q.quote(x),x,relative(u,False{})) : {L.step(_,Q.quote(y)) == L.step(x,y) : W.Code}
      %Equal.sym(W.Code,Q.quote(y),y,relative(t,False{})) : {L.step(x,_) == L.step(x,y) : W.Code}
      {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

# The mode only selects one of three fixed field bodies.
def visit(+mode: Nat,+x: W.Code,+y: W.Code) -> {Q.quote(E.step(mode,x,y)) == E.step(mode,Q.quote(x),Q.quote(y)) : W.Code}:
  match mode:
    case 0n: {==}
    case 1n: {==}
    case 2n+_: {==}

def region(+s: S.Schedule,+mode: Nat,+q: W.Code,+ok: {Q.quote(q) == q : W.Code}) ->
  {Q.quote(E.code(s,mode,q)) == E.code(s,mode,q) : W.Code}:
  match s:
    case S.Query{+t}:
      +x = E.code(t,0n,q)
      +y = E.code(t,1n,q)
      +z = E.code(t,2n,q)
      %Equal.sym(W.Code,Q.quote(q),q,ok) : {E.whole(_,Q.quote(x),Q.quote(y),Q.quote(z)) == E.whole(q,x,y,z) : W.Code}
      %Equal.sym(W.Code,Q.quote(x),x,region(t,0n,q,ok)) : {E.whole(q,_,Q.quote(y),Q.quote(z)) == E.whole(q,x,y,z) : W.Code}
      %Equal.sym(W.Code,Q.quote(y),y,region(t,1n,q,ok)) : {E.whole(q,x,_,Q.quote(z)) == E.whole(q,x,y,z) : W.Code}
      %Equal.sym(W.Code,Q.quote(z),z,region(t,2n,q,ok)) : {E.whole(q,x,y,_) == E.whole(q,x,y,z) : W.Code}
      {==}
    case S.Visit{+u,+t}:
      +x = E.code(u,1n,q)
      +y = E.code(t,mode,q)
      %Equal.sym(W.Code,Q.quote(E.step(mode,x,y)),E.step(mode,Q.quote(x),Q.quote(y)),visit(mode,x,y)) : {_ == E.step(mode,x,y) : W.Code}
      %Equal.sym(W.Code,Q.quote(x),x,region(u,1n,q,ok)) : {E.step(mode,_,Q.quote(y)) == E.step(mode,x,y) : W.Code}
      %Equal.sym(W.Code,Q.quote(y),y,region(t,mode,q,ok)) : {E.step(mode,x,_) == E.step(mode,x,y) : W.Code}
      {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def storage_fixed(+d: Nat,+n: Nat) -> {Q.quote(C.linked(d,n)) == C.linked(d,n) : W.Code}:
  %C.descent(d,n) : {Q.quote(_) == _ : W.Code}
  storage(S.schedule(d,1n+n),False{})

def relative_fixed(+d: Nat,+n: Nat) -> {Q.quote(L.linked(d,n)) == L.linked(d,n) : W.Code}:
  %L.schedule(d,n) : {Q.quote(_) == _ : W.Code}
  relative(S.schedule(d,1n+n),False{})

def region_fixed(+d: Nat,+n: Nat) -> {Q.quote(E.linked(d,n,K.image(d,n))) == E.linked(d,n,K.image(d,n)) : W.Code}:
  +q = K.image(d,n)
  %E.descent(d,n,q) : {Q.quote(_) == _ : W.Code}
  region(S.schedule(d,n),1n,q,K.image_fixed(d,n))

def both(+x: W.Code,+y: W.Code,+k: Nat,a: {W.forwarded_frame(x,k) == k : Nat},b: {W.forwarded_frame(y,k) == k : Nat}) ->
  {W.forwarded_frame(x,W.forwarded_frame(y,k)) == k : Nat}:
  %Equal.sym(Nat,W.forwarded_frame(y,k),k,b) : {W.forwarded_frame(x,_) == k : Nat}
  a

def storage_frame(+s: S.Schedule,+b: Bool,+k: Nat) -> {W.forwarded_frame(C.build(s,b),k) == k : Nat}:
  match s b:
    case S.Query{+t} _: both(C.build(t,True{}),C.build(t,False{}),k,storage_frame(t,True{},k),storage_frame(t,False{},k))
    case S.Visit{+u,+t} True{}: storage_frame(u,False{},k)
    case S.Visit{+u,+t} False{}: both(C.build(u,False{}),C.build(t,False{}),k,storage_frame(u,False{},k),storage_frame(t,False{},k))
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def relative_frame(+s: S.Schedule,+b: Bool,+k: Nat) -> {W.forwarded_frame(L.build(s,b),k) == k : Nat}:
  match s b:
    case S.Query{+t} _: both(L.build(t,True{}),L.build(t,False{}),k,relative_frame(t,True{},k),relative_frame(t,False{},k))
    case S.Visit{+u,+t} True{}: relative_frame(u,False{},k)
    case S.Visit{+u,+t} False{}: both(L.build(u,False{}),L.build(t,False{}),k,relative_frame(u,False{},k),relative_frame(t,False{},k))
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def visit_frame(+mode: Nat,+x: W.Code,+y: W.Code,+k: Nat) ->
  {W.forwarded_frame(E.step(mode,x,y),k) == W.forwarded_frame(x,W.forwarded_frame(y,k)) : Nat}:
  match mode:
    case 0n: {==}
    case 1n: {==}
    case 2n+_: {==}

def region_frame(+s: S.Schedule,+mode: Nat,+q: W.Code,+k: Nat,+ok: {W.forwarded_frame(q,k) == k : Nat}) ->
  {W.forwarded_frame(E.code(s,mode,q),k) == k : Nat}:
  match s:
    case S.Query{+t}:
      +x = E.code(t,0n,q)
      +y = E.code(t,1n,q)
      +z = E.code(t,2n,q)
      %Equal.sym(Nat,W.forwarded_frame(z,k),k,region_frame(t,2n,q,k,ok)) :
        {W.forwarded_frame(q,W.forwarded_frame(x,W.forwarded_frame(y,_))) == k : Nat}
      %Equal.sym(Nat,W.forwarded_frame(y,k),k,region_frame(t,1n,q,k,ok)) :
        {W.forwarded_frame(q,W.forwarded_frame(x,_)) == k : Nat}
      both(q,x,k,ok,region_frame(t,0n,q,k,ok))
    case S.Visit{+u,+t}:
      +x = E.code(u,1n,q)
      +y = E.code(t,mode,q)
      %Equal.sym(Nat,W.forwarded_frame(E.step(mode,x,y),k),W.forwarded_frame(x,W.forwarded_frame(y,k)),visit_frame(mode,x,y,k)) : {_ == k : Nat}
      both(x,y,k,region_frame(u,1n,q,k,ok),region_frame(t,mode,q,k,ok))
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}
