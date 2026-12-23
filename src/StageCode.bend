import Base
import ./CodeSplit.bend as A
import ./GuardScanCode.bend as C
import ./GuardScanLimit.bend as Q
import ./ImageCode.bend as I
import ./ImageTypeCode.bend as Y
import ./RunMachineCode.bend as M
import ./Semantics.bend as S
import ./SizeCode.bend as V
import ./Target.bend as T
import ./Wasm.bend as W

# Rebuild the caller around its three linked calls. The prefix holds the
# negative exit and the inlined kind query, and the array arm keeps its
# original mode tests and loads.
def exit(value: Nat,level: Nat) -> W.Code:
  W.Step{W.Const64{value},W.Step{W.Set{2n},W.Step{W.Br{level},W.End{}}}}

def unless(value: Nat,level: Nat) -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{0n},exit(value,level)}}

def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

def main() -> W.Code:
  A.body(T.code())

def arm() -> W.Code:
  A.block(8n,main())

def alternative(c: W.Code) -> W.Code:
  match c:
    case W.If32{_,no,_}: no
    case _: W.exhausted()

def test() -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.Ne64{},W.End{}}}

# The array arm reads the element again after the self query returned.
def sized(site: W.Code,size: W.Code) -> W.Code:
  match site:
    case W.Call{i,2n,_,_}: W.Call{i,2n,size,test()}
    case _: W.exhausted()

def reread(size: W.Code) -> W.Code:
  +no = alternative(A.after(3n,A.block(6n,arm())))
  A.take(40n,no,sized(A.after(40n,no),size))

def rest(size: W.Code) -> W.Code:
  W.If32{W.Step{W.True32{},W.End{}},reread(size),unless(0n,2n)}

def grow(run: W.Code,size: W.Code) -> W.Code:
  A.take(6n,arm(),W.Block{W.Step{W.Get{0n},W.Step{W.Get{1n},
    W.Call{W.Groups{113n,21n},2n,run,rest(size)}}},exit(1n,1n)})

def picture(image: W.Code) -> W.Code:
  W.Block{W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{W.Groups{110n,21n},2n,image,unless(2n,1n)}}},exit(0n,0n)}

def whole(run: W.Code,size: W.Code,image: W.Code) -> W.Code:
  W.Block{A.take(8n,main(),W.Block{grow(run,size),picture(image)}),last()}

def image(+d: Nat,+n: Nat) -> W.Code:
  Y.whole(V.linked(d,n),I.linked(d,n))

def linked(+d: Nat,+n: Nat) -> {W.embedded(T.code(),T.queries(),d,n) == whole(M.whole(C.whole(C.size(d,n))),V.linked(d,n),image(d,n)) : W.Code}:
  %M.linked(d,n) : {W.embedded(T.code(),T.queries(),d,n) == whole(_,V.linked(d,n),image(d,n)) : W.Code}
  %Y.linked(d,n) : {W.embedded(T.code(),T.queries(),d,n) ==
    whole(W.embedded(C.runner(),T.queries(),d,n),V.linked(d,n),_) : W.Code}
  {==}

# The image scan has no table-bounded loop left once it is linked. The
# caller's own visit limit therefore cannot change its result.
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

def scan_frame(+size: W.Code,+k: Nat) ->
  {W.forwarded_frame(M.whole(C.whole(size)),k) == W.forwarded_frame(size,k) : Nat}:
  {==}

def image_frame(+size: W.Code,+fields: W.Code,+k: Nat) ->
  {W.forwarded_frame(Y.whole(size,fields),k) == W.forwarded_frame(size,W.forwarded_frame(fields,k)) : Nat}:
  {==}

def allowance(+run: W.Code,+size: W.Code,+pic: W.Code) ->
  {W.allowance(whole(run,size,pic)) ==
   W.forwarded_frame(run,W.forwarded_frame(size,W.forwarded_frame(pic,W.scratch()))) : Nat}:
  {==}

def budget(+d: Nat,+n: Nat) -> {W.allowance(whole(M.whole(C.whole(C.size(d,n))),V.linked(d,n),image(d,n))) == W.scratch() : Nat}:
  +size = V.linked(d,n)
  +fields = I.linked(d,n)
  +run = M.whole(C.whole(C.size(d,n)))
  +pic = image(d,n)
  +k = W.scratch()
  %Equal.sym(Nat,W.allowance(whole(M.whole(C.whole(C.size(d,n))),V.linked(d,n),image(d,n))),W.forwarded_frame(run,W.forwarded_frame(size,W.forwarded_frame(pic,k))),
    allowance(run,size,pic)) : {_ == k : Nat}
  %Equal.sym(Nat,W.forwarded_frame(pic,k),W.forwarded_frame(size,W.forwarded_frame(fields,k)),image_frame(size,fields,k)) :
    {W.forwarded_frame(run,W.forwarded_frame(size,_)) == k : Nat}
  %Equal.sym(Nat,W.forwarded_frame(fields,k),k,fields_frame(d,n,k)) :
    {W.forwarded_frame(run,W.forwarded_frame(size,W.forwarded_frame(size,_))) == k : Nat}
  %Equal.sym(Nat,W.forwarded_frame(size,k),k,size_frame(d,n,k)) :
    {W.forwarded_frame(run,W.forwarded_frame(size,_)) == k : Nat}
  %Equal.sym(Nat,W.forwarded_frame(size,k),k,size_frame(d,n,k)) : {W.forwarded_frame(run,_) == k : Nat}
  %Equal.sym(Nat,W.forwarded_frame(run,k),W.forwarded_frame(size,k),scan_frame(size,k)) : {_ == k : Nat}
  size_frame(d,n,k)
