import Base
import ./Bits.bend as B
import ./CacheRound.bend as C
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./Signed.bend as Z
import ./SpongeBytes.bend as Y
import ./SpongeCode.bend as O
import ./SpongeMix.bend as X
import ./SpongePath.bend as P
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./Wasm.bend as W

# The code of one trip, cut after each load and after each part of the round.
def tail3() -> W.Code: O.front(17n,O.back(180n,O.ops()),O.back(197n,O.ops()))
def tail2() -> W.Code: O.front(20n,O.back(160n,O.ops()),tail3())
def tail1() -> W.Code: O.front(18n,O.back(142n,O.ops()),tail2())
def load7() -> W.Code: O.front(18n,O.back(124n,O.ops()),tail1())
def load6() -> W.Code: O.front(18n,O.back(106n,O.ops()),load7())
def load5() -> W.Code: O.front(18n,O.back(88n,O.ops()),load6())
def load4() -> W.Code: O.front(18n,O.back(70n,O.ops()),load5())
def load3() -> W.Code: O.front(18n,O.back(52n,O.ops()),load4())
def load2() -> W.Code: O.front(18n,O.back(34n,O.ops()),load3())
def load1() -> W.Code: O.front(18n,O.back(16n,O.ops()),load2())
def load0() -> W.Code: O.front(12n,O.back(4n,O.ops()),load1())
def whole() -> W.Code: O.front(4n,O.ops(),load0())

def cut() -> {whole() == O.ops() : W.Code}:
  {==}

# The locals and the values at the end of the round. Every step names the
# results of the step before it.
def end4(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat, +q: Nat, +v19: Nat, +v20: Nat, +v21: Nat, +v22: Nat, +to: Nat) -> W.Locals:
  X.set4(v12,q,v19,v18,v20,v21,v22,to,X.set3(v15,v16,z,v17,v18,X.set2(v10,v11,v13,v14,y,v15,X.set1(v,b,v10,v11,x,v12,X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)))))

def end3(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat) -> W.Locals:
  end4(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15,v16,z,v17,v18,C.rotate(v12,17n,47n),B.exclusive(64n,C.rotate(v12,17n,47n),v18),C.rotate(v18,32n,32n),B.exclusive(64n,v16,v),S.sum(64n,w,1n),S.sum(64n,pos,8n))

def end2(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat) -> W.Locals:
  end3(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15,S.sum(64n,v13,v15),C.rotate(v15,21n,43n),B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15)),S.sum(64n,v14,v12))

def end1(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat) -> W.Locals:
  end2(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,C.rotate(v11,32n,32n),S.sum(64n,c,v10),C.rotate(v10,16n,48n),B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,c,v10)))

def end0(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat) -> W.Locals:
  end1(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,B.exclusive(64n,d,v),S.sum(64n,a,b),C.rotate(b,13n,51n),B.exclusive(64n,C.rotate(b,13n,51n),S.sum(64n,a,b)))

def run3(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat, +m: Nat) ->
  {P.step(O.back(197n,O.ops()),W.Run{X.set3(v15,v16,z,v17,v18,X.set2(v10,v11,v13,v14,y,v15,X.set1(v,b,v10,v11,x,v12,X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)))),W.EmptyStack{},st},m) == W.Jump{0n,end3(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15,v16,z,v17,v18),st} : W.Flow}:
  X.part4(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,v,v10,v11,x,v12,v13,v14,y,v15,v16,z,v17,v18,m)

def run2(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +m: Nat) ->
  {P.step(tail3(),W.Run{X.set2(v10,v11,v13,v14,y,v15,X.set1(v,b,v10,v11,x,v12,X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls))),W.EmptyStack{},st},m) == W.Jump{0n,end2(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15),st} : W.Flow}:
  %run3(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,v,v10,v11,x,v12,v13,v14,y,v15,S.sum(64n,v13,v15),C.rotate(v15,21n,43n),B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15)),S.sum(64n,v14,v12),m) : {P.step(tail3(),W.Run{X.set2(v10,v11,v13,v14,y,v15,X.set1(v,b,v10,v11,x,v12,X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls))),W.EmptyStack{},st},m) == _ : W.Flow}
  X.part3(O.back(197n,O.ops()),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,v,v10,v11,x,v12,v13,v14,y,v15,m)

def run1(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +m: Nat) ->
  {P.step(tail2(),W.Run{X.set1(v,b,v10,v11,x,v12,X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),W.EmptyStack{},st},m) == W.Jump{0n,end1(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12),st} : W.Flow}:
  %run2(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,v,v10,v11,x,v12,C.rotate(v11,32n,32n),S.sum(64n,c,v10),C.rotate(v10,16n,48n),B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,c,v10)),m) : {P.step(tail2(),W.Run{X.set1(v,b,v10,v11,x,v12,X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),W.EmptyStack{},st},m) == _ : W.Flow}
  X.part2(tail3(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,v,v10,v11,x,v12,m)

def mixed(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +m: Nat) ->
  {P.step(tail1(),W.Run{X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),Y.word(v),st},m) == W.Jump{0n,end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v),st} : W.Flow}:
  %run1(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,v,B.exclusive(64n,d,v),S.sum(64n,a,b),C.rotate(b,13n,51n),B.exclusive(64n,C.rotate(b,13n,51n),S.sum(64n,a,b)),m) : {P.step(tail1(),W.Run{X.start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),Y.word(v),st},m) == _ : W.Flow}
  X.part1(tail2(),r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,st,v,m)

# The next trip starts from the mixed words.
def Next(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, s: T.Sponge, +pos: Nat, +ls: W.Locals) -> Data:
  match s:
    case T.Lanes{a,b,c,d,w}: {X.reads(ls) == X.values(r,h,xs,ptr,lim,a,b,c,d,w,pos) : List<&2,W.Slot>}

def lanes3(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat) -> T.Sponge:
  T.Lanes{B.exclusive(64n,v16,v),B.exclusive(64n,C.rotate(v12,17n,47n),v18),C.rotate(v18,32n,32n),v17,S.sum(64n,w,1n)}
def lanes2(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat) -> T.Sponge: lanes3(r,h,xs,ptr,lim,a,b,c,d,w,pos,v,v10,v11,x,v12,v13,v14,y,v15,S.sum(64n,v13,v15),C.rotate(v15,21n,43n),B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15)),S.sum(64n,v14,v12))
def lanes1(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat) -> T.Sponge: lanes2(r,h,xs,ptr,lim,a,b,c,d,w,pos,v,v10,v11,x,v12,C.rotate(v11,32n,32n),S.sum(64n,c,v10),C.rotate(v10,16n,48n),B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,c,v10)))
def lanes0(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +v: Nat) -> T.Sponge: lanes1(r,h,xs,ptr,lim,a,b,c,d,w,pos,v,B.exclusive(64n,d,v),S.sum(64n,a,b),C.rotate(b,13n,51n),B.exclusive(64n,C.rotate(b,13n,51n),S.sum(64n,a,b)))

def next3(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat) -> Next(r,h,xs,ptr,lim,lanes3(r,h,xs,ptr,lim,a,b,c,d,w,pos,v,v10,v11,x,v12,v13,v14,y,v15,v16,z,v17,v18),S.sum(64n,pos,8n),end3(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15,v16,z,v17,v18)):
  X.left(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15,v16,z,v17,v18,C.rotate(v12,17n,47n),B.exclusive(64n,C.rotate(v12,17n,47n),v18),C.rotate(v18,32n,32n),B.exclusive(64n,v16,v),S.sum(64n,w,1n),S.sum(64n,pos,8n))
def next2(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat) -> Next(r,h,xs,ptr,lim,lanes2(r,h,xs,ptr,lim,a,b,c,d,w,pos,v,v10,v11,x,v12,v13,v14,y,v15),S.sum(64n,pos,8n),end2(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15)):
  next3(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15,S.sum(64n,v13,v15),C.rotate(v15,21n,43n),B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15)),S.sum(64n,v14,v12))
def next1(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat) -> Next(r,h,xs,ptr,lim,lanes1(r,h,xs,ptr,lim,a,b,c,d,w,pos,v,v10,v11,x,v12),S.sum(64n,pos,8n),end1(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12)):
  next2(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,C.rotate(v11,32n,32n),S.sum(64n,c,v10),C.rotate(v10,16n,48n),B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,c,v10)))
def next0(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat) -> Next(r,h,xs,ptr,lim,lanes0(r,h,xs,ptr,lim,a,b,c,d,w,pos,v),S.sum(64n,pos,8n),end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v)):
  next1(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,B.exclusive(64n,d,v),S.sum(64n,a,b),C.rotate(b,13n,51n),B.exclusive(64n,C.rotate(b,13n,51n),S.sum(64n,a,b)))

def fed(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +v: Nat) -> {lanes0(r,h,xs,ptr,lim,a,b,c,d,w,pos,v) == T.feed(T.Lanes{a,b,c,d,w},v) : T.Sponge}:
  {==}

def next(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat) -> Next(r,h,xs,ptr,lim,T.feed(T.Lanes{a,b,c,d,w},v),S.sum(64n,pos,8n),end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v)):
  %fed(r,h,xs,ptr,lim,a,b,c,d,w,pos,v) : Next(r,h,xs,ptr,lim,_,S.sum(64n,pos,8n),end0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v))
  next0(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v)
