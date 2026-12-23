import Base
import ./Bits.bend as B
import ./CacheRound.bend as C
import ./Semantics.bend as S
import ./SpongeBytes.bend as Y
import ./SpongeCode.bend as O
import ./SpongePath.bend as P
import ./Wasm.bend as W

# The locals written by the four parts of one mixing round. Each value is
# a variable, so a part never repeats the arithmetic of an earlier one.
def set1(+v: Nat, +b: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{v12},W.SetAt{8n,W.Long{x},W.SetAt{23n,W.Long{b},W.SetAt{2n,W.Long{v11},W.SetAt{5n,W.Long{v10},W.SetAt{22n,W.Long{v},ls}}}}}}

def set2(+v10: Nat, +v11: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{v15},W.SetAt{10n,W.Long{y},W.SetAt{23n,W.Long{v10},W.SetAt{4n,W.Long{v14},W.SetAt{2n,W.Long{v13},W.SetAt{9n,W.Long{v13},W.SetAt{23n,W.Long{v11},ls}}}}}}}

def set3(+v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{v18},W.SetAt{5n,W.Long{v17},W.SetAt{11n,W.Long{z},W.SetAt{23n,W.Long{v15},W.SetAt{2n,W.Long{v16},ls}}}}}

def set4(+v12: Nat, +q: Nat, +v19: Nat, +v18: Nat, +v20: Nat, +v21: Nat, +v22: Nat, +to: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{to},W.SetAt{6n,W.Long{v22},W.SetAt{2n,W.Long{v21},W.SetAt{4n,W.Long{v20},W.SetAt{13n,W.Long{v20},W.SetAt{23n,W.Long{v18},W.SetAt{3n,W.Long{v19},W.SetAt{12n,W.Long{q},W.SetAt{23n,W.Long{v12},ls}}}}}}}}}

def start(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals) -> W.Locals:
  Y.temps(7n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls))

def part1(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +m: Nat) ->
  {P.step(O.front(18n,O.back(142n,O.ops()),rest),W.Run{start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),Y.word(v),st},m) ==
    P.step(rest,W.Run{set1(v,b,B.exclusive(64n,d,v),S.sum(64n,a,b),C.rotate(b,13n,51n),B.exclusive(64n,C.rotate(b,13n,51n),S.sum(64n,a,b)),start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),W.EmptyStack{},st},m) : W.Flow}:
  {==}

def part2(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +m: Nat) ->
  {P.step(O.front(20n,O.back(160n,O.ops()),rest),W.Run{set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),W.EmptyStack{},st},m) ==
    P.step(rest,W.Run{set2(v10,v11,C.rotate(v11,32n,32n),S.sum(64n,c,v10),C.rotate(v10,16n,48n),B.exclusive(64n,C.rotate(v10,16n,48n),S.sum(64n,c,v10)),set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls))),W.EmptyStack{},st},m) : W.Flow}:
  {==}

def part3(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +m: Nat) ->
  {P.step(O.front(17n,O.back(180n,O.ops()),rest),W.Run{set2(v10,v11,v13,v14,y,v15,set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls))),W.EmptyStack{},st},m) ==
    P.step(rest,W.Run{set3(v15,S.sum(64n,v13,v15),C.rotate(v15,21n,43n),B.exclusive(64n,C.rotate(v15,21n,43n),S.sum(64n,v13,v15)),S.sum(64n,v14,v12),set2(v10,v11,v13,v14,y,v15,set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)))),W.EmptyStack{},st},m) : W.Flow}:
  {==}

def part4(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat, +m: Nat) ->
  {P.step(O.back(197n,O.ops()),W.Run{set3(v15,v16,z,v17,v18,set2(v10,v11,v13,v14,y,v15,set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)))),W.EmptyStack{},st},m) ==
    W.Jump{0n,set4(v12,C.rotate(v12,17n,47n),B.exclusive(64n,C.rotate(v12,17n,47n),v18),v18,C.rotate(v18,32n,32n),B.exclusive(64n,v16,v),S.sum(64n,w,1n),S.sum(64n,pos,8n),set3(v15,v16,z,v17,v18,set2(v10,v11,v13,v14,y,v15,set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls))))),st} : W.Flow}:
  {==}

# The next trip reads its values anew. First with any locals, then with the
# ones that the round left.
def board(slots: List<&2,W.Slot>, +ls: W.Locals) -> W.Locals:
  match slots:
    case s24 <> s21 <> s20 <> s7 <> s6 <> s5 <> s4 <> s3 <> s2 <> s1 <> s0 <> Nil{}:
      W.SetAt{24n,s24,W.SetAt{23n,W.get(ls,23n),W.SetAt{22n,W.get(ls,22n),W.SetAt{21n,s21,W.SetAt{20n,s20,W.SetAt{19n,W.get(ls,19n),W.SetAt{18n,W.get(ls,18n),W.SetAt{17n,W.get(ls,17n),W.SetAt{16n,W.get(ls,16n),W.SetAt{15n,W.get(ls,15n),W.SetAt{14n,W.get(ls,14n),W.SetAt{13n,W.get(ls,13n),W.SetAt{12n,W.get(ls,12n),W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,s7,W.SetAt{6n,s6,W.SetAt{5n,s5,W.SetAt{4n,s4,W.SetAt{3n,s3,W.SetAt{2n,s2,W.SetAt{1n,s1,W.SetAt{0n,s0,ls}}}}}}}}}}}}}}}}}}}}}}}}}
    case _: W.BaseLocals{}

def reads(+ls: W.Locals) -> List<&2,W.Slot>:
  [W.get(ls,24n),W.get(ls,21n),W.get(ls,20n),W.get(ls,7n),W.get(ls,6n),W.get(ls,5n),W.get(ls,4n),W.get(ls,3n),W.get(ls,2n),W.get(ls,1n),W.get(ls,0n)]

def values(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat) -> List<&2,W.Slot>:
  [W.Pointer{ptr,xs},W.Long{S.count(xs)},W.Long{lim},W.Long{pos},W.Long{w},W.Long{d},W.Long{c},W.Long{b},W.Long{a},
    W.Packed{ptr,S.count(xs),xs},W.Mutable{r,0n,h}]

def tallest() -> {W.highest(O.back(4n,O.ops()),20n) == 24n : Nat}:
  {==}

def header(rest: W.Code) -> W.Code:
  W.Step{W.Get{7n},W.Step{W.Get{20n},W.Step{W.GtS64{},W.Step{W.BrIf{1n},rest}}}}

def headed() -> {header(O.back(4n,O.ops())) == O.ops() : W.Code}:
  {==}

def renewed(+rest: W.Code, +ls: W.Locals) -> {W.prefix(1n+W.highest(rest,20n),ls) == W.resume_locals(header(rest),ls) : W.Locals}:
  {==}

def lined(+ls: W.Locals) -> {board(reads(ls),ls) == W.prefix(25n,ls) : W.Locals}:
  {==}

def refreshed(+ls: W.Locals) -> {board(reads(ls),ls) == W.resume_locals(O.ops(),ls) : W.Locals}:
  %headed() : {board(reads(ls),ls) == W.resume_locals(_,ls) : W.Locals}
  %renewed(O.back(4n,O.ops()),ls) : {board(reads(ls),ls) == _ : W.Locals}
  %Equal.sym(Nat,W.highest(O.back(4n,O.ops()),20n),24n,tallest()) : {board(reads(ls),ls) == W.prefix(1n+_,ls) : W.Locals}
  lined(ls)

def filled(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals) -> {board(values(r,h,xs,ptr,lim,a,b,c,d,w,pos),ls) == O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls) : W.Locals}:
  {==}

def resume(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +same: {reads(ls) == values(r,h,xs,ptr,lim,a,b,c,d,w,pos) : List<&2,W.Slot>}) ->
  {W.resume_locals(O.ops(),ls) == O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls) : W.Locals}:
  %refreshed(ls) : {_ == O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls) : W.Locals}
  %Equal.sym(List<&2,W.Slot>,reads(ls),values(r,h,xs,ptr,lim,a,b,c,d,w,pos),same) : {board(_,ls) == O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls) : W.Locals}
  filled(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)

def left(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat, +q: Nat, +v19: Nat, +v20: Nat, +v21: Nat, +v22: Nat, +to: Nat) ->
  {reads(set4(v12,q,v19,v18,v20,v21,v22,to,set3(v15,v16,z,v17,v18,set2(v10,v11,v13,v14,y,v15,set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)))))) == values(r,h,xs,ptr,lim,v21,v19,v20,v17,v22,to) : List<&2,W.Slot>}:
  {==}

def resumed(+r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +v: Nat, +v10: Nat, +v11: Nat, +x: Nat, +v12: Nat, +v13: Nat, +v14: Nat, +y: Nat, +v15: Nat, +v16: Nat, +z: Nat, +v17: Nat, +v18: Nat, +q: Nat, +v19: Nat, +v20: Nat, +v21: Nat, +v22: Nat, +to: Nat) ->
  {W.resume_locals(O.ops(),set4(v12,q,v19,v18,v20,v21,v22,to,set3(v15,v16,z,v17,v18,set2(v10,v11,v13,v14,y,v15,set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)))))) == O.ready(r,h,xs,ptr,lim,v21,v19,v20,v17,v22,to,set4(v12,q,v19,v18,v20,v21,v22,to,set3(v15,v16,z,v17,v18,set2(v10,v11,v13,v14,y,v15,set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)))))) : W.Locals}:
  resume(r,h,xs,ptr,lim,v21,v19,v20,v17,v22,to,set4(v12,q,v19,v18,v20,v21,v22,to,set3(v15,v16,z,v17,v18,set2(v10,v11,v13,v14,y,v15,set1(v,b,v10,v11,x,v12,start(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls))))),
    left(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls,v,v10,v11,x,v12,v13,v14,y,v15,v16,z,v17,v18,q,v19,v20,v21,v22,to))
