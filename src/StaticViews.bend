import Base
import ./Iteration.bend as I
import ./SelectedFlow.bend as P
import ./Sequence.bend as Q
import ./StaticCompare.bend as C
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Refine.bend as R

type Address is Data:
  At{low: Nat, mid: Nat, high: Nat, width: Nat}

def literal(z: Address) -> W.Instr:
  match z:
    case At{a,b,c,n}: W.StaticView{a,b,c,n}

def read(z: Address, ls: W.Locals) -> W.Slot:
  match z:
    case At{a,b,c,n}: W.read_view(ls,a,b,c,n)

def shared(+ls: W.Locals, +a: Nat, +b: Nat, +c: Nat, +n: Nat) ->
  {W.read_view(ls,a,b,c,n) == W.read_view(W.shared(ls),a,b,c,n) : W.Slot}:
  match ls:
    case W.SetAt{idx,x,prev}: shared(prev,a,b,c,n)
    case W.BaseLocals{}: {==}
    case W.EmptyPages{}: {==}
    case W.GlobalView{u,v,w,xs,prev}: {==}
    case W.ImageAt{u,v,w,p,xs,prev}: {==}
    case W.FlagAt{u,v,w,bit,prev}: {==}
    case W.VariablesAt{places,record,prev}: {==}
    case W.AnswersAt{slot,answers,prev}: {==}

def known(+z: Address, +ls: W.Locals) ->
  {read(z,ls) == read(z,W.shared(ls)) : W.Slot}:
  match z:
    case At{a,b,c,n}: shared(ls,a,b,c,n)

def bind(+z: Address, +ls: W.Locals, +images: W.Locals, +v: W.Slot,
         from: {W.shared(ls) == images : W.Locals}, bytes: {read(z,images) == v : W.Slot}) ->
  {read(z,ls) == v : W.Slot}:
  %bytes : {read(z,ls) == _ : W.Slot}
  %from : {read(z,ls) == read(z,_) : W.Slot}
  known(z,ls)

def get(r: C.Registers, tail: W.Code) -> W.Code:
  W.Step{W.Get{C.result(r)},tail}

def branch(+r: C.Registers, z: Address, tail: W.Code) -> W.Code:
  C.code(r,literal(z),get(r,tail))

def loaded(+r: C.Registers, z: Address, tail: W.Code, ls: W.Locals, m: Nat, arg: W.Slot) -> W.Flow:
  W.exec(W.Step{W.Set{C.left(r)},W.Step{literal(z),W.Step{W.Set{C.right(r)},
    W.Block{C.block(r),get(r,tail)}}}},W.push(arg,ls,W.EmptyStack{},W.Plain{W.Saved{}}),m)

def literal_loaded(+r: C.Registers, +x: C.Args, tail: W.Code, ls: W.Locals, m: Nat, v: W.Slot) -> W.Flow:
  W.exec(W.Step{W.Set{C.right(r)},W.Block{C.block(r),get(r,tail)}},
    W.Run{W.SetAt{C.left(r),C.source(x),ls},W.Push{v,W.EmptyStack{}},W.Plain{W.Saved{}}},m)

def load(+r: C.Registers, +x: C.Args, +z: Address, +tail: W.Code, +ls: W.Locals, +m: Nat) ->
  {loaded(r,z,tail,ls,m,C.source(x)) == literal_loaded(r,x,tail,ls,m,read(z,ls)) : W.Flow}:
  match x z:
    case C.Inputs{xs,ys,p,q} At{a,b,c,n}: {==}

def stored(+r: C.Registers, +x: C.Args, +tail: W.Code, +ls: W.Locals, +m: Nat) ->
  {literal_loaded(r,x,tail,ls,m,C.key(x)) ==
   W.exec(get(r,tail),C.evaluate(r,C.source(x),C.key(x),ls,m),m) : W.Flow}:
  match x:
    case C.Inputs{xs,ys,p,q}: {==}

def open_branch(+r: C.Registers, +x: C.Args, +z: Address, +tail: W.Code, +ls: W.Locals, +m: Nat,
               arg: {W.get(ls,0n) == C.source(x) : W.Slot}, bytes: {read(z,ls) == C.key(x) : W.Slot}) ->
  {W.exec(branch(r,z,tail),C.run(ls),m) ==
   W.exec(get(r,tail),C.evaluate(r,C.source(x),C.key(x),ls,m),m) : W.Flow}:
  +out = W.exec(get(r,tail),C.evaluate(r,C.source(x),C.key(x),ls,m),m)
  %Equal.sym(W.Slot,W.get(ls,0n),C.source(x),arg) : {loaded(r,z,tail,ls,m,_) == out : W.Flow}
  %Equal.sym(W.Flow,loaded(r,z,tail,ls,m,C.source(x)),literal_loaded(r,x,tail,ls,m,read(z,ls)),
    load(r,x,z,tail,ls,m)) : {_ == out : W.Flow}
  %Equal.sym(W.Slot,read(z,ls),C.key(x),bytes) : {literal_loaded(r,x,tail,ls,m,_) == out : W.Flow}
  stored(r,x,tail,ls,m)

def flag(value: Bool, ls: W.Locals) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{value},W.EmptyStack{}},W.Plain{W.Saved{}}}

def cell(r: C.Registers, value: Bool, ls: W.Locals) -> W.Locals:
  W.SetAt{C.result(r),W.Flag{value},ls}

def restored(+r: C.Registers, +x: C.Args, +images: W.Locals, +ls: W.Locals, b: Bool,
             ok: C.Frame(r,x,images,ls)) ->
  C.Frame(r,x,images,cell(r,b,ls)):
  match r:
    case C.Vertex{}: ok
    case C.Fragment{}: ok
    case C.Compute{}: ok
    case C.Parse{}: ok
    case C.Spmd{}: ok
    case C.Other{n}: ok

def pushed(+r: C.Registers, +b: Bool, +ls: W.Locals, +tail: W.Code, +m: Nat) ->
  {W.exec(get(r,tail),C.run(cell(r,b,ls)),m) == W.exec(tail,flag(b,cell(r,b,ls)),m) : W.Flow}:
  +i = C.result(r)
  %Equal.sym(Bool,Nat.is_eq(i,i),True{},Q.reflexive(i)) :
    {W.exec(tail,W.push(Bool.pick(W.Slot,_,W.Flag{b},W.get(ls,i)),cell(r,b,ls),W.EmptyStack{},W.Plain{W.Saved{}}),m) ==
     W.exec(tail,flag(b,cell(r,b,ls)),m) : W.Flow}
  {==}

def Suffix(r: C.Registers, x: C.Args, images: W.Locals, b: Bool, tail: W.Code, m: Nat, f: W.Flow) -> Type:
  &ls: W.Locals -> {P.path(f) == P.path(W.exec(tail,flag(b,ls),m)) : W.Flow} & C.Frame(r,x,images,ls)

def resume(+r: C.Registers, +x: C.Args, +images: W.Locals, +b: Bool, +tail: W.Code, +m: Nat,
           +f: W.Flow, proof: C.Found(r,x,images,b,P.path(f))) ->
  Suffix(r,x,images,b,tail,m,W.exec(get(r,tail),f,m)):
  (+ls,done,frame) = proof
  +out = cell(r,b,ls)
  +end = W.exec(tail,flag(b,out),m)
  (out,
    %pushed(r,b,ls,tail,m) :
      {P.path(W.exec(get(r,tail),f,m)) == P.path(_) : W.Flow}
    P.exec(get(r,tail),f,m,C.run(out),done),
    restored(r,x,images,ls,b,frame))

def duplicate_frame(+r: C.Registers, +x: C.Args, +images: W.Locals, +ls: W.Locals,
                    args: {W.get(ls,0n) == C.source(x) : W.Slot} & {W.get(ls,0n) == C.source(x) : W.Slot},
                    data: {W.shared(ls) == images : W.Locals} & {W.shared(ls) == images : W.Locals},
                    sp: {C.saved(r,ls) == W.Saved{} : W.Slot}) ->
  {W.get(ls,0n) == C.source(x) : W.Slot} & {W.shared(ls) == images : W.Locals} & C.Frame(r,x,images,ls):
  (a,b) = args
  (p,q) = data
  (a,p,b,q,sp)

def carry(+r: C.Registers, +x: C.Args, +images: W.Locals, +ls: W.Locals, +z: Address,
          +tail: W.Code, +m: Nat, bytes: {read(z,images) == C.key(x) : W.Slot},
          proof: {W.get(ls,0n) == C.source(x) : W.Slot} & {W.shared(ls) == images : W.Locals} & C.Frame(r,x,images,ls)) ->
  Suffix(r,x,images,Q.equal(C.first(x),C.second(x)),tail,m,W.exec(branch(r,z,tail),C.run(ls),m)):
  (arg,data,frame) = proof
  +f = C.evaluate(r,C.source(x),C.key(x),ls,m)
  %Equal.sym(W.Flow,W.exec(branch(r,z,tail),C.run(ls),m),W.exec(get(r,tail),f,m),
     open_branch(r,x,z,tail,ls,m,arg,bind(z,ls,images,C.key(x),data,bytes))) :
    Suffix(r,x,images,Q.equal(C.first(x),C.second(x)),tail,m,_)
  resume(r,x,images,Q.equal(C.first(x),C.second(x)),tail,m,f,C.match_bytes(r,x,images,ls,m,frame))

# The continuation sees the exact Boolean and keeps the original
# argument, static images, and saved stack pointer for later comparisons.
def execute(+r: C.Registers, +x: C.Args, +images: W.Locals, +ls: W.Locals, +z: Address,
            +tail: W.Code, +m: Nat, bytes: {read(z,images) == C.key(x) : W.Slot}, frame: C.Frame(r,x,images,ls)) ->
  Suffix(r,x,images,Q.equal(C.first(x),C.second(x)),tail,m,W.exec(branch(r,z,tail),C.run(ls),m)):
  (arg,data,sp) = frame
  carry(r,x,images,ls,z,tail,m,bytes,duplicate_frame(r,x,images,ls,
    R.duplicate(W.Slot,W.get(ls,0n),C.source(x),arg),R.duplicate(W.Locals,W.shared(ls),images,data),sp))
