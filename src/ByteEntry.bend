import Base
import ./ByteClass.bend as D
import ./ByteFrame.bend as R
import ./ByteGuard.bend as H
import ./ByteRound.bend as U
import ./ByteTests.bend as X
import ./FieldMachine.bend as F
import ./FieldMemo.bend as P
import ./Memo.bend as M
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def rows(e: Nat, ys: List<&2,List<&2,Nat>>) -> W.Slot:
  cols : W.Slot = W.Column{0n,0n,W.Word{},W.Column{24n,3n,W.Word{},W.Column{32n,4n,W.Word{},
    W.Column{80n,10n,W.Word{},W.Column{88n,11n,W.Word{},W.Column{152n,23n,W.Word{},W.Unknown{}}}}}}}
  W.Rows{e,180n,cols,ys}

# Retain the old values of dead locals in all three incoming paths.
# Registers 0, 1 and 6 are live. The global flag survives the frame.
def frame(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,f: Bool,
          +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+bits: Nat,+known: W.Slot) -> W.Locals:
  +r = rows(e,ys)
  +header : W.Slot = W.Header{a,r}
  +tree = R.tree(xs,ys,i,p,d,h,e,a)
  ls = T.word_inputs(xs,ys,i,f,p,d,h,e,a)
  init : W.Locals = W.SetAt{4n,W.Flag{False{}},W.SetAt{9n,W.Long{i},W.SetAt{3n,tree,ls}}}
  ty : W.Locals = W.SetAt{6n,W.Long{D.cell(ys,i,0n)},W.SetAt{10n,r,W.SetAt{3n,header,W.SetAt{5n,header,init}}}}
  read : W.Locals = W.SetAt{5n,W.Flag{False{}},W.SetAt{4n,W.Flag{False{}},W.SetAt{6n,W.Long{i},W.SetAt{3n,tree,ty}}}}
  old : W.Locals = W.SetAt{9n,W.Long{D.cell(ys,i,23n)},W.SetAt{9n,r,W.SetAt{3n,header,read}}}
  slot : W.Locals = W.SetAt{6n,known,W.SetAt{7n,known,W.SetAt{6n,W.Long{bits},W.SetAt{8n,W.Long{bits},old}}}}
  W.SetAt{6n,W.Long{D.cell(ys,i,4n)},W.SetAt{6n,r,W.SetAt{3n,header,slot}}}

def loop(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, f: Bool,
         +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,m: Nat,bits: Nat,known: W.Slot) -> S.Value:
  ls = frame(xs,ys,i,f,p,d,h,e,a,bits,known)
  entry = R.start(xs,ys,i,D.cell(ys,i,4n),p,d,h,e,a,ls)
  R.run(xs,ys,S.rows(xs),entry,m,1n+S.rows(xs))

def raw(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, f: Bool,
        p: Nat,d: Nat,h: Nat,e: Nat,a: Nat,m: Nat) -> S.Value:
  W.walk_framed(T.code(),T.word_inputs(xs,ys,i,f,p,d,h,e,a),m,ys,5n,S.Good{D.record(xs,ys)},xs)

def body(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
         +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat) -> S.Value:
  +bits = M.extract(D.cell(ys,i,23n),0n)
  H.run(xs,ys,i,F.machine(xs,ys,i,f,False{}),
    loop(xs,ys,i,f,p,d,h,e,a,m,bits,W.Long{S.signed_shift(bits,1n)}),
    loop(xs,ys,i,f,p,d,h,e,a,m,bits,W.Limit{True{},0n}),
    loop(xs,ys,i,f,p,d,h,e,a,m,0n,W.Limit{True{},0n}))

def enter(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
          +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat) ->
  {raw(xs,ys,i,f,p,d,h,e,a,m) == body(xs,ys,i,f,p,d,h,e,a,m) : S.Value}:
  {==}

def scan(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
         +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat,+bits: Nat,+known: W.Slot) ->
  {loop(xs,ys,i,f,p,d,h,e,a,m,bits,known) == U.goal(1n+S.rows(xs),xs,ys,i,D.cell(ys,i,4n),f) : S.Value}:
  U.scan(xs,ys,i,f,p,d,h,e,a,m,frame(xs,ys,i,f,p,d,h,e,a,bits,known),{==})

def result(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
           +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat) ->
  {raw(xs,ys,i,f,p,d,h,e,a,m) == X.source(xs,ys,i,f,False{},S.Modulo{m}) : S.Value}:
  +bits = M.extract(D.cell(ys,i,23n),0n)
  +value : W.Slot = W.Long{S.signed_shift(bits,1n)}
  +unknown : W.Slot = W.Limit{True{},0n}
  +code = raw(xs,ys,i,f,p,d,h,e,a,m)
  +policy : S.Policy = S.Modulo{m}
  +yes = F.machine(xs,ys,i,f,True{})
  +no = F.machine(xs,ys,i,f,False{})
  %F.execution(f,xs,ys,i,True{},m) :
    {code == X.expression(xs,ys,i,False{},policy,_,P.source(xs,ys,i,f,False{},False{},policy)) : S.Value}
  %F.execution(f,xs,ys,i,False{},m) : {code == X.expression(xs,ys,i,False{},policy,yes,_) : S.Value}
  %H.select(xs,ys,i,no,yes,loop(xs,ys,i,f,p,d,h,e,a,m,bits,value),loop(xs,ys,i,f,p,d,h,e,a,m,bits,unknown),
    loop(xs,ys,i,f,p,d,h,e,a,m,0n,unknown),m,scan(xs,ys,i,f,p,d,h,e,a,m,bits,value),
    scan(xs,ys,i,f,p,d,h,e,a,m,bits,unknown),scan(xs,ys,i,f,p,d,h,e,a,m,0n,unknown)) :
    {code == _ : S.Value}
  enter(xs,ys,i,f,p,d,h,e,a,m)
