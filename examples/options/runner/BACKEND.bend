import Base
import ./Capture.bend as Capture
import ./Goose.bend as G
import ./LAWS.bend as L
import ./OptionChain.bend as O
import ./PROOF.bend as User
import ./RecordCompare.bend as R
import ./Semantics.bend as S
import ./StaticCompare.bend as C
import ./StaticViews.bend as V
import ./Target.bend as Target
import ./Wasm.bend as W

def shape() -> O.Shape:
  O.Shape{R.Eleven{},218n,9n,18n}

# The static names in the order of the comparisons, with the numbers
# they select.
def arms(i2: Nat, i3: Nat, i4: Nat, i5: Nat, i6: Nat, i7: Nat, i8: Nat) -> List<&2,O.Arm>:
  [O.Arm{0n,O.Name{V.At{35n,79n,1n,4n},i2,L.auto()},Nil{}},
   O.Arm{1n,O.Name{V.At{14n,81n,1n,8n},i4,L.wasmtime()},Nil{}},
   O.Arm{2n,O.Name{V.At{22n,81n,1n,5n},i5,L.winch()},Nil{}},
   O.Arm{3n,O.Name{V.At{31n,80n,1n,9n},i3,L.wtime_aot()},Nil{}},
   O.Arm{4n,O.Name{V.At{27n,81n,1n,14n},i6,L.wtime_aot_fast()},Nil{}},
   O.Arm{5n,O.Name{V.At{41n,81n,1n,5n},i7,L.wtime()},Nil{}},
   O.Arm{6n,O.Name{V.At{46n,81n,1n,4n},i8,L.node()},Nil{}}]

def rest(bad: Bool) -> W.Slot:
  W.Entry{196n,42n,W.Flag{bad},W.Unknown{}}

def err() -> W.Immediate:
  W.Groups{32n,0n}

def error() -> W.Code:
  R.rejection(R.Eleven{},V.At{50n,81n,1n,80n},V.At{116n,74n,1n,8n},V.At{124n,74n,1n,1n},err(),218n,196n)

def chain() -> W.Code:
  O.chain(arms(0n,0n,0n,0n,0n,0n,0n),shape(),0n,error())

def hello(ptr: Nat) -> R.Text:
  R.Bytes{ptr,[103n,111n,111n,115n,101n,119n,58n,32n]}

def line(ptr: Nat) -> R.Text:
  R.Bytes{ptr,[10n]}

def told(ptr: Nat) -> R.Text:
  R.Bytes{ptr,L.message()}

# The writes to stderr are recorded below the last observed field.
def failed(+old: Nat, +a: Nat, +b: Nat, +c: Nat) -> W.Slot:
  R.announced(O.number(shape(),old,rest(True{})),err(),R.packed(hello(a)),R.packed(told(c)),R.packed(line(b)))

def values(+choice: Maybe<&2,Nat>, +old: Nat, +bad: Bool, +a: Nat, +b: Nat, +c: Nat) ->
  {W.traced_snapshot(O.outcome(shape(),choice,rest(bad),failed(old,a,b,c)),50n,32n,33n) ==
   S.Good{L.outcome(old,bad,choice)} : S.Value}:
  match choice:
    case Some{n}: {==}
    case None{}: {==}

def checked(+old: Nat, +bad: Bool, +value: List<&2,Nat>, +ptr: Nat, +record: Nat,
            +i0: Nat, +i1: Nat, +i2: Nat, +i3: Nat, +i4: Nat, +i5: Nat, +i6: Nat, +i7: Nat, +i8: Nat, +i9: Nat, +m: Nat) ->
  {W.run_traced(Target.code(),Target.inputs(old,bad,value,ptr,record,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9),m,50n,32n,33n) ==
   S.Good{L.outcome(old,bad,L.number(value))} : S.Value}:
  +ls = Target.inputs(old,bad,value,ptr,record,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9)
  +images = W.shared(ls)
  +o : R.Owner = R.Held{record,O.number(shape(),old,rest(bad))}
  +names = arms(i2,i3,i4,i5,i6,i7,i8)
  +x : C.Args = C.Inputs{value,Nil{},ptr,0n}
  +last = failed(old,i0,i1,i9)
  +start = O.number(shape(),old,rest(bad))
  +out = O.outcome(shape(),L.number(value),rest(bad),last)
  Equal.trans(S.Value,W.run_traced(Target.code(),ls,m,50n,32n,33n),W.traced_snapshot(out,50n,32n,33n),
    S.Good{L.outcome(old,bad,L.number(value))},
    R.finish(W.exec(chain(),R.run(ls,start),m),out,m,50n,32n,33n,
      O.execute(names,shape(),0n,error(),o,ptr,value,images,old,rest(bad),last,ls,m,
        +at => frame => R.reject(R.Eleven{},o,x,images,V.At{50n,81n,1n,80n},
          V.At{116n,74n,1n,8n},V.At{124n,74n,1n,1n},err(),218n,96n,at,start,told(i9),hello(i0),line(i1),
          last,m,{==},{==},{==},+z => {==},R.twice(o,x,images,at,frame)),
        (({==},Unit{}),
         ({==},Unit{}),
         ({==},Unit{}),
         ({==},Unit{}),
         ({==},Unit{}),
         ({==},Unit{}),
         ({==},Unit{}),
         Unit{}),{==})),
    values(L.number(value),old,bad,i0,i1,i9))

def Target.execution(p0,p1,p2,ptr2,record,image0,image1,image2,image3,image4,image5,image6,image7,image8,image9,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +m = m
  %Equal.sym(S.Value,G.eval(Capture.tree(),Capture.inputs(p0,p1,p2),S.Modulo{m}),S.Good{L.outcome(p0,p1,L.number(p2))},
    User.exact(S.Modulo{m},p0,p1,p2)) :
    {W.run_traced(Target.code(),Target.inputs(p0,p1,p2,ptr2,record,image0,image1,image2,image3,image4,image5,image6,image7,image8,image9),m,50n,32n,33n) == _ : S.Value}
  checked(p0,p1,p2,ptr2,record,image0,image1,image2,image3,image4,image5,image6,image7,image8,image9,m)
