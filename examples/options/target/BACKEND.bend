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
  O.Shape{R.Thirteen{},218n,0n,16n}

# The static names in the order of the comparisons, with the numbers
# they select.
def arms(i2: Nat, i3: Nat, i4: Nat, i5: Nat, i6: Nat, i7: Nat, i8: Nat, i9: Nat, i10: Nat) -> List<&2,O.Arm>:
  [O.Arm{0n,O.Name{V.At{3n,80n,1n,11n},i2,L.wasm_direct()},Nil{}},
   O.Arm{1n,O.Name{V.At{14n,80n,1n,6n},i3,L.native()},[O.Name{V.At{20n,80n,1n,1n},i4,L.cc()}]},
   O.Arm{2n,O.Name{V.At{21n,80n,1n,3n},i5,L.aot()},[O.Name{V.At{24n,80n,1n,7n},i6,L.aot_x64()},
             O.Name{V.At{31n,80n,1n,9n},i7,L.wtime_aot()},
             O.Name{V.At{40n,80n,1n,13n},i8,L.wtime_aot_x64()}]},
   O.Arm{3n,O.Name{V.At{53n,80n,1n,11n},i9,L.aot_aarch64()},[O.Name{V.At{64n,80n,1n,17n},i10,L.wtime_aot_aarch64()}]}]

# Whether a target was given lies between the number and the rejected flag.
def given(set: Bool, bad: Bool) -> W.Slot:
  W.Entry{108n,17n,W.Flag{set},W.Entry{196n,42n,W.Flag{bad},W.Unknown{}}}

# The body first records that a target was given.
def rest(bad: Bool) -> W.Slot:
  given(True{},bad)

def err() -> W.Immediate:
  W.Groups{32n,0n}

def error() -> W.Code:
  R.rejection(R.Thirteen{},V.At{81n,80n,1n,61n},V.At{116n,74n,1n,8n},V.At{124n,74n,1n,1n},err(),218n,196n)

def chain() -> W.Code:
  O.chain(arms(0n,0n,0n,0n,0n,0n,0n,0n,0n),shape(),0n,error())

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

def checked(+old: Nat, +set: Bool, +bad: Bool, +value: List<&2,Nat>, +ptr: Nat, +record: Nat,
            +i0: Nat, +i1: Nat, +i2: Nat, +i3: Nat, +i4: Nat, +i5: Nat, +i6: Nat, +i7: Nat, +i8: Nat, +i9: Nat, +i10: Nat, +i11: Nat, +m: Nat) ->
  {W.run_traced(Target.code(),Target.inputs(old,set,bad,value,ptr,record,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11),m,50n,32n,33n) ==
   S.Good{L.outcome(old,bad,L.number(value))} : S.Value}:
  +args = Target.inputs(old,set,bad,value,ptr,record,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11)
  +images = W.shared(args)
  +initial = O.number(shape(),old,given(set,bad))
  +o : R.Owner = R.Held{record,initial}
  +ls : W.Locals = W.SetAt{12n,W.Flag{True{}},W.SetAt{11n,W.Mutable{record,108n,initial},args}}
  +names = arms(i2,i3,i4,i5,i6,i7,i8,i9,i10)
  +x : C.Args = C.Inputs{value,Nil{},ptr,0n}
  +last = failed(old,i0,i1,i11)
  +start = O.number(shape(),old,rest(bad))
  +out = O.outcome(shape(),L.number(value),rest(bad),last)
  Equal.trans(S.Value,W.run_traced(Target.code(),args,m,50n,32n,33n),W.traced_snapshot(out,50n,32n,33n),
    S.Good{L.outcome(old,bad,L.number(value))},
    R.finish(W.exec(chain(),R.run(ls,start),m),out,m,50n,32n,33n,
      O.execute(names,shape(),0n,error(),o,ptr,value,images,old,rest(bad),last,ls,m,
        +at => frame => R.reject(R.Thirteen{},o,x,images,V.At{81n,80n,1n,61n},
          V.At{116n,74n,1n,8n},V.At{124n,74n,1n,1n},err(),218n,96n,at,start,told(i11),hello(i0),line(i1),
          last,m,{==},{==},{==},+z => {==},R.twice(o,x,images,at,frame)),
        (({==},Unit{}),
         (({==},Unit{}),({==},Unit{})),
         (({==},Unit{}),({==},Unit{}),({==},Unit{}),({==},Unit{})),
         (({==},Unit{}),({==},Unit{})),
         Unit{}),{==})),
    values(L.number(value),old,bad,i0,i1,i11))

def Target.execution(p0,p1,p2,p3,ptr3,record,image0,image1,image2,image3,image4,image5,image6,image7,image8,image9,image10,image11,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +m = m
  %Equal.sym(S.Value,G.eval(Capture.tree(),Capture.inputs(p0,p1,p2,p3),S.Modulo{m}),S.Good{L.outcome(p0,p2,L.number(p3))},
    User.exact(S.Modulo{m},p0,p1,p2,p3)) :
    {W.run_traced(Target.code(),Target.inputs(p0,p1,p2,p3,ptr3,record,image0,image1,image2,image3,image4,image5,image6,image7,image8,image9,image10,image11),m,50n,32n,33n) == _ : S.Value}
  checked(p0,p1,p2,p3,ptr3,record,image0,image1,image2,image3,image4,image5,image6,image7,image8,image9,image10,image11,m)
