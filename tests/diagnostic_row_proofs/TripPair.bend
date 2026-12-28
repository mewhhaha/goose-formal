import Base
import ./Wasm.bend as W
import ./Signed.bend as Z
import ./TripBank.bend as B

# A bad current or previous index aborts the row. When i <= 1 the
# second index is never evaluated and the default prior character
# remains in the i32 flag representation.
type Letters is Data:
  Invalid{}
  LettersAt{a:Nat,b:Nat,ls:W.Locals}

def pair(+ca:Nat,+prior:Nat,+ls:W.Locals,+next:W.Locals,ok:Bool,skip:Bool,valid:Bool) -> Letters:
  Bool.pick(Letters,ok,Bool.pick(Letters,skip,LettersAt{ca,0n,ls},
    Bool.pick(Letters,valid,LettersAt{ca,prior,next},Invalid{})),Invalid{})

def setup(end:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{12n,W.Long{end},W.SetAt{11n,W.Long{1n},ls}}

def Ready(+start:W.Locals,+i:Nat,+end:Nat,+skip:Bool,letters:Letters) -> Data:
  match letters:
    case Invalid{}: {0n == 0n : Nat}
    case LettersAt{ca,b,ls}:
      {B.live(setup(end,ls)) ==
       B.live(B.activate(i,1n,i,ca,Bool.pick(W.Slot,skip,W.Flag{False{}},W.Small{b}),end,start)) : W.Locals}

def checked(+start:W.Locals,+i:Nat,+end:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,+next:W.Locals,
            +ok:Bool,+skip:Bool,+valid:Bool,
            initial:{B.live(setup(end,ls)) == B.live(B.activate(i,1n,i,ca,W.Flag{False{}},end,start)) : W.Locals},
            other:{B.live(setup(end,next)) == B.live(B.activate(i,1n,i,ca,W.Small{prior},end,start)) : W.Locals}) ->
  Ready(start,i,end,skip,pair(ca,prior,ls,next,ok,skip,valid)):
  match ok skip valid:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: other
    case True{} True{} False{}: initial
    case True{} True{} True{}: initial

def Aligned(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,+i:Nat,letters:Letters) -> Data:
  Ready(B.row(p,xs,q,ys,limit,i),i,B.cols(ys),Cmp.is_le(Z.compare(i,1n)),letters)

def reset(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,
          ok:Aligned(p,xs,q,ys,limit,i,LettersAt{ca,prior,ls})) ->
  {W.new_round(32n,setup(B.cols(ys),ls)) ==
   B.seen(B.cell(p,xs,q,ys,limit,i,1n,i,ca,prior),setup(B.cols(ys),ls)) : W.Locals}:
  B.reset(setup(B.cols(ys),ls),B.cell(p,xs,q,ys,limit,i,1n,i,ca,prior),ok)
