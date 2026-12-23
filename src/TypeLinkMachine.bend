import Base
import ./CodeSplit.bend as C
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeLink.bend as T
import ./Wasm.bend as W

def columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}

def table(+at: Nat, data: Nat, header: Nat, rows: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Header{header,W.Rows{data,16n,W.SliceAt{at,columns()},rows}}

def fields(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat) -> W.Slot:
  W.Entry{68n,16n,table(68n,d0,h0,a),W.Entry{72n,17n,table(72n,d1,h1,b),W.Unknown{}}}

def drive(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  W.drive(~W.advance_step,~W.bounded,code,f,m,limit,limit,48n)

# Everything behind the loop, given the way the loop was left.
def resumed(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  W.observe(W.leave(drive(C.after(178n,C.body(code)),W.leave(f),m,limit)))

def finished(f: W.Flow, +m: Nat, +limit: Nat) -> {drive(W.End{},f,m,limit) == f : W.Flow}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Fork{b,l,r}: {==}
    case W.Trap{}: {==}

def body(+code: W.Code) -> W.Code:
  C.body(C.block(177n,C.body(code)))

def frame(+i: Nat, +k: Nat, p: W.Slot, +at: Nat, +r: Nat, +old: W.Slot, +x: W.Slot, +y: W.Slot, +z: W.Slot, +w: W.Slot, tail: W.Locals) -> W.Locals:
  W.SetAt{8n,w,W.SetAt{7n,z,W.SetAt{6n,y,W.SetAt{5n,W.Long{at},W.SetAt{4n,p,W.SetAt{3n,W.Long{k},
  W.SetAt{2n,x,W.SetAt{1n,W.Long{i},W.SetAt{0n,W.Mutable{r,0n,old},tail}}}}}}}}}

# One visit tests the sign and the limit before it reads the next link.
def visit(+low: Cmp, +last: Cmp, +fits: Cmp, +leave: S.Value, +again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(low)),leave,S.choose(S.bit(Cmp.is_ge(last)),leave,
    S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},S.choose(S.bit(Cmp.is_lt(fits)),again,S.Fault{}))))

def ending(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, gap: S.Value) -> S.Value:
  T.ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),gap)

def same(+low: Cmp, +last: Cmp, +fits: Cmp, +leave: S.Value, +again: S.Value,
         +a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +gap: S.Value, +later: S.Value,
         stop: {leave == ending(a,ys,i,k,gap) : S.Value}, more: {again == ending(a,ys,i,k,later) : S.Value}) ->
  {visit(low,last,fits,leave,again) == ending(a,ys,i,k,Bool.pick(S.Value,Bool.and(Cmp.is_ge(low),Cmp.is_lt(last)),
     S.within(Cmp.is_lt(fits),later),gap)) : S.Value}:
  match low last fits:
    case LT{} _ _: stop
    case EQ{} LT{} LT{}: more
    case EQ{} LT{} EQ{}: {==}
    case EQ{} LT{} GT{}: {==}
    case EQ{} EQ{} _: stop
    case EQ{} GT{} _: stop
    case GT{} LT{} LT{}: more
    case GT{} LT{} EQ{}: {==}
    case GT{} LT{} GT{}: {==}
    case GT{} EQ{} _: stop
    case GT{} GT{} _: stop
