import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Token.bend as T
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as Target
import ./Hash.bend as H
import ./Iteration.bend as I
import ./KeySource.bend as Src
import ./KeyWindow.bend as Slice
import ./Window.bend as Win
import ./WindowMachine.bend as WM

# Locals as encountered at the first header test. The loop later
# preserves only the byte window, the running hash and the saved globals.
def previous(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, h: Nat,
             +t: Nat, b: Nat, args: W.Locals) -> W.Locals:
  +row = S.row_at(rows,i)
  +cols : W.Slot = W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},
    W.Column{16n,3n,W.Dword{},W.Column{30n,7n,W.Byte{},W.Unknown{}}}}}
  +table : W.Slot = W.Rows{t,32n,cols,rows}
  +entry = W.row_pointer(t,32n,cols,rows,i)
  +header : W.Slot = W.Header{b,table}
  +text = I.packed(p,data)
  +lo = T.start(row)
  +hi = T.stop(row)
  +n = S.difference(64n,hi,lo)
  +a : Win.Range = Win.Part{lo,n,data}
  W.SetAt{5n,W.Index{0n,n},W.SetAt{10n,WM.base(p,a),W.SetAt{6n,W.Length{n},
    W.SetAt{5n,W.Long{0n},W.SetAt{9n,W.Pattern{H.seed_bits()},W.SetAt{8n,W.Flag{False{}},
    W.SetAt{4n,WM.slot(p,a),W.SetAt{6n,W.Long{hi},W.SetAt{5n,W.Long{lo},W.SetAt{4n,text,
    W.SetAt{9n,W.Header{h,text},W.SetAt{8n,entry,W.SetAt{4n,table,W.SetAt{8n,header,
    W.SetAt{8n,header,W.SetAt{7n,W.Saved{},args}}}}}}}}}}}}}}}}

def dispatch(nonident: Bool, nonpos: Bool, offset: Nat, +hash: S.Value) -> S.Value:
  S.choose(S.bit(nonident),hash,S.choose(S.bit(nonpos),hash,
    S.word(S.difference(64n,0n,B.extend(31n,32n,offset)))))

def lookup(neg: Bool, past: Bool, +order: Cmp, hit: S.Value) -> S.Value:
  S.choose(S.bit(neg),Src.missing(),S.choose(S.bit(Bool.not(past)),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(order)),hit,S.Fault{})),Src.missing()))

def value(+row: List<&2,Nat>, hash: S.Value) -> S.Value:
  +x = S.cell(row,3n)
  dispatch(Nat.is_ne(S.cell(row,7n),1n),Cmp.is_le(Z.compare32(x,0n)),x,hash)

def run(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
          +r: Nat, +p: Nat, +h: Nat, +t: Nat, +b: Nat, +m: Nat) -> S.Value:
  +i = S.bits64(id)
  +n = S.rows(rows)
  +row = S.row_at(rows,i)
  +ls = previous(data,rows,i,p,h,t,b,Target.inputs(data,rows,id,r,p,h,t,b))
  lookup(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)),Nat.cmp(i,n),
    value(row,Slice.wasm(data,T.start(row),T.stop(row),p,m,ls)))

def enter(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
          +r: Nat, +p: Nat, +h: Nat, +t: Nat, +b: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(data,rows,id,r,p,h,t,b),m) == run(data,rows,id,r,p,h,t,b,m) : S.Value}:
  {==}

def select(+kind: Nat, +order: Cmp, +x: Nat, +hash: S.Value, m: Nat) ->
  {dispatch(Nat.is_ne(kind,1n),Cmp.is_le(order),x,hash) ==
    S.choose(S.choose(S.bit(Nat.is_eq(kind,1n)),S.bit(Cmp.is_gt(order)),S.bit(False{})),
      S.calculate(S.Minus{},False{},S.Modulo{m},S.word(0n),S.word(B.extend(31n,32n,x))),hash) : S.Value}:
  match kind order:
    case 0n _: {==}
    case 1n LT{}: {==}
    case 1n EQ{}: {==}
    case 1n GT{}: {==}
    case 2n+k _: {==}

def path(+neg: Bool, +past: Bool, +order: Cmp, +data: List<&2,Nat>, +row: List<&2,Nat>, +m: Nat) ->
  {lookup(neg,past,order,value(row,Slice.call(Src.view(data,row)))) ==
    Src.query(S.Modulo{m},data,row,neg,past,Cmp.is_lt(order)) : S.Value}:
  match neg past order:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} LT{}:
      +x = S.cell(row,3n)
      select(S.cell(row,7n),Z.compare32(x,0n),x,Slice.call(Src.view(data,row)),m)
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}

def execute(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
          +r: Nat, +p: Nat, +h: Nat, +t: Nat, +b: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(data,rows,id,r,p,h,t,b),m) ==
   G.eval(C.tree(),C.inputs(data,rows,id),S.Modulo{m}) : S.Value}:
  +i = S.bits64(id)
  +n = S.rows(rows)
  +row = S.row_at(rows,i)
  +ls = previous(data,rows,i,p,h,t,b,Target.inputs(data,rows,id,r,p,h,t,b))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +past = Cmp.is_ge(Z.compare(i,n))
  +order = Nat.cmp(i,n)
  +spec = Src.run(S.Modulo{m},data,rows,id)
  %Equal.sym(S.Value,W.run(Target.code(),Target.inputs(data,rows,id,r,p,h,t,b),m),
      run(data,rows,id,r,p,h,t,b,m),enter(data,rows,id,r,p,h,t,b,m)) :
    {_ == G.eval(C.tree(),C.inputs(data,rows,id),S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(data,rows,id),S.Modulo{m}),spec,
     Src.project(data,rows,id,S.Modulo{m})) : {run(data,rows,id,r,p,h,t,b,m) == _ : S.Value}
  %Equal.sym(S.Value,Slice.wasm(data,T.start(row),T.stop(row),p,m,ls),Slice.call(Src.view(data,row)),
     Slice.agree(data,row,p,m,ls)) :
    {lookup(neg,past,order,value(row,_)) == spec : S.Value}
  path(neg,past,order,data,row,m)
