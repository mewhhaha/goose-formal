import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./NestFrame.bend as H
import ./NestFlow.bend as N
import ./NestReply.bend as R
import ./NestSpec.bend as Q
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./LAWS.bend as L

def linked(child: W.Code) -> W.Code:
  W.search_entries(T.code(),T.nest_index(),4n,child,True{})

type Rows is Data:
  Tables{types: Nat, types_header: Nat, symbols: Nat, symbols_header: Nat}

# The other two tables of the record.
def more(+at: Rows, ts: List<&2,List<&2,Nat>>, ss: List<&2,List<&2,Nat>>) -> W.Slot:
  match at:
    case Tables{d1,h1,d2,h2}:
      W.Cell{20n,W.Header{h1,W.Rows{d1,180n,W.Column{0n,0n,W.Word{},W.Unknown{}},ts}},
        W.Cell{48n,W.Header{h2,W.Rows{d2,112n,W.Column{8n,1n,W.Word{},W.Column{40n,5n,W.Word{},W.Unknown{}}},ss}},W.Unknown{}}}

def start(p: W.Slot, i: Nat, o: Nat) -> W.Flow:
  H.run(W.SetAt{2n,W.Long{o},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}})

def receiver(+r: Nat, +d0: Nat, +h0: Nat, +at: Rows, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>) -> H.ABI:
  H.Memory{r,d0,h0,more(at,ts,ss)}

# The locals after each row is borrowed. The Wasm reuses some of them.
def first(+p: W.Slot, +i: Nat, +o: Nat, +r: List<&2,Nat>, +at: Nat) -> W.Locals:
  W.SetAt{5n,H.columns(r,at),W.SetAt{8n,H.rows_in(p),W.SetAt{5n,H.header_in(p),W.SetAt{4n,W.Saved{},
    W.SetAt{2n,W.Long{o},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}}}}}

def symbol_rows(at: Rows, ss: List<&2,List<&2,Nat>>) -> W.Slot:
  match at:
    case Tables{d1,h1,d2,h2}: W.Rows{d2,112n,W.Column{8n,1n,W.Word{},W.Column{40n,5n,W.Word{},W.Unknown{}}},ss}

def symbol_row(at: Rows, +s: Nat, +row: List<&2,Nat>) -> W.Slot:
  match at:
    case Tables{d1,h1,d2,h2}:
      W.Record{Nat.add(d2,Nat.mul(s,112n)),0n,W.RowData{112n,W.Cell{8n,W.Long{S.cell(row,1n)},W.Cell{40n,W.Long{S.cell(row,5n)},W.Unknown{}}}}}

def symbol_header(at: Rows, rows: W.Slot) -> W.Slot:
  match at:
    case Tables{d1,h1,d2,h2}: W.Header{h2,rows}

def second(+at: Rows, +ss: List<&2,List<&2,Nat>>, +s: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{6n,symbol_row(at,s,S.row_at(ss,s)),W.SetAt{9n,W.Long{s},W.SetAt{8n,symbol_rows(at,ss),
    W.SetAt{6n,symbol_header(at,symbol_rows(at,ss)),ls}}}}

def third(at: Rows, +ts: List<&2,List<&2,Nat>>, +t: Nat, ls: W.Locals) -> W.Locals:
  match at:
    case Tables{d1,h1,d2,h2}:
      +rows : W.Slot = W.Rows{d1,180n,W.Column{0n,0n,W.Word{},W.Unknown{}},ts}
      W.SetAt{9n,W.Long{t},W.SetAt{8n,rows,W.SetAt{7n,W.Header{h1,rows},ls}}}

def no(ls: W.Locals) -> W.Flow:
  W.Run{W.SetAt{3n,W.Flag{False{}},ls},W.Push{W.Flag{False{}},W.EmptyStack{}},W.Plain{W.Saved{}}}

# The rest of the function after its call.
def keep() -> W.Code:
  W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}

def give() -> W.Code:
  W.Step{W.Get{4n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}}

def after(f: W.Flow, +m: Nat) -> W.Flow:
  F.path(W.nested_exec(give(),W.leave(W.nested_exec(keep(),f,m)),m))

def query(child: W.Code, p: W.Slot, o: Nat, s: Nat, m: Nat) -> W.Flow:
  W.nested_exec(child,H.run(H.params(False{},p,W.Long{o},W.Long{s},W.Long{0n},W.BaseLocals{})),m)

def route(+node: Cmp, other: Bool, sign: Cmp, +symbol: Cmp, low: Bool, +kind: Cmp, ref: Bool, out: Bool,
          +one: W.Flow, two: W.Flow, +three: W.Flow, call: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(node),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(node),
    Bool.pick(W.Flow,other,one,Bool.pick(W.Flow,Cmp.is_ge(sign),
      Bool.pick(W.Flow,Cmp.is_ge(symbol),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(symbol),
        Bool.pick(W.Flow,low,two,Bool.pick(W.Flow,Cmp.is_ge(kind),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(kind),
          Bool.pick(W.Flow,ref,three,Bool.pick(W.Flow,Bool.not(out),call,three)),W.Trap{}))),W.Trap{})),one)),W.Trap{}))

def shape(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +i: Nat, +o: Nat,
          +r: Nat, +d0: Nat, +h0: Nat, +at: Rows, +m: Nat, +child: W.Code) -> W.Flow:
  +p = H.owner(receiver(r,d0,h0,at,ts,ss),xs)
  +row = S.row_at(xs,i)
  +s = D.wide(S.cell(row,11n))
  +symbol = S.row_at(ss,s)
  +t = S.cell(symbol,1n)
  +l1 = first(p,i,o,row,Nat.add(d0,Nat.mul(i,64n)))
  +l2 = second(at,ss,s,l1)
  +l3 = third(at,ts,t,l2)
  route(Nat.cmp(i,S.rows(xs)),Bool.not(Q.is_kind(row,17n)),Z.compare32(S.cell(row,11n),0n),Nat.cmp(s,S.rows(ss)),
    Cmp.is_lt(Z.compare(t,0n)),Nat.cmp(t,S.rows(ts)),L.reference(S.row_at(ts,t)),L.outside(symbol),
    no(l1),no(l2),no(l3),after(W.resume(query(child,p,o,s,m),l3),m))

def enter(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +i: Nat, +o: Nat,
          +r: Nat, +d0: Nat, +h0: Nat, at: Rows, +m: Nat, +child: W.Code) ->
  {F.path(W.nested_exec(linked(child),start(H.owner(receiver(r,d0,h0,at,ts,ss),xs),i,o),m)) == shape(xs,ts,ss,i,o,r,d0,h0,at,m,child) : W.Flow}:
  match at:
    case Tables{d1,h1,d2,h2}: {==}

def locals(+at: Rows, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +t: Nat, +s: Nat, +p: W.Slot, +i: Nat, +o: Nat, +row: List<&2,Nat>, +a: Nat) -> W.Locals:
  third(at,ts,t,second(at,ss,s,first(p,i,o,row,a)))

def ends(at: Rows, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +t: Nat, +s: Nat, +p: W.Slot, +i: Nat, +o: Nat, +row: List<&2,Nat>, +a: Nat,
         +m: Nat, r: Maybe<&2,Bool>) -> {H.project(after(H.answer(locals(at,ts,ss,t,s,p,i,o,row,a),r),m)) == H.end(r) : W.Flow}:
  match at r:
    case Tables{d1,h1,d2,h2} None{}: {==}
    case Tables{d1,h1,d2,h2} Some{True{}}: {==}
    case Tables{d1,h1,d2,h2} Some{False{}}: {==}

def passed(+f: W.Flow, +ls: W.Locals, +m: Nat, +r: Maybe<&2,Bool>, ok: {H.finish(f) == H.end(r) : W.Flow}) ->
  {after(W.resume(f,ls),m) == after(H.answer(ls,r),m) : W.Flow}:
  +g = H.answer(ls,r)
  N.exec(give(),W.leave(W.nested_exec(keep(),W.resume(f,ls),m)),W.leave(W.nested_exec(keep(),g,m)),m,
    N.leave(W.nested_exec(keep(),W.resume(f,ls),m),W.nested_exec(keep(),g,m),
      N.exec(keep(),W.resume(f,ls),g,m,R.call_path(f,ls,r,ok))))

def called(+f: W.Flow, +ls: W.Locals, +m: Nat, +r: Maybe<&2,Bool>, ok: {H.finish(f) == H.end(r) : W.Flow},
           last: {H.project(after(H.answer(ls,r),m)) == H.end(r) : W.Flow}) ->
  {H.project(after(W.resume(f,ls),m)) == H.end(r) : W.Flow}:
  %last : {H.project(after(W.resume(f,ls),m)) == _ : W.Flow}
  %passed(f,ls,m,r,ok) : {H.project(after(W.resume(f,ls),m)) == H.project(_) : W.Flow}
  {==}

def decided(node: Cmp, other: Bool, sign: Cmp, symbol: Cmp, low: Bool, kind: Cmp, ref: Bool, out: Bool,
            +l1: W.Locals, +l2: W.Locals, +l3: W.Locals, +call: W.Flow, +r: Maybe<&2,Bool>, ok: {H.project(call) == H.end(r) : W.Flow}) ->
  {H.project(route(node,other,sign,symbol,low,kind,ref,out,no(l1),no(l2),no(l3),call)) ==
   H.end(L.decide(Cmp.is_lt(node),Bool.or(other,Cmp.is_lt(sign)),Cmp.is_lt(symbol),low,Cmp.is_lt(kind),ref,out,r)) : W.Flow}:
  match node other sign symbol low kind ref out:
    case EQ{} _ _ _ _ _ _ _: {==}
    case GT{} _ _ _ _ _ _ _: {==}
    case LT{} True{} _ _ _ _ _ _: {==}
    case LT{} False{} LT{} _ _ _ _ _: {==}
    case LT{} False{} EQ{} EQ{} _ _ _ _: {==}
    case LT{} False{} EQ{} GT{} _ _ _ _: {==}
    case LT{} False{} EQ{} LT{} True{} _ _ _: {==}
    case LT{} False{} EQ{} LT{} False{} EQ{} _ _: {==}
    case LT{} False{} EQ{} LT{} False{} GT{} _ _: {==}
    case LT{} False{} EQ{} LT{} False{} LT{} True{} _: {==}
    case LT{} False{} EQ{} LT{} False{} LT{} False{} True{}: {==}
    case LT{} False{} EQ{} LT{} False{} LT{} False{} False{}: ok
    case LT{} False{} GT{} EQ{} _ _ _ _: {==}
    case LT{} False{} GT{} GT{} _ _ _ _: {==}
    case LT{} False{} GT{} LT{} True{} _ _ _: {==}
    case LT{} False{} GT{} LT{} False{} EQ{} _ _: {==}
    case LT{} False{} GT{} LT{} False{} GT{} _ _: {==}
    case LT{} False{} GT{} LT{} False{} LT{} True{} _: {==}
    case LT{} False{} GT{} LT{} False{} LT{} False{} True{}: {==}
    case LT{} False{} GT{} LT{} False{} LT{} False{} False{}: ok
