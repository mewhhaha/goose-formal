import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Token.bend as K
import ./CodeJoin.bend as J
import ./Visit.bend as V
import ./DiagnosticSites.bend as N
import ./DiagnosticMessage.bend as D
import ./Target.bend as T

# Inline token_text, between the two single-byte pushes. Its first
# block returns an empty view or reads an addressed token row.
def split() ->
  {J.emit(J.prefix(T.prepare_id()),
   W.Block{W.Block{J.emit(J.prefix(T.neg_id()),J.emit(J.prefix(T.past_id()),T.empty_id())),
     J.emit(J.prefix(T.row_id()),J.emit(J.prefix(T.text_id()),J.emit(J.prefix(T.span_id()),T.pack_id())))},T.add_id()}) ==
   T.ident_text() : W.Code}:
  {==}

def data(c: N.Context) -> List<&2,Nat>:
  V.text(N.site(c))

def ptr(c: N.Context) -> Nat:
  V.text_at(N.site(c))

def after(c: N.Context,tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.Full32{tok},W.SetAt{0n,N.program(c),W.SetAt{15n,W.Frame{0n},ls}}}

def state(+rev: Nat,xs: List<&2,Nat>,base: W.Slot) -> W.State:
  W.text_state(S.Good{S.Buffer{Nil{},xs}},2n+rev,W.Copying{W.Saved{},72n,base})

def run(+rev: Nat,ls: W.Locals,xs: List<&2,Nat>,base: W.Slot) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state(rev,xs,base)}

def index(tok: Nat) -> Nat:
  B.extend(31n,32n,tok)

def saved(c: N.Context,tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{26n,W.Flag{False{}},W.SetAt{24n,W.Listed{W.TextLive{}},W.SetAt{10n,W.Long{index(tok)},
  W.SetAt{25n,N.program(c),W.SetAt{23n,W.Frame{0n},ls}}}}}

def ready(+c: N.Context,+tok: Nat,ls: W.Locals) -> W.Locals:
  saved(c,tok,after(c,tok,ls))

def prepared(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.prepare_id(),run(rev,after(c,tok,ls),xs,base),m) == run(rev,ready(c,tok,ls),xs,base) : W.Flow}:
  {==}

def result(+rev: Nat,ls: W.Locals,b: Bool,xs: List<&2,Nat>,base: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},state(rev,xs,base)}

def sign(tok: Nat) -> Bool:
  Cmp.is_lt(Z.compare(index(tok),0n))

def high(c: N.Context,tok: Nat) -> Bool:
  Cmp.is_ge(Z.compare(index(tok),S.rows(N.tokens(c))))

def number(+c: N.Context,tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{27n,N.rows(c),ready(c,tok,ls)}

def signed(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.neg_id(),run(rev,ready(c,tok,ls),xs,base),m) == result(rev,ready(c,tok,ls),sign(tok),xs,base) : W.Flow}:
  {==}

def tested(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.past_id(),result(rev,ready(c,tok,ls),False{},xs,base),m) ==
   result(rev,number(c,tok,ls),high(c,tok),xs,base) : W.Flow}:
  {==}

def row(+c: N.Context,tok: Nat) -> W.Slot:
  W.row_pointer(N.base(c),32n,N.token_fields(),N.tokens(c),index(tok))

def found(+c: N.Context,+tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{27n,row(c,tok),W.SetAt{11n,N.entries(c),W.SetAt{27n,N.rows(c),number(c,tok,ls)}}}

def inside(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.row_id(),run(rev,number(c,tok,ls),xs,base),m) ==
   Bool.pick(W.Flow,Nat.is_ge(index(tok),S.rows(N.tokens(c))),W.Trap{},
     Bool.pick(W.Flow,Nat.is_lt(index(tok),S.rows(N.tokens(c))),run(rev,found(c,tok,ls),xs,base),W.Trap{})) : W.Flow}:
  {==}

def entry(c: N.Context,tok: Nat) -> List<&2,Nat>:
  S.row_at(N.tokens(c),index(tok))

def text(+c: N.Context) -> W.Slot:
  W.Packed{ptr(c),S.count(data(c)),data(c)}

def bounds(+c: N.Context,+tok: Nat,ls: W.Locals) -> W.Locals:
  +r = entry(c,tok)
  W.SetAt{12n,W.Long{K.stop(r)},W.SetAt{11n,W.Long{K.start(r)},W.SetAt{10n,text(c),
    W.SetAt{25n,W.Header{ptr(c),text(c)},found(c,tok,ls)}}}}

def loaded(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.text_id(),run(rev,found(c,tok,ls),xs,base),m) == run(rev,bounds(c,tok,ls),xs,base) : W.Flow}:
  {==}

def outside(+c: N.Context,tok: Nat) -> Bool:
  +r = entry(c,tok)
  Bool.or(W.greater(K.start(r),K.stop(r)),W.greater(K.stop(r),S.count(data(c))))

def checked(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.span_id(),run(rev,bounds(c,tok,ls),xs,base),m) ==
   Bool.pick(W.Flow,outside(c,tok),W.Trap{},run(rev,bounds(c,tok,ls),xs,base)) : W.Flow}:
  {==}

def len(+r: List<&2,Nat>) -> Nat:
  S.difference(64n,K.stop(r),K.start(r))

def view(+c: N.Context,tok: Nat) -> W.Slot:
  +r = entry(c,tok)
  W.Region{ptr(c),K.start(r),len(r),data(c)}

def packed(+c: N.Context,+tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,view(c,tok),bounds(c,tok,ls)}

def fits(+c: N.Context,tok: Nat) -> Bool:
  +r = entry(c,tok)
  Nat.is_le(Nat.add(K.start(r),len(r)),S.count(data(c)))

def formed(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.pack_id(),run(rev,bounds(c,tok,ls),xs,base),m) ==
   Bool.pick(W.Flow,fits(c,tok),W.Jump{0n,packed(c,tok,ls),state(rev,xs,base)},W.Trap{}) : W.Flow}:
  {==}

def locals(+c: N.Context,+tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{26n,W.Unknown{},W.SetAt{27n,W.Unknown{},W.SetAt{28n,W.Unknown{},
   W.SetAt{11n,W.Unknown{},W.SetAt{24n,W.Unknown{},W.SetAt{25n,W.Unknown{},W.SetAt{10n,view(c,tok),packed(c,tok,ls)}}}}}}}

def value(+c: N.Context,+tok: Nat,xs: List<&2,Nat>) -> S.Value:
  S.apply(~S.splice,S.Good{S.Buffer{Nil{},xs}},S.part(W.result(W.Push{view(c,tok),W.EmptyStack{}})))

def appended(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.add_id(),run(rev,packed(c,tok,ls),xs,base),m) ==
   W.Run{locals(c,tok,ls),W.EmptyStack{},W.text_state(value(c,tok,xs),3n+rev,W.Copying{W.Saved{},72n,base})} : W.Flow}:
  {==}
