import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticSites.bend as N
import ./DiagnosticMessage.bend as D
import ./Target.bend as T

# An identifier in a struct or enum declaration is followed by
# " referenced at ". Other declarations use " called from ".
type Decl is Data:
  Plain{kind: Nat}
  Struct{}
  Enum{}

def number(k: Decl) -> Nat:
  match k:
    case Plain{k}: k
    case Struct{}: 5n
    case Enum{}: 7n

def split() ->
  {J.emit(J.prefix(T.lower_token()),J.emit(J.prefix(T.upper_token()),T.ident_token())) ==
    T.identifier() : W.Code}:
  {==}

def marked(k: Decl,ls: W.Locals) -> W.Locals:
  match k:
    case Plain{_}: ls
    case _: W.SetAt{22n,W.Flag{True{}},ls}

def text(+rev: Nat,xs: List<&2,Nat>,base: W.Slot) -> W.State:
  W.text_state(S.Good{S.Buffer{Nil{},xs}},1n+rev,W.Copying{W.Saved{},72n,base})

def ready(c: N.Context,k: Decl,tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.Full32{tok},W.SetAt{23n,W.Full32{number(k)},W.SetAt{15n,W.Frame{0n},
    W.SetAt{0n,N.program(c),ls}}}}

def word(tok: Nat) -> Nat:
  B.extend(31n,32n,tok)

# A plain declaration uses the same three tests as the source on the
# sign-extended node kind. It can have any other i32 tag, including zero.
def KindTests(k: Decl) -> Type:
  match k:
    case Plain{+tag}:
      {Nat.is_eq(word(tag),5n) == False{} : Bool} &
      {Nat.is_ne(word(tag),7n) == True{} : Bool} &
      {Nat.is_ne(word(tag),43n) == True{} : Bool}
    case _: Unit

# The failed branch of the fifth instruction would append the
# function-value literal. Keep the actual continuation of that test.
def literal_body(code: W.Code) -> W.Code:
  match code:
    case W.Step{_,W.Step{_,W.Step{_,W.Step{_,W.Step{_,tail}}}}}: tail
    case _: W.End{}

def begins(+rev: Nat,+c: N.Context,+k: Decl,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,ok: KindTests(k)) ->
  {D.ran(T.literal(),D.ran(T.type_test(),W.Run{ready(c,k,tok,ls),W.EmptyStack{},text(rev,xs,base)},m),m) ==
   W.Jump{0n,marked(k,ready(c,k,tok,ls)),text(rev,xs,base)} : W.Flow}:
  match k:
    case Plain{+tag}:
      (not_struct,not_enum,not_value) = ok
      +loc = ready(c,Plain{tag},tok,ls)
      +st = text(rev,xs,base)
      +start : W.Flow = W.Run{loc,W.EmptyStack{},st}
      +mark : W.Flow = W.Run{W.SetAt{22n,W.Flag{True{}},loc},W.EmptyStack{},st}
      +goal : W.Flow = W.Jump{0n,loc,st}
      %Equal.sym(Bool,Nat.is_eq(word(tag),5n),False{},not_struct) :
        {D.ran(T.literal(),Bool.pick(W.Flow,_,mark,Bool.pick(W.Flow,Nat.is_ne(word(tag),7n),start,mark)),m) ==
         goal : W.Flow}
      %Equal.sym(Bool,Nat.is_ne(word(tag),7n),True{},not_enum) :
        {D.ran(T.literal(),Bool.pick(W.Flow,_,start,mark),m) == goal : W.Flow}
      %Equal.sym(Bool,Nat.is_ne(word(tag),43n),True{},not_value) :
        {Bool.pick(W.Flow,_,goal,D.ran(literal_body(T.literal()),start,m)) == goal : W.Flow}
      {==}
    case Struct{}: {==}
    case Enum{}: {==}

# Retain the checked token and program as the top two bindings.
def bring(+ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.get(ls,24n),W.SetAt{0n,W.get(ls,0n),ls}}

def on(+c: N.Context,tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.Full32{tok},W.SetAt{0n,N.program(c),ls}}

def kept(+c: N.Context,+k: Decl,+tok: Nat,+ls: W.Locals) ->
  {bring(marked(k,ready(c,k,tok,ls))) == on(c,tok,marked(k,ready(c,k,tok,ls))) : W.Locals}:
  match k:
    case Plain{_}: {==}
    case Struct{}: {==}
    case Enum{}: {==}

def guard(+rev: Nat,ls: W.Locals,b: Bool,xs: List<&2,Nat>,base: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},text(rev,xs,base)}

def sign(tok: Nat) -> Bool:
  Cmp.is_ge(Z.compare32(tok,0n))

def valid(c: N.Context,tok: Nat) -> Bool:
  Cmp.is_lt(Z.compare(word(tok),S.rows(N.tokens(c))))

def extra(c: N.Context,ls: W.Locals) -> W.Locals:
  W.SetAt{23n,N.rows(c),ls}

def started(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.lower_token(),W.Run{on(c,tok,ls),W.EmptyStack{},text(rev,xs,base)},m) ==
   guard(rev,on(c,tok,ls),sign(tok),xs,base) : W.Flow}:
  {==}

def bound(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.upper_token(),guard(rev,on(c,tok,ls),True{},xs,base),m) ==
   guard(rev,extra(c,on(c,tok,ls)),valid(c,tok),xs,base) : W.Flow}:
  {==}

def kind(c: N.Context,tok: Nat) -> Nat:
  S.cell(S.row_at(N.tokens(c),word(tok)),7n)

def loaded(+c: N.Context,tok: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{word(tok)},W.SetAt{10n,N.entries(c),extra(c,ls)}}

def tested(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot) -> W.Flow:
  +st = text(rev,xs,base)
  +end = loaded(c,tok,ls)
  Bool.pick(W.Flow,Nat.is_lt(word(tok),S.rows(N.tokens(c))),
    Bool.pick(W.Flow,Bool.not(Nat.is_eq(kind(c,tok),1n)),W.Jump{0n,end,st},W.Run{end,W.EmptyStack{},st}),
    W.Trap{})

def read(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.ident_token(),guard(rev,extra(c,on(c,tok,ls)),True{},xs,base),m) ==
   tested(rev,c,tok,extra(c,on(c,tok,ls)),xs,base) : W.Flow}:
  {==}

# A failed sign test must not load a token header. Both failed
# bounds must skip the element load and both pushes.
def short(+rev: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.upper_token(),guard(rev,ls,False{},xs,base),m) == guard(rev,ls,False{},xs,base) : W.Flow}:
  {==}

def skip(+rev: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat) ->
  {D.ran(T.ident_token(),guard(rev,ls,False{},xs,base),m) == W.Jump{0n,ls,text(rev,xs,base)} : W.Flow}:
  {==}

def inspect(f: W.Flow,+m: Nat) -> W.Flow:
  D.ran(T.ident_token(),D.ran(T.upper_token(),D.ran(T.lower_token(),f,m),m),m)

def start(+rev: Nat,+c: N.Context,+tok: Nat,ls: W.Locals,xs: List<&2,Nat>,base: W.Slot) -> W.Flow:
  W.Run{on(c,tok,ls),W.EmptyStack{},text(rev,xs,base)}

def absent(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,
           low: {sign(tok) == False{} : Bool}) ->
  {inspect(start(rev,c,tok,ls,xs,base),m) == W.Jump{0n,on(c,tok,ls),text(rev,xs,base)} : W.Flow}:
  +entry = start(rev,c,tok,ls,xs,base)
  +live = on(c,tok,ls)
  +goal : W.Flow = W.Jump{0n,live,text(rev,xs,base)}
  %Equal.sym(W.Flow,D.ran(T.lower_token(),entry,m),guard(rev,live,sign(tok),xs,base),started(rev,c,tok,ls,xs,base,m)) :
    {D.ran(T.ident_token(),D.ran(T.upper_token(),_,m),m) == goal : W.Flow}
  %Equal.sym(Bool,sign(tok),False{},low) :
    {D.ran(T.ident_token(),D.ran(T.upper_token(),guard(rev,live,_,xs,base),m),m) == goal : W.Flow}
  +no = guard(rev,live,False{},xs,base)
  %Equal.sym(W.Flow,D.ran(T.upper_token(),no,m),no,short(rev,live,xs,base,m)) :
    {D.ran(T.ident_token(),_,m) == goal : W.Flow}
  skip(rev,live,xs,base,m)

def bounds(f: W.Flow,+m: Nat) -> W.Flow:
  D.ran(T.upper_token(),D.ran(T.lower_token(),f,m),m)

def before(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,
           low: {sign(tok) == True{} : Bool}) ->
  {bounds(start(rev,c,tok,ls,xs,base),m) == guard(rev,extra(c,on(c,tok,ls)),valid(c,tok),xs,base) : W.Flow}:
  +entry = start(rev,c,tok,ls,xs,base)
  +live = on(c,tok,ls)
  +goal = guard(rev,extra(c,live),valid(c,tok),xs,base)
  %Equal.sym(W.Flow,D.ran(T.lower_token(),entry,m),guard(rev,live,sign(tok),xs,base),started(rev,c,tok,ls,xs,base,m)) :
    {D.ran(T.upper_token(),_,m) == goal : W.Flow}
  %Equal.sym(Bool,sign(tok),True{},low) : {D.ran(T.upper_token(),guard(rev,live,_,xs,base),m) == goal : W.Flow}
  bound(rev,c,tok,ls,xs,base,m)

def beyond(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,
           low: {sign(tok) == True{} : Bool},high: {valid(c,tok) == False{} : Bool}) ->
  {inspect(start(rev,c,tok,ls,xs,base),m) == W.Jump{0n,extra(c,on(c,tok,ls)),text(rev,xs,base)} : W.Flow}:
  +entry = start(rev,c,tok,ls,xs,base)
  +live = extra(c,on(c,tok,ls))
  +goal : W.Flow = W.Jump{0n,live,text(rev,xs,base)}
  %Equal.sym(W.Flow,bounds(entry,m),guard(rev,live,valid(c,tok),xs,base),before(rev,c,tok,ls,xs,base,m,low)) :
    {D.ran(T.ident_token(),_,m) == goal : W.Flow}
  %Equal.sym(Bool,valid(c,tok),False{},high) : {D.ran(T.ident_token(),guard(rev,live,_,xs,base),m) == goal : W.Flow}
  skip(rev,live,xs,base,m)

def selected(+ls: W.Locals,+st: W.State,b: Bool) -> W.Flow:
  Bool.pick(W.Flow,Bool.not(b),W.Jump{0n,ls,st},W.Run{ls,W.EmptyStack{},st})

def choose(+rev: Nat,+c: N.Context,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+base: W.Slot,+m: Nat,
           low: {sign(tok) == True{} : Bool},high: {valid(c,tok) == True{} : Bool},
           inside: {Nat.is_lt(word(tok),S.rows(N.tokens(c))) == True{} : Bool}) ->
  {inspect(start(rev,c,tok,ls,xs,base),m) ==
   selected(loaded(c,tok,extra(c,on(c,tok,ls))),text(rev,xs,base),Nat.is_eq(kind(c,tok),1n)) : W.Flow}:
  +entry = start(rev,c,tok,ls,xs,base)
  +live = extra(c,on(c,tok,ls))
  +goal = selected(loaded(c,tok,live),text(rev,xs,base),Nat.is_eq(kind(c,tok),1n))
  %Equal.sym(W.Flow,bounds(entry,m),guard(rev,live,valid(c,tok),xs,base),before(rev,c,tok,ls,xs,base,m,low)) :
    {D.ran(T.ident_token(),_,m) == goal : W.Flow}
  %Equal.sym(Bool,valid(c,tok),True{},high) : {D.ran(T.ident_token(),guard(rev,live,_,xs,base),m) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.ident_token(),guard(rev,live,True{},xs,base),m),tested(rev,c,tok,live,xs,base),read(rev,c,tok,ls,xs,base,m)) :
    {_ == goal : W.Flow}
  %Equal.sym(Bool,Nat.is_lt(word(tok),S.rows(N.tokens(c))),True{},inside) :
    {Bool.pick(W.Flow,_,goal,W.Trap{}) == goal : W.Flow}
  {==}
