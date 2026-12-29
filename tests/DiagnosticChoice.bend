import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticSites.bend as N
import ./DiagnosticMessage.bend as D
import ./DiagnosticNames.bend as L
import ./DiagnosticIdentifier.bend as R
import ./DiagnosticSplice.bend as M
import ./DiagnosticQuote.bend as Q
import ./Target.bend as T

# The name code consists of two nested blocks. A function value
# jumps over the outer one. A non-identifier exits the inner one
# without touching the message. Only an identifier runs both pushes.
def begin(f: W.Flow,+m: Nat) -> W.Flow:
  D.ran(T.literal(),D.ran(T.type_test(),f,m),m)

def test(f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Jump{0n,ls,st}: L.inspect(W.Run{L.bring(ls),W.EmptyStack{},st},m)
    case _: W.Trap{}

def write(f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: R.execute(R.keep(W.Run{ls,W.EmptyStack{},st}),m)
    case W.Jump{0n,ls,st}: W.Run{ls,W.EmptyStack{},st}
    case _: W.Trap{}

def finish(f: W.Flow,+m: Nat) -> W.Flow:
  match f:
    case W.Jump{1n,ls,st}: W.Run{ls,W.EmptyStack{},st}
    case other: write(test(other,m),m)

def spell(f: W.Flow,+m: Nat) -> W.Flow:
  finish(begin(f,m),m)

def live(c: N.Context,+k: L.Decl,tok: Nat,ls: W.Locals) -> W.Locals:
  L.marked(k,L.ready(c,k,tok,ls))

def selected(c: N.Context,k: L.Decl,tok: Nat,ls: W.Locals,xs: List<&2,Nat>,fields: W.Slot) -> W.Flow:
  W.Run{L.ready(c,k,tok,ls),W.EmptyStack{},L.text(xs,fields)}

def reached(+c: N.Context,+k: L.Decl,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot,+m: Nat) ->
  {spell(selected(c,k,tok,ls,xs,fields),m) ==
   write(L.inspect(L.start(c,tok,live(c,k,tok,ls),xs,fields),m),m) : W.Flow}:
  +entry = selected(c,k,tok,ls,xs,fields)
  +here = live(c,k,tok,ls)
  +goal = write(L.inspect(L.start(c,tok,here,xs,fields),m),m)
  %Equal.sym(W.Flow,begin(entry,m),W.Jump{0n,here,L.text(xs,fields)},L.begins(c,k,tok,ls,xs,fields,m)) :
    {finish(_,m) == goal : W.Flow}
  %Equal.sym(W.Locals,L.bring(here),L.on(c,tok,here),L.kept(c,k,tok,ls)) :
    {write(L.inspect(W.Run{_,W.EmptyStack{},L.text(xs,fields)},m),m) == goal : W.Flow}
  {==}

def loaded(+c: N.Context,k: L.Decl,+tok: Nat,ls: W.Locals) -> W.Locals:
  L.loaded(c,tok,L.extra(c,L.on(c,tok,live(c,k,tok,ls))))

def read(+c: N.Context,+k: L.Decl,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot,+m: Nat,
         low: {L.sign(tok) == True{} : Bool},high: {L.valid(c,tok) == True{} : Bool},
         hit: {Nat.is_lt(L.word(tok),S.rows(N.tokens(c))) == True{} : Bool}) ->
  {spell(selected(c,k,tok,ls,xs,fields),m) ==
   write(L.selected(loaded(c,k,tok,ls),L.text(xs,fields),Nat.is_eq(L.kind(c,tok),1n)),m) : W.Flow}:
  +entry = selected(c,k,tok,ls,xs,fields)
  +here = live(c,k,tok,ls)
  +goal = write(L.selected(loaded(c,k,tok,ls),L.text(xs,fields),Nat.is_eq(L.kind(c,tok),1n)),m)
  %Equal.sym(W.Flow,spell(entry,m),write(L.inspect(L.start(c,tok,here,xs,fields),m),m),
    reached(c,k,tok,ls,xs,fields,m)) : {_ == goal : W.Flow}
  %L.choose(c,tok,here,xs,fields,m,low,high,hit) : {write(L.inspect(L.start(c,tok,here,xs,fields),m),m) == write(_,m) : W.Flow}
  {==}

def prepared(+c: N.Context,+k: L.Decl,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot) ->
  {R.keep(W.Run{loaded(c,k,tok,ls),W.EmptyStack{},L.text(xs,fields)}) == R.entered(c,tok,loaded(c,k,tok,ls),xs,fields) : W.Flow}:
  match k:
    case L.Function{}: {==}
    case L.Struct{}: {==}
    case L.Enum{}: {==}

def named(+c: N.Context,+k: L.Decl,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot,+m: Nat,
          low: {L.sign(tok) == True{} : Bool},high: {L.valid(c,tok) == True{} : Bool},
          tag: {Nat.is_eq(L.kind(c,tok),1n) == True{} : Bool},word: M.SpellingRange(c,tok)) ->
  {spell(selected(c,k,tok,ls,xs,fields),m) ==
   Q.entry(R.marked(c,tok,loaded(c,k,tok,ls),xs),R.bytes(c,tok,xs),5n,R.base(fields)) : W.Flow}:
  (s,p,b,+hit,o,e) = word
  +entry = selected(c,k,tok,ls,xs,fields)
  +here = loaded(c,k,tok,ls)
  +goal = Q.entry(R.marked(c,tok,here,xs),R.bytes(c,tok,xs),5n,R.base(fields))
  %Equal.sym(W.Flow,spell(entry,m),write(L.selected(here,L.text(xs,fields),Nat.is_eq(L.kind(c,tok),1n)),m),
    read(c,k,tok,ls,xs,fields,m,low,high,hit)) : {_ == goal : W.Flow}
  %Equal.sym(Bool,Nat.is_eq(L.kind(c,tok),1n),True{},tag) :
    {write(L.selected(here,L.text(xs,fields),_),m) == goal : W.Flow}
  %Equal.sym(W.Flow,R.keep(W.Run{here,W.EmptyStack{},L.text(xs,fields)}),R.entered(c,tok,here,xs,fields),
    prepared(c,k,tok,ls,xs,fields)) : {R.execute(_,m) == goal : W.Flow}
  R.said(c,tok,here,xs,fields,m,(s,p,b,hit,o,e))

# The naming code uses the two fields and the local header and
# program. Take all four values from the actual incoming locals.
def bring(+ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.get(ls,24n),W.SetAt{23n,W.get(ls,23n),W.SetAt{15n,W.get(ls,15n),W.SetAt{0n,W.get(ls,0n),ls}}}}

def collect(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: W.Run{bring(ls),W.EmptyStack{},st}
    case _: W.Trap{}

def dispatch(f: W.Flow,m: Nat) -> W.Flow:
  spell(collect(f),m)

# Three disjoint short-circuits preserve the prefix and both flags
# until the regular suffix selects a label and connector.
type Form is Data:
  Negative{}
  Beyond{}
  Different{}
  Quoted{}

def decide(+c: N.Context,+tok: Nat) -> Form:
  Bool.pick(Form,L.sign(tok),
    Bool.pick(Form,L.valid(c,tok),Bool.pick(Form,Nat.is_eq(L.kind(c,tok),1n),Quoted{},Different{}),Beyond{}),Negative{})

def Evidence(+c: N.Context,+tok: Nat,how: Form) -> Type:
  match how:
    case Negative{}: {L.sign(tok) == False{} : Bool}
    case Beyond{}: {L.sign(tok) == True{} : Bool} & {L.valid(c,tok) == False{} : Bool}
    case Different{}:
      {L.sign(tok) == True{} : Bool} & {L.valid(c,tok) == True{} : Bool} &
      {Nat.is_lt(L.word(tok),S.rows(N.tokens(c))) == True{} : Bool} &
      {Nat.is_eq(L.kind(c,tok),1n) == False{} : Bool}
    case Quoted{}:
      {L.sign(tok) == True{} : Bool} & {L.valid(c,tok) == True{} : Bool} &
      {Nat.is_eq(L.kind(c,tok),1n) == True{} : Bool} & M.SpellingRange(c,tok)

def end(+c: N.Context,+k: L.Decl,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot,how: Form) -> W.Flow:
  match how:
    case Negative{}: W.Run{L.on(c,tok,live(c,k,tok,ls)),W.EmptyStack{},L.text(xs,fields)}
    case Beyond{}: W.Run{L.extra(c,L.on(c,tok,live(c,k,tok,ls))),W.EmptyStack{},L.text(xs,fields)}
    case Different{}: W.Run{loaded(c,k,tok,ls),W.EmptyStack{},L.text(xs,fields)}
    case Quoted{}: Q.entry(R.marked(c,tok,loaded(c,k,tok,ls),xs),R.bytes(c,tok,xs),5n,R.base(fields))

def complete(+c: N.Context,+k: L.Decl,+tok: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+fields: W.Slot,+m: Nat,
             +how: Form,ok: Evidence(c,tok,how)) ->
  {spell(selected(c,k,tok,ls,xs,fields),m) == end(c,k,tok,ls,xs,fields,how) : W.Flow}:
  match how:
    case Negative{}:
      +begin = selected(c,k,tok,ls,xs,fields)
      +place = live(c,k,tok,ls)
      +next = L.inspect(L.start(c,tok,place,xs,fields),m)
      +base = L.on(c,tok,place)
      +memory = L.text(xs,fields)
      +goal = end(c,k,tok,ls,xs,fields,Negative{})
      %Equal.sym(W.Flow,spell(begin,m),write(next,m),reached(c,k,tok,ls,xs,fields,m)) :
        {_ == goal : W.Flow}
      %Equal.sym(W.Flow,next,W.Jump{0n,base,memory},L.absent(c,tok,place,xs,fields,m,ok)) :
        {write(_,m) == goal : W.Flow}
      {==}
    case Beyond{}:
      (low,high) = ok
      +begin = selected(c,k,tok,ls,xs,fields)
      +place = live(c,k,tok,ls)
      +next = L.inspect(L.start(c,tok,place,xs,fields),m)
      +base = L.on(c,tok,place)
      +memory = L.text(xs,fields)
      +goal = end(c,k,tok,ls,xs,fields,Beyond{})
      %Equal.sym(W.Flow,spell(begin,m),write(next,m),reached(c,k,tok,ls,xs,fields,m)) :
        {_ == goal : W.Flow}
      %Equal.sym(W.Flow,next,W.Jump{0n,L.extra(c,base),memory},L.beyond(c,tok,place,xs,fields,m,low,high)) :
        {write(_,m) == goal : W.Flow}
      {==}
    case Different{}:
      (low,high,hit,other) = ok
      +begin = selected(c,k,tok,ls,xs,fields)
      +memory = L.text(xs,fields)
      +goal = end(c,k,tok,ls,xs,fields,Different{})
      +here = loaded(c,k,tok,ls)
      %Equal.sym(W.Flow,spell(begin,m),write(L.selected(here,memory,Nat.is_eq(L.kind(c,tok),1n)),m),
        read(c,k,tok,ls,xs,fields,m,low,high,hit)) : {_ == goal : W.Flow}
      %Equal.sym(Bool,Nat.is_eq(L.kind(c,tok),1n),False{},other) :
        {write(L.selected(here,memory,_),m) == goal : W.Flow}
      {==}
    case Quoted{}:
      (low,high,ident,word) = ok
      named(c,k,tok,ls,xs,fields,m,low,high,ident,word)
