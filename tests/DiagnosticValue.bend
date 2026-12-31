import Base
import ./DiagnosticChoice.bend as C
import ./DiagnosticNames.bend as L
import ./DiagnosticIdentifier.bend as R
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Visit.bend as V
import ./CodeJoin.bend as J
import ./DiagnosticAvailable.bend as H
import ./DiagnosticMessage.bend as D
import ./DiagnosticNote.bend as E
import ./DiagnosticSites.bend as N
import ./Target.bend as T

def split() ->
  {J.emit(J.prefix(T.read_decl()),T.label()) == T.name() : W.Code}:
  {==}

def col(+ns: H.Nodes,+node: Nat,i: Nat) -> Nat:
  S.cell(S.row_at(H.rows(ns),node),i)

def read_at(+ns: H.Nodes,+node: Nat,+tag: Nat,+tok: Nat,+ls: W.Locals) -> W.Locals:
  +first : W.Locals = W.SetAt{23n,W.Full32{tag},W.SetAt{11n,W.Long{node},
    W.SetAt{10n,H.data(ns),W.SetAt{23n,H.table(ns),ls}}}}
  W.SetAt{24n,W.Full32{tok},W.SetAt{11n,W.Long{node},
    W.SetAt{10n,H.data(ns),W.SetAt{24n,H.table(ns),first}}}}

def read(+ns: H.Nodes,+node: Nat,tag: Nat,ls: W.Locals) -> W.Locals:
  read_at(ns,node,tag,col(ns,node,3n),ls)

def current(+places: E.Images,+t: Nat,+base: W.Locals,+ns: H.Nodes) -> W.Locals:
  W.SetAt{23n,H.table(ns),E.clear(places,t,base)}

def loaded(+rev: Nat,+places: E.Images,+t: Nat,+base: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+ns: H.Nodes,tag: Nat) -> W.Flow:
  W.Run{read(ns,node,tag,current(places,t,base,ns)),W.EmptyStack{},E.memory(S.concat(xs,E.heading()),1n+rev,node,t,row)}

def checked(high: Bool,+inside: Bool,yes: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,high,W.Trap{},Bool.pick(W.Flow,inside,Bool.pick(W.Flow,inside,yes,W.Trap{}),W.Trap{}))

def fields(+rev: Nat,+c: N.Context,+ns: H.Nodes,+other: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,
           +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat) ->
  {D.ran(T.read_decl(),H.checked(rev,places,t,W.SetAt{0n,H.program(c,ns,other),ls},node,row,xs,ns,True{}),m) ==
   checked(Nat.is_ge(node,S.rows(H.rows(ns))),Nat.is_lt(node,S.rows(H.rows(ns))),
     loaded(rev,places,t,W.SetAt{0n,H.program(c,ns,other),ls},node,row,xs,ns,col(ns,node,2n))) : W.Flow}:
  match ns:
    case H.Table{h,d,rs}: {==}

def value() -> List<&2,Nat>:
  [102n,117n,110n,99n,116n,105n,111n,110n,32n,118n,97n,108n,117n,101n]

def bytes(xs: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(S.concat(S.concat(xs,E.heading()),value()),E.connector())

def finished(+rev: Nat,+places: E.Images,+t: Nat,+base: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>) -> W.Flow:
  H.align(W.Run{E.final(places,t,base),W.EmptyStack{},E.memory(bytes(xs),3n+rev,node,t,row)},places)

def say(f: W.Flow,places: E.Images,+m: Nat) -> W.Flow:
  H.align(D.ran(T.suffixes(),C.dispatch(f,m),m),places)

def said(+rev: Nat,+places: E.Images,+t: Nat,+base: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+ns: H.Nodes,+m: Nat) ->
  {say(loaded(rev,places,t,base,node,row,xs,ns,43n),places,m) == finished(rev,places,t,base,node,row,xs) : W.Flow}:
  {==}

def body(+rev: Nat,+ns: H.Nodes,+node: Nat,+places: E.Images,+t: Nat,+base: W.Locals,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat) -> W.Flow:
  H.align(E.suffix(H.checked(rev,places,t,base,node,row,xs,ns,True{}),m),places)

def function(+rev: Nat,+c: N.Context,+ns: H.Nodes,+other: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,
             +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,
             low: {Nat.is_ge(node,S.rows(H.rows(ns))) == False{} : Bool},
             high: {Nat.is_lt(node,S.rows(H.rows(ns))) == True{} : Bool},
             tag: {col(ns,node,2n) == 43n : Nat}) ->
  {body(rev,ns,node,places,t,W.SetAt{0n,H.program(c,ns,other),ls},row,xs,m) ==
   finished(rev,places,t,W.SetAt{0n,H.program(c,ns,other),ls},node,row,xs) : W.Flow}:
  +base : W.Locals = W.SetAt{0n,H.program(c,ns,other),ls}
  +entry = H.checked(rev,places,t,base,node,row,xs,ns,True{})
  +yes = loaded(rev,places,t,base,node,row,xs,ns,col(ns,node,2n))
  +goal = finished(rev,places,t,base,node,row,xs)
  +ge = Nat.is_ge(node,S.rows(H.rows(ns)))
  +lt = Nat.is_lt(node,S.rows(H.rows(ns)))
  %Equal.sym(W.Flow,D.ran(T.read_decl(),entry,m),checked(ge,lt,yes),
    fields(rev,c,ns,other,places,t,ls,node,row,xs,m)) :
    {say(_,places,m) == goal : W.Flow}
  %Equal.sym(Bool,ge,False{},low) : {say(checked(_,lt,yes),places,m) == goal : W.Flow}
  %Equal.sym(Bool,lt,True{},high) : {say(checked(False{},_,yes),places,m) == goal : W.Flow}
  %Equal.sym(Nat,col(ns,node,2n),43n,tag) :
    {say(loaded(rev,places,t,base,node,row,xs,ns,_),places,m) == goal : W.Flow}
  said(rev,places,t,base,node,row,xs,ns,m)

type Label is Data:
  Absent{}
  Value{}
  Declared{k: L.Decl,tok: Nat,how: C.Form}

def classify(+c: N.Context,+kind: Nat,+tok: Nat) -> Label:
  match kind:
    case 5n: Declared{L.Struct{},tok,C.decide(c,tok)}
    case 7n: Declared{L.Enum{},tok,C.decide(c,tok)}
    case 43n: Value{}
    case tag: Declared{L.Plain{tag},tok,C.decide(c,tok)}

def pick(+c: N.Context,+node: Nat,+ns: H.Nodes,valid: Bool) -> Label:
  match valid:
    case False{}: Absent{}
    case True{}: classify(c,col(ns,node,2n),col(ns,node,3n))

def found(+c: N.Context,+node: Nat,fields: W.Slot) -> Label:
  match fields:
    case W.Cell{16n,W.Header{h,W.Rows{d,64n,_,xs}},_}:
      +ns : H.Nodes = H.Table{h,d,xs}
      pick(c,node,ns,H.valid(node,ns))
    case _: Absent{}

def active(name: Label,b: Bool) -> Label:
  match b:
    case False{}: Absent{}
    case True{}: name

def named(+c: N.Context,+node: Nat) -> Label:
  active(found(c,node,V.others(N.site(c))),H.sign(node))

def label(+c: N.Context) -> Label:
  named(c,N.decl(c,0n))

# The first note starts at revision one. Later notes start at
# the revision left by the preceding location append.
def advance(+rev: Nat,name: Label) -> Nat:
  match name:
    case Declared{k,tok,how}:
      match how:
        case C.Quoted{}: 5n+rev
        case _: 3n+rev
    case _: 3n+rev

def revision(name: Label) -> Nat:
  advance(1n,name)

def connector(k: L.Decl) -> List<&2,Nat>:
  match k:
    case L.Plain{_}: E.connector()
    case _: [32n,114n,101n,102n,101n,114n,101n,110n,99n,101n,100n,32n,97n,116n,32n]

def spelling(c: N.Context,xs: List<&2,Nat>,name: Label) -> List<&2,Nat>:
  match name:
    case Absent{}: E.bytes(xs)
    case Value{}: bytes(xs)
    case Declared{k,tok,how}:
      match how:
        case C.Quoted{}: S.concat(R.bytes(c,tok,S.concat(xs,E.heading())),connector(k))
        case _: S.concat(S.concat(S.concat(xs,E.heading()),E.unnamed()),connector(k))

def message(+c: N.Context) -> List<&2,Nat>:
  spelling(c,V.message(N.site(c)),label(c))

def target(+rev: Nat,+c: N.Context,+places: E.Images,+t: Nat,+base: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+name: Label) -> W.Flow:
  +out = spelling(c,xs,name)
  H.align(W.Run{E.final(places,t,base),W.EmptyStack{},E.memory(out,advance(rev,name),node,t,row)},places)

def Eligible(+c: N.Context,+node: Nat,+ns: H.Nodes,name: Label) -> Type:
  match name:
    case Absent{}: Empty
    case Value{}: {col(ns,node,2n) == 43n : Nat}
    case Declared{k,+tok,how}:
      {col(ns,node,2n) == L.number(k) : Nat} & {col(ns,node,3n) == tok : Nat} &
      L.KindTests(k) & C.Evidence(c,tok,how)

# No lookup occurs for a negative index. Otherwise the program has
# a contiguous node table, whose length determines whether naming runs.
def InRange(+c: N.Context,+ns: H.Nodes,+node: Nat,b: Bool) -> Type:
  match b:
    case False{}: Unit
    case True{}:
      {Nat.is_ge(node,S.rows(H.rows(ns))) == False{} : Bool} &
      {Nat.is_lt(node,S.rows(H.rows(ns))) == True{} : Bool} &
      Eligible(c,node,ns,pick(c,node,ns,True{}))

def Branch(+c: N.Context,+node: Nat,b: Bool) -> Type:
  match b:
    case False{}: Unit
    case True{}:
      &ns: H.Nodes -> &other: W.Slot ->
      {V.others(N.site(c)) == W.Cell{16n,H.table(ns),other} : W.Slot} &
      InRange(c,ns,node,H.valid(node,ns))

def Covered(+c: N.Context,+node: Nat) -> Type:
  Branch(c,node,H.sign(node))

def negative(+c: N.Context,+node: Nat,low: {H.sign(node) == False{} : Bool}) -> Covered(c,node):
  %Equal.sym(Bool,H.sign(node),False{},low) : Branch(c,node,_)
  Unit{}

# The final code reads the two flags and static connectors. Carry the
# other live locals and every extra append into the recording path.
def marked(+c: N.Context,+ns: H.Nodes,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+k: L.Decl,+tok: Nat) -> W.Locals:
  +base : W.Locals = W.SetAt{0n,N.program(c),ls}
  read_at(ns,node,L.number(k),tok,current(places,t,base,ns))

def carried(+rev: Nat,+c: N.Context,+ns: H.Nodes,+places: E.Images,+t: Nat,+ls: W.Locals,
            +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+k: L.Decl,+tok: Nat,how: C.Form) -> W.Flow:
  +loc = marked(c,ns,places,t,ls,node,k,tok)
  +prefix = S.concat(xs,E.heading())
  C.end(rev,c,k,tok,loc,prefix,E.fields(node,t,row),how)

def connected(+rev: Nat,+c: N.Context,+ns: H.Nodes,+places: E.Images,+t: Nat,+ls: W.Locals,
              +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,+k: L.Decl,+tok: Nat,+how: C.Form) ->
  {H.align(D.ran(T.suffixes(),carried(rev,c,ns,places,t,ls,node,row,xs,k,tok,how),m),places) ==
   target(rev,c,places,t,W.SetAt{0n,N.program(c),ls},node,row,xs,Declared{k,tok,how}) : W.Flow}:
  match k:
    case L.Plain{_}:
      match how:
        case C.Negative{}: {==}
        case C.Beyond{}: {==}
        case C.Different{}: {==}
        case C.Quoted{}: {==}
    case L.Struct{}:
      match how:
        case C.Negative{}: {==}
        case C.Beyond{}: {==}
        case C.Different{}: {==}
        case C.Quoted{}: {==}
    case L.Enum{}:
      match how:
        case C.Negative{}: {==}
        case C.Beyond{}: {==}
        case C.Different{}: {==}
        case C.Quoted{}: {==}

def identified(+rev: Nat,+c: N.Context,+ns: H.Nodes,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,
               +xs: List<&2,Nat>,+m: Nat,+k: L.Decl,+tok: Nat,
               tag: {col(ns,node,2n) == L.number(k) : Nat},id: {col(ns,node,3n) == tok : Nat},
               kind: L.KindTests(k),+how: C.Form,ok: C.Evidence(c,tok,how)) ->
  {say(loaded(rev,places,t,W.SetAt{0n,N.program(c),ls},node,row,xs,ns,col(ns,node,2n)),places,m) ==
   target(rev,c,places,t,W.SetAt{0n,N.program(c),ls},node,row,xs,Declared{k,tok,how}) : W.Flow}:
  +base : W.Locals = W.SetAt{0n,N.program(c),ls}
  +goal = target(rev,c,places,t,base,node,row,xs,Declared{k,tok,how})
  +prefix = S.concat(xs,E.heading())
  +loc = marked(c,ns,places,t,ls,node,k,tok)
  +fields = E.fields(node,t,row)
  +begin = C.selected(rev,c,k,tok,loc,prefix,fields)
  +end = carried(rev,c,ns,places,t,ls,node,row,xs,k,tok,how)
  %Equal.sym(Nat,col(ns,node,2n),L.number(k),tag) :
    {say(loaded(rev,places,t,base,node,row,xs,ns,_),places,m) == goal : W.Flow}
  %Equal.sym(Nat,col(ns,node,3n),tok,id) :
    {say(W.Run{read_at(ns,node,L.number(k),_,current(places,t,base,ns)),W.EmptyStack{},E.memory(prefix,1n+rev,node,t,row)},places,m) == goal : W.Flow}
  %Equal.sym(W.Flow,C.spell(begin,m),end,C.complete(rev,c,k,tok,loc,prefix,fields,m,kind,how,ok)) :
    {H.align(D.ran(T.suffixes(),_,m),places) == goal : W.Flow}
  connected(rev,c,ns,places,t,ls,node,row,xs,m,k,tok,how)

def allowed(+rev: Nat,+c: N.Context,+ns: H.Nodes,+other: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,
            +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,
            owner: {H.program(c,ns,other) == N.program(c) : W.Slot},
            low: {Nat.is_ge(node,S.rows(H.rows(ns))) == False{} : Bool},
            high: {Nat.is_lt(node,S.rows(H.rows(ns))) == True{} : Bool},
            +name: Label,ok: Eligible(c,node,ns,name)) ->
  {body(rev,ns,node,places,t,W.SetAt{0n,H.program(c,ns,other),ls},row,xs,m) ==
   target(rev,c,places,t,W.SetAt{0n,H.program(c,ns,other),ls},node,row,xs,name) : W.Flow}:
  match name:
    case Absent{}: match ok:
    case Value{}: function(rev,c,ns,other,places,t,ls,node,row,xs,m,low,high,ok)
    case Declared{+k,+tok,+how}:
      (kind,id,ordinary,ready) = ok
      +base : W.Locals = W.SetAt{0n,H.program(c,ns,other),ls}
      +entry = H.checked(rev,places,t,base,node,row,xs,ns,True{})
      +yes = loaded(rev,places,t,base,node,row,xs,ns,col(ns,node,2n))
      +goal = target(rev,c,places,t,base,node,row,xs,Declared{k,tok,how})
      +ge = Nat.is_ge(node,S.rows(H.rows(ns)))
      +lt = Nat.is_lt(node,S.rows(H.rows(ns)))
      %Equal.sym(W.Flow,D.ran(T.read_decl(),entry,m),checked(ge,lt,yes),
        fields(rev,c,ns,other,places,t,ls,node,row,xs,m)) :
        {say(_,places,m) == goal : W.Flow}
      %Equal.sym(Bool,ge,False{},low) : {say(checked(_,lt,yes),places,m) == goal : W.Flow}
      %Equal.sym(Bool,lt,True{},high) : {say(checked(False{},_,yes),places,m) == goal : W.Flow}
      %Equal.sym(W.Slot,H.program(c,ns,other),N.program(c),owner) :
        {say(loaded(rev,places,t,W.SetAt{0n,_,ls},node,row,xs,ns,col(ns,node,2n)),places,m) ==
         target(rev,c,places,t,W.SetAt{0n,_,ls},node,row,xs,Declared{k,tok,how}) : W.Flow}
      identified(rev,c,ns,places,t,ls,node,row,xs,m,k,tok,kind,id,ordinary,how,ready)

def Described(+rev: Nat,+c: N.Context,+p: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,m: Nat,name: Label) -> Type:
  +base : W.Locals = W.SetAt{0n,p,ls}
  {H.align(E.describe(E.start(places,t,base,node,row,xs,rev),m),places) ==
   target(rev,c,places,t,base,node,row,xs,name) : W.Flow}

def valid(+rev: Nat,+c: N.Context,+ns: H.Nodes,+other: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,
          +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,low: {H.sign(node) == True{} : Bool},
          owner: {H.program(c,ns,other) == N.program(c) : W.Slot},
          +b: Bool,eq: {H.valid(node,ns) == b : Bool},ok: InRange(c,ns,node,b)) ->
  Described(rev,c,H.program(c,ns,other),places,t,ls,node,row,xs,m,pick(c,node,ns,b)):
  match b:
    case False{}: H.upper(rev,c,ns,other,places,t,ls,node,row,xs,m,low,eq)
    case True{}:
      (below,inside,elig) = ok
      +base : W.Locals = W.SetAt{0n,H.program(c,ns,other),ls}
      +entry = E.start(places,t,base,node,row,xs,rev)
      +goal = target(rev,c,places,t,base,node,row,xs,pick(c,node,ns,True{}))
      %Equal.sym(W.Flow,H.test(entry,m),H.checked(rev,places,t,base,node,row,xs,ns,H.valid(node,ns)),
        H.searched(rev,c,ns,other,places,t,ls,node,row,xs,m,low)) :
        {H.align(E.suffix(_,m),places) == goal : W.Flow}
      %Equal.sym(Bool,H.valid(node,ns),True{},eq) :
        {H.align(E.suffix(H.checked(rev,places,t,base,node,row,xs,ns,_),m),places) == goal : W.Flow}
      allowed(rev,c,ns,other,places,t,ls,node,row,xs,m,owner,below,inside,pick(c,node,ns,True{}),elig)

def agrees(+c: N.Context,+node: Nat,+ns: H.Nodes,+other: W.Slot) ->
  {found(c,node,W.Cell{16n,H.table(ns),other}) == pick(c,node,ns,H.valid(node,ns)) : Label}:
  match ns:
    case H.Table{h,d,xs}: {==}

def for_fields(+rev: Nat,+c: N.Context,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,m: Nat,+fields: W.Slot) -> Type:
  Described(rev,c,H.owner(c,fields),places,t,ls,node,row,xs,m,found(c,node,fields))

def choose(+rev: Nat,+c: N.Context,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,
           +b: Bool,same: {H.sign(node) == b : Bool},ok: Branch(c,node,b)) ->
  Described(rev,c,N.program(c),places,t,ls,node,row,xs,m,active(found(c,node,V.others(N.site(c))),b)):
  match b:
    case False{}:
      +base : W.Locals = W.SetAt{0n,N.program(c),ls}
      %E.described(places,t,base,node,row,xs,rev,m,same) :
        {H.align(E.describe(E.start(places,t,base,node,row,xs,rev),m),places) == H.align(_,places) : W.Flow}
      {==}
    case True{}:
      (+ns,+other,+eq,ready) = ok
      +v : W.Slot = W.Cell{16n,H.table(ns),other}
      %Equal.sym(W.Slot,V.others(N.site(c)),v,eq) :
        for_fields(rev,c,places,t,ls,node,row,xs,m,_)
      %Equal.sym(Label,found(c,node,v),pick(c,node,ns,H.valid(node,ns)),agrees(c,node,ns,other)) :
        Described(rev,c,H.program(c,ns,other),places,t,ls,node,row,xs,m,_)
      valid(rev,c,ns,other,places,t,ls,node,row,xs,m,same,
        %Equal.sym(W.Slot,V.others(N.site(c)),v,eq) : {H.owner(c,v) == H.owner(c,_) : W.Slot} {==},
        H.valid(node,ns),{==},ready)

def describe(+rev: Nat,+c: N.Context,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,
              ok: Covered(c,node)) -> Described(rev,c,N.program(c),places,t,ls,node,row,xs,m,named(c,node)):
  choose(rev,c,places,t,ls,node,row,xs,m,H.sign(node),{==},ok)

def described(+c: N.Context,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,
              ok: Covered(c,node)) -> Described(1n,c,N.program(c),places,t,ls,node,row,xs,m,named(c,node)):
  describe(1n,c,places,t,ls,node,row,xs,m,ok)
