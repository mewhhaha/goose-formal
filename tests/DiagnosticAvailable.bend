import Base
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./DiagnosticMessage.bend as D
import ./DiagnosticNote.bend as E
import ./DiagnosticSites.bend as N
import ./Visit.bend as V
import ./Target.bend as T

# Node rows are 64 bytes. Kind, token and symbol are signed i32 fields.
type Nodes is Data:
  Table{header: Nat,data: Nat,rows: List<&2,List<&2,Nat>>}

def rows(ns: Nodes) -> List<&2,List<&2,Nat>>:
  match ns:
    case Table{_,_,xs}: xs

def data(ns: Nodes) -> W.Slot:
  match ns:
    case Table{_,d,xs}: W.Rows{d,64n,W.Column{16n,2n,W.Dword{},W.Column{20n,3n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}},xs}

def table(+ns: Nodes) -> W.Slot:
  match ns:
    case Table{+h,d,xs}: W.Header{h,data(Table{h,d,xs})}

def sign(node: Nat) -> Bool:
  Cmp.is_ge(Z.compare(node,0n))

def valid(node: Nat,ns: Nodes) -> Bool:
  Cmp.is_lt(Z.compare(node,S.rows(rows(ns))))

def owner(+c: N.Context,fields: W.Slot) -> W.Slot:
  V.program(D.site(N.with_fields(c,fields),N.depth(c)))

def program(c: N.Context,ns: Nodes,other: W.Slot) -> W.Slot:
  owner(c,W.Cell{16n,table(ns),other})

# The only new local is the array header left by local.tee 23.
def checked(+rev: Nat,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+ns: Nodes,+below: Bool) -> W.Flow:
  +memory = E.memory(S.concat(xs,E.heading()),1n+rev,node,t,row)
  +header : W.Locals = W.SetAt{23n,table(ns),E.clear(places,t,ls)}
  Bool.pick(W.Flow,Bool.not(below),W.Jump{0n,header,memory},W.Run{header,W.EmptyStack{},memory})

def available(+rev: Nat,+c: N.Context,+ns: Nodes,+other: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,
              +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat) ->
  {D.ran(T.available(),E.begun(places,t,W.SetAt{0n,program(c,ns,other),ls},node,row,xs,rev,W.Push{W.Flag{True{}},W.EmptyStack{}}),m) ==
   checked(rev,places,t,W.SetAt{0n,program(c,ns,other),ls},node,row,xs,ns,valid(node,ns)) : W.Flow}:
  match ns:
    case Table{h,d,rs}: {==}

# Bring every live local forward again after the three appends.
# The static images remain unchanged and no subsequent instruction
# can read the temporary header in local 23.
def align(f: W.Flow,+places: E.Images) -> W.Flow:
  match f:
    case W.Run{+ls,W.EmptyStack{},st}:
      W.Run{W.SetAt{15n,W.get(ls,15n),W.SetAt{9n,W.get(ls,9n),W.SetAt{6n,W.get(ls,6n),W.SetAt{0n,W.get(ls,0n),E.table(places,ls)}}}},W.EmptyStack{},st}
    case _: W.Trap{}

def Unnamed(+rev: Nat,+p: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat) -> Type:
  +base : W.Locals = W.SetAt{0n,p,ls}
  {align(E.describe(E.start(places,t,base,node,row,xs,rev),m),places) ==
   align(E.completed(places,t,base,node,row,xs,rev),places) : W.Flow}

def test(f: W.Flow,+m: Nat) -> W.Flow:
  D.ran(T.available(),D.ran(T.sign(),D.ran(T.intro(),f,m),m),m)

def searched(+rev: Nat,+c: N.Context,+ns: Nodes,+other: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,
             +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,low: {sign(node) == True{} : Bool}) ->
  {test(E.start(places,t,W.SetAt{0n,program(c,ns,other),ls},node,row,xs,rev),m) ==
   checked(rev,places,t,W.SetAt{0n,program(c,ns,other),ls},node,row,xs,ns,valid(node,ns)) : W.Flow}:
  +base : W.Locals = W.SetAt{0n,program(c,ns,other),ls}
  +head = E.begun(places,t,base,node,row,xs,rev,W.EmptyStack{})
  +entry = E.start(places,t,base,node,row,xs,rev)
  +goal = checked(rev,places,t,base,node,row,xs,ns,valid(node,ns))
  +signed = E.begun(places,t,base,node,row,xs,rev,W.Push{W.Flag{sign(node)},W.EmptyStack{}})
  %Equal.sym(W.Flow,D.ran(T.intro(),entry,m),head,E.opened(places,t,base,node,row,xs,rev,m)) :
    {D.ran(T.available(),D.ran(T.sign(),_,m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.sign(),head,m),signed,E.tested(places,t,base,node,row,xs,rev,m)) :
    {D.ran(T.available(),_,m) == goal : W.Flow}
  %Equal.sym(Bool,sign(node),True{},low) :
    {D.ran(T.available(),E.begun(places,t,base,node,row,xs,rev,W.Push{W.Flag{_},W.EmptyStack{}}),m) == goal : W.Flow}
  available(rev,c,ns,other,places,t,ls,node,row,xs,m)

def upper(+rev: Nat,+c: N.Context,+ns: Nodes,+other: W.Slot,+places: E.Images,+t: Nat,+ls: W.Locals,
          +node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+m: Nat,low: {sign(node) == True{} : Bool},high: {valid(node,ns) == False{} : Bool}) ->
  Unnamed(rev,program(c,ns,other),places,t,ls,node,row,xs,m):
  +base : W.Locals = W.SetAt{0n,program(c,ns,other),ls}
  +entry = E.start(places,t,base,node,row,xs,rev)
  +goal = align(E.completed(places,t,base,node,row,xs,rev),places)
  %Equal.sym(W.Flow,test(entry,m),checked(rev,places,t,base,node,row,xs,ns,valid(node,ns)),
    searched(rev,c,ns,other,places,t,ls,node,row,xs,m,low)) :
    {align(E.suffix(_,m),places) == goal : W.Flow}
  %Equal.sym(Bool,valid(node,ns),False{},high) :
    {align(E.suffix(checked(rev,places,t,base,node,row,xs,ns,_),m),places) == goal : W.Flow}
  {==}
