import Base
import ./DiagnosticChoice.bend as C
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./DiagnosticMessage.bend as D
import ./Target.bend as T
import ./CodeJoin.bend as J

def split() ->
  {J.emit(J.prefix(T.intro()),W.Block{J.emit(J.prefix(T.sign()),J.emit(J.prefix(T.available()),T.name())),T.suffixes()}) ==
   T.describe() : W.Code}:
  {==}

# Offsets in the local channel are independent of module addresses.
type Images is Data:
  At{decl: Nat,start: Nat,function: Nat,ref: Nat,from: Nat}

def function_at(places: Images) -> Nat:
  match places:
    case At{a,b,c,d,e}: c

def ref_at(places: Images) -> Nat:
  match places:
    case At{a,b,c,d,e}: d

def decl(places: Images) -> Nat:
  match places:
    case At{a,b,c,d,e}: a

def note(places: Images) -> Nat:
  match places:
    case At{a,b,c,d,e}: b

def from_at(places: Images) -> Nat:
  match places:
    case At{a,b,c,d,e}: e

# The images form the base of the local environment. Carry over every
# other local that can be read on this path after the three appends.
def table(+places: Images,+ls: W.Locals) -> W.Locals:
  images = T.views(decl(places),note(places),function_at(places),ref_at(places),from_at(places),W.BaseLocals{})
  W.SetAt{20n,W.get(ls,20n),W.SetAt{19n,W.get(ls,19n),W.SetAt{18n,W.get(ls,18n),W.SetAt{17n,W.get(ls,17n),
  W.SetAt{16n,W.get(ls,16n),W.SetAt{14n,W.get(ls,14n),W.SetAt{13n,W.get(ls,13n),
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),W.SetAt{3n,W.get(ls,3n),
  W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),images}}}}}}}}}}}}}}

def heading() -> List<&2,Nat>:
  [10n,32n,32n,110n,111n,116n,101n,58n,32n,119n,104n,105n,108n,101n,32n,105n,110n,115n,116n,97n,110n,116n,105n,97n,116n,105n,110n,103n,32n]

def unnamed() -> List<&2,Nat>:
  [100n,101n,99n,108n,97n,114n,97n,116n,105n,111n,110n]

def connector() -> List<&2,Nat>:
  [32n,99n,97n,108n,108n,101n,100n,32n,102n,114n,111n,109n,32n]

def bytes(xs: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(S.concat(S.concat(xs,heading()),unnamed()),connector())

def fields(node: Nat,t: Nat,row: W.Slot) -> W.Slot:
  W.Cell{24n,W.Long{node},W.Cell{32n,W.Long{t},row}}

def memory(xs: List<&2,Nat>,version: Nat,node: Nat,t: Nat,row: W.Slot) -> W.State:
  W.text_state(S.Good{S.Buffer{Nil{},xs}},version,W.Copying{W.Saved{},72n,fields(node,t,row)})

def live(places: Images,t: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{16n,W.Frame{24n},W.SetAt{15n,W.Frame{0n},W.SetAt{9n,W.Long{t},table(places,ls)}}}

def temps(value: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.Unknown{},W.SetAt{25n,W.Unknown{},W.SetAt{26n,W.Unknown{},W.SetAt{11n,W.Unknown{},
    W.SetAt{22n,W.Unknown{},W.SetAt{23n,W.Unknown{},W.SetAt{10n,value,W.SetAt{21n,W.Frame{0n},ls}}}}}}}}

def clear(+places: Images,+t: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{22n,W.Flag{False{}},W.SetAt{21n,W.Flag{False{}},temps(W.Packed{note(places),29n,heading()},W.SetAt{7n,W.Long{t},live(places,t,ls)})}}

def fallback(places: Images,ls: W.Locals) -> W.Locals:
  value : W.Slot = W.Packed{decl(places),11n,unnamed()}
  W.SetAt{25n,W.Unknown{},W.SetAt{26n,W.Unknown{},W.SetAt{27n,W.Unknown{},W.SetAt{11n,W.Unknown{},
    W.SetAt{23n,W.Unknown{},W.SetAt{24n,W.Unknown{},W.SetAt{10n,value,W.SetAt{21n,W.Frame{0n},ls}}}}}}}}

def final(+places: Images,+t: Nat,ls: W.Locals) -> W.Locals:
  temps(W.Packed{from_at(places),13n,connector()},fallback(places,clear(places,t,ls)))

def start(+places: Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+v: Nat) -> W.Flow:
  W.Run{live(places,t,ls),W.EmptyStack{},memory(xs,v,node,t,row)}

def begun(+places: Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+v: Nat,s: W.Stack) -> W.Flow:
  W.Run{clear(places,t,ls),s,memory(S.concat(xs,heading()),1n+v,node,t,row)}

def completed(+places: Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+v: Nat) -> W.Flow:
  W.Run{final(places,t,ls),W.EmptyStack{},memory(bytes(xs),3n+v,node,t,row)}

def opened(+places: Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+v: Nat,+m: Nat) ->
  {D.ran(T.intro(),start(places,t,ls,node,row,xs,v),m) == begun(places,t,ls,node,row,xs,v,W.EmptyStack{}) : W.Flow}:
  {==}

def tested(+places: Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+v: Nat,+m: Nat) ->
  {D.ran(T.sign(),begun(places,t,ls,node,row,xs,v,W.EmptyStack{}),m) ==
   begun(places,t,ls,node,row,xs,v,W.Push{W.Flag{Cmp.is_ge(Z.compare(node,0n))},W.EmptyStack{}}) : W.Flow}:
  {==}

def missing(+places: Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+v: Nat,+m: Nat) ->
  {D.ran(T.available(),begun(places,t,ls,node,row,xs,v,W.Push{W.Flag{False{}},W.EmptyStack{}}),m) ==
   W.Jump{0n,clear(places,t,ls),memory(S.concat(xs,heading()),1n+v,node,t,row)} : W.Flow}:
  {==}

def appended(+places: Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+v: Nat,+m: Nat) ->
  {D.ran(T.suffixes(),begun(places,t,ls,node,row,xs,v,W.EmptyStack{}),m) == completed(places,t,ls,node,row,xs,v) : W.Flow}:
  {==}

# Either the bound check jumps past the reads or the in-range path
# runs the two field reads and selects its label before the suffixes.
def suffix(f: W.Flow,+m: Nat) -> W.Flow:
  match f:
    case W.Jump{0n,ls,st}: D.ran(T.suffixes(),W.Run{ls,W.EmptyStack{},st},m)
    case W.Run{ls,W.EmptyStack{},st}:
      read = D.ran(T.read_decl(),W.Run{ls,W.EmptyStack{},st},m)
      D.ran(T.suffixes(),C.dispatch(read,m),m)
    case _: W.Trap{}

def describe(f: W.Flow,+m: Nat) -> W.Flow:
  suffix(D.ran(T.available(),D.ran(T.sign(),D.ran(T.intro(),f,m),m),m),m)

def described(+places: Images,+t: Nat,+ls: W.Locals,+node: Nat,+row: W.Slot,+xs: List<&2,Nat>,+v: Nat,+m: Nat,
               absent: {Cmp.is_ge(Z.compare(node,0n)) == False{} : Bool}) ->
  {describe(start(places,t,ls,node,row,xs,v),m) == completed(places,t,ls,node,row,xs,v) : W.Flow}:
  +entry = start(places,t,ls,node,row,xs,v)
  +head = begun(places,t,ls,node,row,xs,v,W.EmptyStack{})
  +goal = completed(places,t,ls,node,row,xs,v)
  +sign = Cmp.is_ge(Z.compare(node,0n))
  %Equal.sym(W.Flow,D.ran(T.intro(),entry,m),head,opened(places,t,ls,node,row,xs,v,m)) :
    {suffix(D.ran(T.available(),D.ran(T.sign(),_,m),m),m) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.sign(),head,m),begun(places,t,ls,node,row,xs,v,W.Push{W.Flag{sign},W.EmptyStack{}}),tested(places,t,ls,node,row,xs,v,m)) :
    {suffix(D.ran(T.available(),_,m),m) == goal : W.Flow}
  %Equal.sym(Bool,sign,False{},absent) :
    {suffix(D.ran(T.available(),begun(places,t,ls,node,row,xs,v,W.Push{W.Flag{_},W.EmptyStack{}}),m),m) == goal : W.Flow}
  +untaken = begun(places,t,ls,node,row,xs,v,W.Push{W.Flag{False{}},W.EmptyStack{}})
  +next : W.Flow = W.Jump{0n,clear(places,t,ls),memory(S.concat(xs,heading()),1n+v,node,t,row)}
  %Equal.sym(W.Flow,D.ran(T.available(),untaken,m),next,missing(places,t,ls,node,row,xs,v,m)) :
    {suffix(_,m) == goal : W.Flow}
  appended(places,t,ls,node,row,xs,v,m)
