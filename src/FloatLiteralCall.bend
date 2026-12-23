import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Signed.bend as Z
import ./Bits.bend as B
import ./SelectedFlow.bend as P
import ./CallResult.bend as Out
import ./NumericState.bend as NS
import ./NumericWord.bend as NW
import ./LiteralTree.bend as L
import ./LiteralCall.bend as LC
import ./FloatTreeResult.bend as FR
import ./DepthCall.bend as D

# The query of check_float_literal_tree in optimized Wasm. It calls itself,
# the numeric type query and the check for integer literals.
#
# What all calls share: the tables of nodes, types and symbols with their
# data and header addresses, the code of the two other queries, the number
# of calls of the integer check and the modulus.
type Table is Data:
  Of{rows: List<&2,List<&2,Nat>>, data: Nat, header: Nat}

type Site is Data:
  At{nodes: Table, types: Table, symbols: Table, program: Nat, query: W.Code, calls: Nat, modulus: Nat}

def rows(t: Table) -> List<&2,List<&2,Nat>>:
  match t:
    case Of{a,b,c}: a

def data(t: Table) -> Nat:
  match t:
    case Of{a,b,c}: b

def header(t: Table) -> Nat:
  match t:
    case Of{a,b,c}: c

def nodes(c: Site) -> Table:
  match c:
    case At{x,t,y,r,q,l,m}: x

def types(c: Site) -> Table:
  match c:
    case At{x,t,y,r,q,l,m}: t

def symbols(c: Site) -> Table:
  match c:
    case At{x,t,y,r,q,l,m}: y

def program(c: Site) -> Nat:
  match c:
    case At{x,t,y,r,q,l,m}: r

def query(c: Site) -> W.Code:
  match c:
    case At{x,t,y,r,q,l,m}: q

def calls(c: Site) -> Nat:
  match c:
    case At{x,t,y,r,q,l,m}: l

def modulus(c: Site) -> Nat:
  match c:
    case At{x,t,y,r,q,l,m}: m

def xs(c: Site) -> List<&2,List<&2,Nat>>:
  rows(nodes(c))

def ts(c: Site) -> List<&2,List<&2,Nat>>:
  rows(types(c))

def ys(c: Site) -> List<&2,List<&2,Nat>>:
  rows(symbols(c))

def visits(+c: Site) -> Nat:
  1n+S.rows(ts(c))

def run(+c: Site) -> D.Run:
  D.With{modulus(c),visits(c),4n,True{}}

def policy(+c: Site) -> S.Policy:
  S.Modulo{modulus(c)}

def source(+c: Site) -> S.Value:
  FR.record(xs(c),ts(c),ys(c))

# The integer check, which a caller can treat like any other query.
def use(+c: Site) -> LC.Use:
  LC.Per{modulus(c),visits(c)}

def wide(+c: Site) -> LC.Other:
  LC.Wide{ts(c),data(types(c)),header(types(c))}

def literal(+c: Site) -> W.Code:
  LC.child(calls(c),visits(c))

# The code of one call with its three queries left open.
def graft(c: W.Code,+k: W.Code,+q: W.Code,+u: W.Code) -> W.Code:
  match c:
    case W.End{}: W.End{}
    case W.Step{op,t}: W.Step{op,graft(t,k,q,u)}
    case W.Block{b,t}: W.Block{graft(b,k,q,u),graft(t,k,q,u)}
    case W.Loop{b,t}: W.Loop{b,graft(t,k,q,u)}
    case W.Call{+i,+n,b,t}: W.Call{i,n,Bool.pick(W.Code,W.same_index(i,T.check_float_literal_tree_index()),k,
      Bool.pick(W.Code,W.same_index(i,T.check_literal_tree_index()),q,
        Bool.pick(W.Code,W.same_index(i,W.Groups{49n,4n}),u,b))),graft(t,k,q,u)}
    case W.IfVoid{b,t}: W.IfVoid{b,graft(t,k,q,u)}
    case W.IfElse{x,y,t}: W.IfElse{graft(x,k,q,u),graft(y,k,q,u),graft(t,k,q,u)}
    case W.If32{x,y,t}: W.If32{graft(x,k,q,u),graft(y,k,q,u),graft(t,k,q,u)}
    case W.If64{x,y,t}: W.If64{graft(x,k,q,u),graft(y,k,q,u),graft(t,k,q,u)}

def linked(+c: Site,+k: W.Code) -> W.Code:
  graft(T.check_float_literal_tree_body(),k,literal(c),query(c))

# The blocks of the function, in order.
def loading(+c: Site,+k: W.Code) -> W.Code:
  D.next(D.main(linked(c,k)))

def number(+c: Site,+k: W.Code) -> W.Code:
  D.from(loading(c,k))

def name(+c: Site,+k: W.Code) -> W.Code:
  D.next(number(c,k))

def last(+c: Site,+k: W.Code) -> W.Code:
  D.next(name(c,k))

def branch(+c: Site,+k: W.Code) -> W.Code:
  D.next(last(c,k))

def prefix(+c: Site,+k: W.Code) -> W.Code:
  D.next(branch(c,k))

def binary(+c: Site,+k: W.Code) -> W.Code:
  D.next(prefix(c,k))

def finish(+c: Site,+k: W.Code) -> W.Code:
  D.next(binary(c,k))

# The code after the first call of the numeric type query, and the code
# up to and in the last block.
def after(c: W.Code) -> W.Code:
  match c:
    case W.Call{+i,_,_,+t}: Bool.pick(W.Code,W.same_index(i,W.Groups{49n,4n}),t,after(t))
    case W.Step{_,t}: after(t)
    case _: W.End{}

def closing(t: W.Code) -> Bool:
  match t:
    case W.End{}: True{}
    case _: False{}

def upto(c: W.Code) -> W.Code:
  match c:
    case W.Block{b,+t}: Bool.pick(W.Code,closing(t),W.End{},W.Block{b,upto(t)})
    case W.Step{op,t}: W.Step{op,upto(t)}
    case W.Call{i,n,b,t}: W.Call{i,n,b,upto(t)}
    case W.If32{y,n,t}: W.If32{y,n,upto(t)}
    case W.If64{y,n,t}: W.If64{y,n,upto(t)}
    case W.IfVoid{y,t}: W.IfVoid{y,upto(t)}
    case _: W.End{}

def final(c: W.Code) -> W.Code:
  match c:
    case W.Block{+b,+t}: Bool.pick(W.Code,closing(t),b,final(t))
    case W.Step{_,t}: final(t)
    case W.Call{_,_,_,t}: final(t)
    case W.If32{_,_,t}: final(t)
    case W.If64{_,_,t}: final(t)
    case W.IfVoid{_,t}: final(t)
    case _: W.End{}

# A name: its type, the row of its symbol and the tests on its declaration.
def judged_name(+c: Site,+k: W.Code) -> W.Code:
  after(D.head(name(c,k)))

def tests(+c: Site,+k: W.Code) -> W.Code:
  final(judged_name(c,k))

# Arithmetic: its operator, the types of its operands, its own type and
# then one operand after the other.
def operators(+c: Site,+k: W.Code) -> W.Code:
  D.head(D.from(D.head(binary(c,k))))

def operands(+c: Site,+k: W.Code) -> W.Code:
  D.next(D.from(D.head(binary(c,k))))

def own(+c: Site,+k: W.Code) -> W.Code:
  D.head(D.from(operands(c,k)))

def pair(+c: Site,+k: W.Code) -> W.Code:
  D.next(D.from(operands(c,k)))

def left_judged(+c: Site,+k: W.Code) -> W.Code:
  after(pair(c,k))

def arms(c: W.Code) -> W.Code:
  match c:
    case W.If32{y,n,t}: W.If32{y,n,t}
    case W.Block{_,t}: arms(t)
    case W.Step{_,t}: arms(t)
    case _: W.End{}

def rejoin(c: W.Code) -> W.Code:
  match c:
    case W.If32{_,_,t}: t
    case _: W.End{}

def yes(c: W.Code) -> W.Code:
  match c:
    case W.If32{y,_,_}: y
    case _: W.End{}

def second(+c: Site,+k: W.Code) -> W.Code:
  rejoin(arms(left_judged(c,k)))

def right_judged(+c: Site,+k: W.Code) -> W.Code:
  after(yes(second(c,k)))

# The locals of a call. The entry and the nested calls bind the same
# arguments in different orders.
def args(root: Bool,+rec: W.Slot,+i: Nat,+d: Nat,+b: W.Locals) -> W.Locals:
  match root:
    case True{}: W.SetAt{2n,W.Long{d},W.SetAt{1n,W.Long{i},W.SetAt{0n,rec,b}}}
    case False{}: W.SetAt{0n,rec,W.SetAt{1n,W.Long{i},W.SetAt{2n,W.Long{d},b}}}

def node_rows(+c: Site) -> W.Slot:
  W.Rows{data(nodes(c)),64n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{28n,5n,W.Dword{},
    W.Column{36n,7n,W.Dword{},W.Column{40n,8n,W.Dword{},W.Column{44n,9n,W.Dword{},W.Column{48n,10n,W.Dword{},
      W.Column{52n,11n,W.Dword{},W.Unknown{}}}}}}}}}},xs(c)}

def symbol_rows(+c: Site) -> W.Slot:
  W.Rows{data(symbols(c)),112n,W.Column{16n,2n,W.Word{},W.Column{40n,5n,W.Word{},W.Unknown{}}},ys(c)}

def node_view(+c: Site) -> W.Slot:
  W.Header{header(nodes(c)),node_rows(c)}

def symbol_view(+c: Site) -> W.Slot:
  W.Header{header(symbols(c)),symbol_rows(c)}

def place(+c: Site) -> NS.Site:
  NS.Among{program(c),data(types(c)),header(types(c)),node_view(c),W.Cell{48n,symbol_view(c),W.Unknown{}}}

def record(+c: Site) -> W.Slot:
  NS.program(ts(c),place(c))

def bottom(+root: Bool,+c: Site,+i: Nat,+d: Nat,+b: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Saved{},args(root,record(c),i,d,b)}

def node(o: Nat,+n: List<&2,Nat>) -> W.Slot:
  W.Record{o,0n,W.RowData{64n,W.Cell{0n,W.Long{S.cell(n,0n)},W.Cell{8n,W.Long{S.cell(n,1n)},W.Cell{16n,W.Full32{S.cell(n,2n)},
    W.Cell{28n,W.Full32{S.cell(n,5n)},W.Cell{36n,W.Full32{S.cell(n,7n)},W.Cell{40n,W.Full32{S.cell(n,8n)},W.Cell{44n,W.Full32{S.cell(n,9n)},
      W.Cell{48n,W.Full32{S.cell(n,10n)},W.Cell{52n,W.Full32{S.cell(n,11n)},W.Unknown{}}}}}}}}}}}}

def loaded(+c: Site,+i: Nat,+n: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  W.SetAt{9n,node(Nat.add(data(nodes(c)),Nat.mul(i,64n)),n),W.SetAt{11n,node_rows(c),W.SetAt{9n,node_view(c),ls}}}

def symbol(o: Nat,+s: List<&2,Nat>) -> W.Slot:
  W.Record{o,0n,W.RowData{112n,W.Cell{16n,W.Long{S.cell(s,2n)},W.Cell{40n,W.Long{S.cell(s,5n)},W.Unknown{}}}}}

def named(+c: Site,+j: Nat,+s: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{S.cell(s,2n)},W.SetAt{4n,symbol(Nat.add(data(symbols(c)),Nat.mul(j,112n)),s),W.SetAt{12n,W.Long{j},
    W.SetAt{11n,symbol_rows(c),W.SetAt{4n,symbol_view(c),ls}}}}}

def seen(+c: Site,+ls: W.Locals) -> W.Locals:
  W.SetAt{12n,node_rows(c),W.SetAt{4n,node_view(c),ls}}

# The type query's answer is kept with a flag, in one of four locals.
def judged(+slot: Nat,+w: Nat,h: Bool,ls: W.Locals) -> W.Locals:
  W.SetAt{slot,W.Flag{h},W.SetAt{11n,W.Long{w},ls}}

def typed(+slot: Nat,+c: Site,+j: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{slot,W.Full32{S.cell(S.row_at(xs(c),j),10n)},W.SetAt{12n,W.Long{j},W.SetAt{11n,node_rows(c),W.SetAt{slot,node_view(c),ls}}}}

def both_typed(+c: Site,+n: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  typed(10n,c,L.link(n,8n),typed(4n,c,L.link(n,7n),ls))

def start(+root: Bool,+c: Site,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>) -> W.Locals:
  loaded(c,i,n,bottom(root,c,i,d,b))

# The locals when the tests of a name end without an answer.
type Exit is Data:
  Unnamed{}
  Judged{type_id: Nat, float: Bool}
  Named{type_id: Nat}
  Read{type_id: Nat}
  Typed{type_id: Nat}

def over(e: Exit,+c: Site,+j: Nat,+s: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  match e:
    case Unnamed{}: ls
    case Judged{w,h}: judged(4n,w,h,ls)
    case Named{w}: named(c,j,s,judged(4n,w,True{},ls))
    case Read{w}: seen(c,named(c,j,s,judged(4n,w,True{},ls)))
    case Typed{w}: seen(c,seen(c,named(c,j,s,judged(4n,w,True{},ls))))

def deeper(d: Nat) -> Nat:
  S.sum(64n,d,1n)

def nested(+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals) -> W.Flow:
  D.at(k,D.ready(args(False{},record(c),i,deeper(d),W.shared(b))),run(c))

def integers(+c: Site,+i: Nat,+d: Nat,+b: W.Locals) -> W.Flow:
  D.at(literal(c),D.ready(args(False{},record(c),i,deeper(d),W.shared(b))),run(c))

def typing(+c: Site,+id: Nat,+b: W.Locals) -> W.Flow:
  D.at(query(c),D.ready(W.SetAt{0n,record(c),W.SetAt{1n,W.Long{id},W.shared(b)}}),run(c))

def pick(b: Bool,x: W.Flow,y: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,b,x,y)

def kind(+n: List<&2,Nat>,x: Nat) -> Bool:
  Nat.is_eq(L.link(n,2n),x)

def op(+n: List<&2,Nat>,x: Nat) -> Bool:
  Nat.is_eq(S.cell(n,0n),x)

def returned(r: Maybe<&2,Nat>,+ls: W.Locals) -> W.Flow:
  match r:
    case Some{w}: W.Run{ls,W.Push{W.Long{w},W.EmptyStack{}},W.Plain{W.Saved{}}}
    case None{}: W.Trap{}

def single(+w: Nat) -> Bool:
  Bool.or(Nat.is_eq(w,10n),Nat.is_eq(w,11n))

# The code tests both bounds of the integer types.
def integral(+w: Nat) -> Bool:
  Bool.pick(Bool,Cmp.is_ge(Z.compare(w,2n)),Cmp.is_le(Z.compare(w,9n)),False{})

def link_type(+c: Site,+j: Nat) -> Nat:
  L.link(S.row_at(xs(c),j),10n)

# The tests on the declaration of a name, up to its value.
def look(+a: Bool,+f: Bool,+v: Bool,+u: Bool,+q: Cmp,+one: W.Flow,two: W.Flow,three: W.Flow,four: W.Flow) -> W.Flow:
  pick(a,pick(f,D.inside(q,pick(v,D.inside(q,pick(Bool.not(u),three,D.inside(q,four))),two)),one),one)

def aim(+c: Site,+s: List<&2,Nat>) -> Nat:
  L.link(S.row_at(xs(c),S.cell(s,2n)),8n)

def follow(+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+s: List<&2,Nat>,+ls: W.Locals) -> W.Flow:
  P.path(D.at(D.store(True{},2n),W.resume(nested(c,k,aim(c,s),d,b),seen(c,ls)),run(c)))

# What follows the answer of the type query, once the flag is known.
def name_exit(+c: Site,+n: List<&2,Nat>,+w: Nat,+h: Bool,+ls: W.Locals) -> W.Flow:
  pick(Bool.not(h),D.jump(judged(4n,w,h,ls),0n),
    D.inside(Nat.cmp(L.link(n,11n),S.rows(ys(c))),
      D.ready(named(c,L.link(n,11n),S.row_at(ys(c),L.link(n,11n)),judged(4n,w,h,ls)))))

def own_exit(+c: Site,+i: Nat,+d: Nat,+b: W.Locals,+w: Nat,+h: Bool,+ls: W.Locals) -> W.Flow:
  pick(h,D.jump(judged(5n,w,h,ls),0n),P.path(D.at(D.store(True{},2n),W.resume(integers(c,i,d,b),judged(5n,w,h,ls)),run(c))))

def left_exit(+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+a: Nat,+u: Bool,+ls: W.Locals) -> W.Flow:
  pick(u,P.path(D.at(second(c,k),D.pushed(Some{True{}},judged(6n,a,u,ls)),run(c))),
    P.path(D.at(second(c,k),W.leave(D.at(W.End{},W.resume(nested(c,k,L.link(n,7n),d,b),judged(6n,a,u,ls)),run(c))),run(c))))

def right_exit(+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+y: Nat,+u: Bool,+ls: W.Locals) -> W.Flow:
  pick(u,D.pushed(Some{True{}},judged(7n,y,u,ls)),
    P.path(W.leave(D.at(W.End{},W.resume(nested(c,k,L.link(n,8n),d,b),judged(7n,y,u,ls)),run(c)))))

def name_merged(+a: Bool,+h: Bool,+c: Site,+n: List<&2,Nat>,+w: Nat,+ls: W.Locals) ->
  {pick(a,name_exit(c,n,w,True{},ls),name_exit(c,n,w,h,ls)) == name_exit(c,n,w,Bool.or(a,h),ls) : W.Flow}:
  match a:
    case True{}: {==}
    case False{}: {==}

def own_merged(+a: Bool,+h: Bool,+c: Site,+i: Nat,+d: Nat,+b: W.Locals,+w: Nat,+ls: W.Locals) ->
  {pick(a,own_exit(c,i,d,b,w,True{},ls),own_exit(c,i,d,b,w,h,ls)) == own_exit(c,i,d,b,w,Bool.or(a,h),ls) : W.Flow}:
  match a:
    case True{}: {==}
    case False{}: {==}

def left_merged(+a: Bool,+h: Bool,+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+w: Nat,+ls: W.Locals) ->
  {pick(a,left_exit(c,k,d,b,n,w,h,ls),left_exit(c,k,d,b,n,w,False{},ls)) == left_exit(c,k,d,b,n,w,Bool.pick(Bool,a,h,False{}),ls) : W.Flow}:
  match a:
    case True{}: {==}
    case False{}: {==}

def right_merged(+a: Bool,+h: Bool,+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+w: Nat,+ls: W.Locals) ->
  {pick(a,right_exit(c,k,d,b,n,w,h,ls),right_exit(c,k,d,b,n,w,False{},ls)) == right_exit(c,k,d,b,n,w,Bool.pick(Bool,a,h,False{}),ls) : W.Flow}:
  match a:
    case True{}: {==}
    case False{}: {==}

# What each block does. Every statement holds by running the code.

def enters(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals) ->
  {D.see(root,D.at(linked(c,k),D.ready(args(root,record(c),i,d,b)),run(c))) ==
   D.final(root,D.at(D.main(linked(c,k)),D.ready(bottom(root,c,i,d,b)),run(c)),run(c)) : S.Value}:
  match root:
    case True{}: P.observe(D.at(linked(c,k),D.ready(args(True{},record(c),i,d,b)),run(c)))
    case False{}: D.selected(D.at(linked(c,k),D.ready(args(False{},record(c),i,d,b)),run(c)))

def guards(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals) ->
  {P.path(D.at(D.head(D.main(linked(c,k))),D.ready(bottom(root,c,i,d,b)),run(c))) ==
   pick(Cmp.is_lt(Z.compare(i,0n)),D.ret(True{},Some{False{}},bottom(root,c,i,d,b),1n),
     pick(Cmp.is_le(Z.compare(d,64n)),D.jump(bottom(root,c,i,d,b),0n),D.ret(True{},Some{False{}},bottom(root,c,i,d,b),1n))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def loads(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals) ->
  {P.path(D.at(D.before(loading(c,k)),D.ready(bottom(root,c,i,d,b)),run(c))) ==
   D.inside(Nat.cmp(i,S.rows(xs(c))),D.ready(start(root,c,i,d,b,S.row_at(xs(c),i)))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def starts(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals) ->
  {D.at(loading(c,k),D.ready(bottom(root,c,i,d,b)),run(c)) ==
   D.at(number(c,k),D.at(D.before(loading(c,k)),D.ready(bottom(root,c,i,d,b)),run(c)),run(c)) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def numbers(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>) ->
  {P.path(D.at(D.head(number(c,k)),D.ready(start(root,c,i,d,b,n)),run(c))) ==
   pick(kind(n,13n),D.ret(True{},Some{True{}},start(root,c,i,d,b,n),1n),
     pick(Bool.not(kind(n,12n)),D.jump(start(root,c,i,d,b,n),0n),D.ret(True{},Some{True{}},start(root,c,i,d,b,n),1n))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def names(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>) ->
  {P.path(D.at(D.head(name(c,k)),D.ready(start(root,c,i,d,b,n)),run(c))) ==
   pick(Bool.not(kind(n,17n)),D.jump(start(root,c,i,d,b,n),0n),
     pick(Cmp.is_lt(Z.compare32(S.cell(n,11n),0n)),D.jump(start(root,c,i,d,b,n),0n),
       P.path(D.at(judged_name(c,k),W.resume(typing(c,L.link(n,10n),b),start(root,c,i,d,b,n)),run(c))))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def splits(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+w: Nat) ->
  {D.at(judged_name(c,k),returned(Some{w},start(root,c,i,d,b,n)),run(c)) ==
   D.at(W.Block{tests(c,k),W.End{}},D.at(upto(judged_name(c,k)),returned(Some{w},start(root,c,i,d,b,n)),run(c)),run(c)) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def judges(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+w: Nat) ->
  {P.path(D.at(upto(judged_name(c,k)),returned(Some{w},start(root,c,i,d,b,n)),run(c))) ==
   pick(Nat.is_eq(w,10n),name_exit(c,n,w,True{},start(root,c,i,d,b,n)),name_exit(c,n,w,Nat.is_eq(w,11n),start(root,c,i,d,b,n))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def declared(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat) ->
  {P.path(D.at(tests(c,k),D.ready(over(Named{w},c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   look(Cmp.is_ge(Z.compare(S.cell(s,2n),0n)),Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n),
     Nat.is_eq(L.link(S.row_at(xs(c),S.cell(s,2n)),2n),10n),Cmp.is_lt(Z.compare32(S.cell(S.row_at(xs(c),S.cell(s,2n)),7n),0n)),Nat.cmp(S.cell(s,2n),S.rows(xs(c))),
     D.jump(over(Named{w},c,j,s,start(root,c,i,d,b,n)),0n),D.jump(over(Read{w},c,j,s,start(root,c,i,d,b,n)),0n),D.jump(over(Typed{w},c,j,s,start(root,c,i,d,b,n)),0n),
     follow(c,k,d,b,s,over(Typed{w},c,j,s,start(root,c,i,d,b,n)))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def lasts(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.head(last(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   pick(Bool.not(kind(n,11n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),pick(Nat.is_eq(B.masked(64n,S.cell(n,1n),64n),0n),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),
     P.path(D.at(D.store(True{},1n),W.resume(nested(c,k,L.link(n,5n),d,b),over(e,c,j,s,start(root,c,i,d,b,n))),run(c))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def branches(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.head(branch(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   pick(Bool.not(kind(n,27n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),pick(Cmp.is_lt(Z.compare32(S.cell(n,9n),0n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),
     P.path(D.at(D.after(D.head(branch(c,k))),W.resume(nested(c,k,L.link(n,8n),d,b),over(e,c,j,s,start(root,c,i,d,b,n))),run(c))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

# The second arm runs only if the first one holds.
def otherwise(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.after(D.head(branch(c,k))),D.pushed(Some{True{}},over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   P.path(D.at(D.store(True{},1n),W.leave(D.at(W.End{},W.resume(nested(c,k,L.link(n,9n),d,b),over(e,c,j,s,start(root,c,i,d,b,n))),run(c))),run(c))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def prefixes(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.head(prefix(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   pick(Bool.not(kind(n,18n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),pick(Bool.not(op(n,22n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),
     P.path(D.at(D.store(True{},1n),W.resume(nested(c,k,L.link(n,7n),d,b),over(e,c,j,s,start(root,c,i,d,b,n))),run(c))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

# Arithmetic, one part after the other.

def arrives(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.before(D.head(binary(c,k))),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   pick(Bool.not(kind(n,19n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),D.ready(over(e,c,j,s,start(root,c,i,d,b,n)))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def opens(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {D.at(D.head(binary(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c)) ==
   D.at(D.from(D.head(binary(c,k))),D.at(D.before(D.head(binary(c,k))),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c)),run(c)) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def operates(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(operators(c,k),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   pick(op(n,21n),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),pick(op(n,22n),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),
     pick(op(n,23n),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),pick(op(n,24n),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),
     pick(Bool.not(op(n,25n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),1n),D.ready(over(e,c,j,s,start(root,c,i,d,b,n)))))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def reads(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.before(operands(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   D.inside(Nat.cmp(L.link(n,7n),S.rows(xs(c))),D.inside(Nat.cmp(L.link(n,8n),S.rows(xs(c))),D.ready(both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def follows(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {D.at(operands(c,k),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c)) ==
   D.at(D.from(operands(c,k)),D.at(D.before(operands(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c)),run(c)) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def asks_own(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(own(c,k),D.ready(both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),run(c))) ==
   P.path(D.at(after(own(c,k)),W.resume(typing(c,L.link(n,10n),b),both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),run(c))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def owns(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat) ->
  {P.path(D.at(after(own(c,k)),returned(Some{w},both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),run(c))) ==
   pick(Nat.is_eq(w,10n),own_exit(c,i,d,b,w,True{},both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),own_exit(c,i,d,b,w,Nat.is_eq(w,11n),both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def asks_left(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool) ->
  {P.path(D.at(pair(c,k),D.ready(judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),run(c))) ==
   P.path(D.at(left_judged(c,k),W.resume(typing(c,link_type(c,L.link(n,7n)),b),judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),run(c))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def lefts(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool,+a: Nat) ->
  {P.path(D.at(left_judged(c,k),returned(Some{a},judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),run(c))) ==
   pick(Cmp.is_ge(Z.compare(a,2n)),left_exit(c,k,d,b,n,a,Cmp.is_le(Z.compare(a,9n)),judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),
     left_exit(c,k,d,b,n,a,False{},judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def asks_right(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool,+a: Nat,+u: Bool) ->
  {P.path(D.at(second(c,k),D.pushed(Some{True{}},judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))),run(c))) ==
   P.path(D.at(D.store(True{},1n),W.leave(D.at(right_judged(c,k),W.resume(typing(c,link_type(c,L.link(n,8n)),b),judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))),run(c))),
     run(c))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def rights(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool,+a: Nat,+u: Bool,+y: Nat) ->
  {P.path(D.at(right_judged(c,k),returned(Some{y},judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))),run(c))) ==
   pick(Cmp.is_ge(Z.compare(y,2n)),right_exit(c,k,d,b,n,y,Cmp.is_le(Z.compare(y,9n)),judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))),
     right_exit(c,k,d,b,n,y,False{},judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

def type_of(r: Maybe<&2,Nat>) -> S.Value:
  match r:
    case Some{w}: S.word(w)
    case None{}: S.Fault{}

def found_type(v: S.Value) -> Maybe<&2,Nat>:
  match v:
    case S.Good{S.Word{w}}: Some{w}
    case _: None{}

def kept_type(+v: S.Value,ok: NW.Settled(v)) -> {type_of(found_type(v)) == v : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{_}}: {==}
    case S.Good{S.Bit{_}}:
      match ok:
    case S.Good{S.Limit{_,_}}:
      match ok:
    case S.Good{S.Power{_}}:
      match ok:
    case S.Good{S.Flags{_}}:
      match ok:
    case S.Good{S.Int{_,_}}:
      match ok:
    case S.Good{S.Float{_,_}}:
      match ok:
    case S.Good{S.View{_,_,_}}:
      match ok:
    case S.Good{S.Pair{_,_}}:
      match ok:
    case S.Good{S.Buffer{_,_}}:
      match ok:
    case S.Good{S.Table{_}}:
      match ok:
    case S.Good{S.Row{_}}:
      match ok:
    case S.Good{S.PendingRow{_}}:
      match ok:
    case S.Good{S.EmptyRecord{}}:
      match ok:
    case S.Good{S.Field{_,_,_}}:
      match ok:

def returns(r: Maybe<&2,Nat>,+f: W.Flow,+ls: W.Locals,ok: Out.Returns(type_of(r),ls,W.EmptyStack{},P.path(W.resume(f,ls)))) ->
  {P.path(W.resume(f,ls)) == returned(r,ls) : W.Flow}:
  match r:
    case Some{_}: ok
    case None{}: ok

def framed(root: Bool,e: Exit,+c: Site,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {W.get(over(e,c,j,s,start(root,c,i,d,b,n)),8n) == W.Saved{} : W.Slot}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Judged{_,_}: {==}
    case True{} Named{_}: {==}
    case True{} Read{_}: {==}
    case True{} Typed{_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Judged{_,_}: {==}
    case False{} Named{_}: {==}
    case False{} Read{_}: {==}
    case False{} Typed{_}: {==}

# Rules for the selected path of a flow.
def block(+c: Site,+t: W.Code,+f: W.Flow,+g: W.Flow,ok: {P.path(f) == g : W.Flow}) ->
  {P.path(D.at(t,W.leave(f),run(c))) == P.path(D.at(t,W.leave(g),run(c))) : W.Flow}:
  +x = P.path(D.at(t,W.leave(f),run(c)))
  +y = P.path(D.at(t,W.leave(g),run(c)))
  +z = P.path(D.at(t,P.path(W.leave(g)),run(c)))
  Equal.trans(W.Flow,x,z,y,P.exec_at(t,W.leave(f),modulus(c),visits(c),P.path(W.leave(g)),P.leave(f,g,ok)),
    Equal.sym(W.Flow,y,z,P.exec_at(t,W.leave(g),modulus(c),visits(c),P.path(W.leave(g)),{==})))

def left_twice(+f: W.Flow,+h: W.Flow,+g: W.Flow,ok: {P.path(f) == P.path(h) : W.Flow},done: {P.path(W.leave(h)) == g : W.Flow}) -> {P.path(W.leave(f)) == g : W.Flow}:
  Equal.trans(W.Flow,P.path(W.leave(f)),P.path(W.leave(h)),g,D.leaves(f,h,ok),done)

def left(r: Maybe<&2,Bool>,+ls: W.Locals) -> {P.path(W.leave(D.pushed(r,ls))) == D.pushed(r,ls) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

def ended(r: Maybe<&2,Bool>,+c: Site,+ls: W.Locals) -> {P.path(W.leave(D.at(W.End{},D.pushed(r,ls),run(c)))) == D.pushed(r,ls) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

# The answer of a nested call at the end of an arm, and that of the type
# query wherever it is called.
def arm(+c: Site,+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Bool>,eq: {Out.exact(f) == D.of(r) : S.Value}) ->
  {P.path(W.leave(D.at(W.End{},W.resume(f,ls),run(c)))) == D.pushed(r,ls) : W.Flow}:
  +u = D.at(W.End{},W.resume(f,ls),run(c))
  +v = D.at(W.End{},D.pushed(r,ls),run(c))
  Equal.trans(W.Flow,P.path(W.leave(u)),P.path(W.leave(v)),D.pushed(r,ls),D.leaves(u,v,D.answers(W.End{},f,ls,r,run(c),eq)),ended(r,c,ls))

def asked_type(+c: Site,+t: W.Code,+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Nat>,eq: {Out.exact(f) == type_of(r) : S.Value}) ->
  {P.path(D.at(t,W.resume(f,ls),run(c))) == P.path(D.at(t,returned(r,ls),run(c))) : W.Flow}:
  P.exec_at(t,W.resume(f,ls),modulus(c),visits(c),returned(r,ls),
    returns(r,f,ls,%eq : Out.Returns(_,ls,W.EmptyStack{},P.path(W.resume(f,ls))) Out.resume(f,ls,W.EmptyStack{})))

# The answer of one operand of arithmetic, and of the whole expression.
def operand(r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match r:
    case None{}: None{}
    case Some{+w}: Bool.pick(Maybe<&2,Bool>,integral(w),Some{True{}},x)

def operate(r: Maybe<&2,Nat>,+whole: Maybe<&2,Bool>,+both: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match r:
    case None{}: None{}
    case Some{+w}: Bool.pick(Maybe<&2,Bool>,single(w),both,whole)

def right_locals(r: Maybe<&2,Nat>,+ls: W.Locals) -> W.Locals:
  match r:
    case None{}: ls
    case Some{+w}: judged(7n,w,integral(w),ls)

def second_locals(z: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+ls: W.Locals) -> W.Locals:
  match z:
    case Some{True{}}: right_locals(r,ls)
    case Some{False{}}: ls
    case None{}: ls

def left_locals(l: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+ls: W.Locals) -> W.Locals:
  match l:
    case None{}: ls
    case Some{+w}: second_locals(operand(Some{w},x),r,judged(6n,w,integral(w),ls))

def own_locals(t: Maybe<&2,Nat>,+l: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+ls: W.Locals) -> W.Locals:
  match t:
    case None{}: ls
    case Some{+w}: Bool.pick(W.Locals,single(w),left_locals(l,x,r,judged(5n,w,single(w),ls)),judged(5n,w,single(w),ls))

def right_flag(+q: Bool,+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+w: Nat,+y: Maybe<&2,Bool>,+ls: W.Locals,
               ran: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value}) ->
  {right_exit(c,k,d,b,n,w,q,ls) == D.pushed(Bool.pick(Maybe<&2,Bool>,q,Some{True{}},y),judged(7n,w,q,ls)) : W.Flow}:
  match q:
    case True{}: {==}
    case False{}: arm(c,nested(c,k,L.link(n,8n),d,b),judged(7n,w,False{},ls),y,ran)

def left_flag(+q: Bool,+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+w: Nat,+x: Maybe<&2,Bool>,+ls: W.Locals,
              ran: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value}) ->
  {left_exit(c,k,d,b,n,w,q,ls) == P.path(D.at(second(c,k),D.pushed(Bool.pick(Maybe<&2,Bool>,q,Some{True{}},x),judged(6n,w,q,ls)),run(c))) : W.Flow}:
  match q:
    case True{}: {==}
    case False{}:
      +a = judged(6n,w,False{},ls)
      +f = nested(c,k,L.link(n,7n),d,b)
      P.exec_at(second(c,k),W.leave(D.at(W.End{},W.resume(f,a),run(c))),modulus(c),visits(c),D.pushed(x,a),arm(c,f,a,x,ran))

# The right operand of arithmetic.
def right_side(r: Maybe<&2,Nat>,+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool,+a: Nat,+u: Bool,+y: Maybe<&2,Bool>,
               ran: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value}) ->
  {P.path(D.at(right_judged(c,k),returned(r,judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))),run(c))) ==
   D.pushed(operand(r,y),right_locals(r,judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))))) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{+t}:
      +ls = judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))
      +f = P.path(D.at(right_judged(c,k),returned(Some{t},ls),run(c)))
      +g = right_exit(c,k,d,b,n,t,integral(t),ls)
      +lo = Cmp.is_ge(Z.compare(t,2n))
      +hi = Cmp.is_le(Z.compare(t,9n))
      Equal.trans(W.Flow,f,g,D.pushed(operand(Some{t},y),right_locals(Some{t},ls)),
        Equal.trans(W.Flow,f,pick(lo,right_exit(c,k,d,b,n,t,hi,ls),right_exit(c,k,d,b,n,t,False{},ls)),g,
          rights(root,e,c,k,i,d,b,n,j,s,w,h,a,u,t),right_merged(lo,hi,c,k,d,b,n,t,ls)),
        right_flag(integral(t),c,k,d,b,n,t,y,ls,ran))

def second_side(z: Maybe<&2,Bool>,+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool,+a: Nat,+u: Bool,+r: Maybe<&2,Nat>,
                +y: Maybe<&2,Bool>,
                ask: {Out.exact(typing(c,link_type(c,L.link(n,8n)),b)) == type_of(r) : S.Value},
                ran: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value}) ->
  {P.path(D.at(second(c,k),D.pushed(z,judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))),run(c))) ==
   D.ret(True{},D.together(z,operand(r,y)),second_locals(z,r,judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))),1n) : W.Flow}:
  match z:
    case None{}: {==}
    case Some{False{}}: {==}
    case Some{True{}}:
      +ls = judged(6n,a,u,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))))
      +f = typing(c,link_type(c,L.link(n,8n)),b)
      +g = D.at(right_judged(c,k),W.resume(f,ls),run(c))
      +v = operand(r,y)
      +o = right_locals(r,ls)
      +x = P.path(D.at(second(c,k),D.pushed(Some{True{}},ls),run(c)))
      +p = P.path(D.at(D.store(True{},1n),W.leave(g),run(c)))
      +q = P.path(D.at(D.store(True{},1n),D.pushed(v,o),run(c)))
      Equal.trans(W.Flow,x,p,D.ret(True{},v,o,1n),asks_right(root,e,c,k,i,d,b,n,j,s,w,h,a,u),
        Equal.trans(W.Flow,p,q,D.ret(True{},v,o,1n),
          P.exec_at(D.store(True{},1n),W.leave(g),modulus(c),visits(c),D.pushed(v,o),
            Equal.trans(W.Flow,P.path(W.leave(g)),P.path(W.leave(D.pushed(v,o))),D.pushed(v,o),
              P.leave(g,D.pushed(v,o),Equal.trans(W.Flow,P.path(g),P.path(D.at(right_judged(c,k),returned(r,ls),run(c))),D.pushed(v,o),
                asked_type(c,right_judged(c,k),f,ls,r,ask),right_side(r,root,e,c,k,i,d,b,n,j,s,w,h,a,u,y,ran))),
              left(v,o))),
          D.stored(v,o,run(c))))

# The left operand, and the right one if it is needed.
def left_side(r: Maybe<&2,Nat>,+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool,+x: Maybe<&2,Bool>,+t: Maybe<&2,Nat>,
              +y: Maybe<&2,Bool>,
              ask: {Out.exact(typing(c,link_type(c,L.link(n,8n)),b)) == type_of(t) : S.Value},
              one: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value},
              two: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value}) ->
  {P.path(D.at(left_judged(c,k),returned(r,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),run(c))) ==
   D.ret(True{},D.together(operand(r,x),operand(t,y)),left_locals(r,x,t,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),1n) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{+a}:
      +ls = judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))
      +f = P.path(D.at(left_judged(c,k),returned(Some{a},ls),run(c)))
      +g = left_exit(c,k,d,b,n,a,integral(a),ls)
      +lo = Cmp.is_ge(Z.compare(a,2n))
      +hi = Cmp.is_le(Z.compare(a,9n))
      +z = operand(Some{a},x)
      +o = judged(6n,a,integral(a),ls)
      +m = P.path(D.at(second(c,k),D.pushed(z,o),run(c)))
      +end = D.ret(True{},D.together(z,operand(t,y)),second_locals(z,t,o),1n)
      Equal.trans(W.Flow,f,g,end,
        Equal.trans(W.Flow,f,pick(lo,left_exit(c,k,d,b,n,a,hi,ls),left_exit(c,k,d,b,n,a,False{},ls)),g,
          lefts(root,e,c,k,i,d,b,n,j,s,w,h,a),left_merged(lo,hi,c,k,d,b,n,a,ls)),
        Equal.trans(W.Flow,g,m,end,left_flag(integral(a),c,k,d,b,n,a,x,ls,one),
          second_side(z,root,e,c,k,i,d,b,n,j,s,w,h,a,integral(a),t,y,ask,two)))

def sides(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool,+r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+t: Maybe<&2,Nat>,+y: Maybe<&2,Bool>,
          first: {Out.exact(typing(c,link_type(c,L.link(n,7n)),b)) == type_of(r) : S.Value},
          last: {Out.exact(typing(c,link_type(c,L.link(n,8n)),b)) == type_of(t) : S.Value},
          one: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value},
          two: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value}) ->
  {P.path(D.at(pair(c,k),D.ready(judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),run(c))) ==
   D.ret(True{},D.together(operand(r,x),operand(t,y)),left_locals(r,x,t,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),1n) : W.Flow}:
  +ls = judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))
  +f = typing(c,link_type(c,L.link(n,7n)),b)
  +a = P.path(D.at(pair(c,k),D.ready(ls),run(c)))
  +p = P.path(D.at(left_judged(c,k),W.resume(f,ls),run(c)))
  +q = P.path(D.at(left_judged(c,k),returned(r,ls),run(c)))
  +end = D.ret(True{},D.together(operand(r,x),operand(t,y)),left_locals(r,x,t,ls),1n)
  Equal.trans(W.Flow,a,p,end,asks_left(root,e,c,k,i,d,b,n,j,s,w,h),
    Equal.trans(W.Flow,p,q,end,asked_type(c,left_judged(c,k),f,ls,r,first),left_side(r,root,e,c,k,i,d,b,n,j,s,w,h,x,t,y,last,one,two)))

# The type of the whole expression selects the integer check or both sides.
def Sides(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+t: Maybe<&2,Nat>,+y: Maybe<&2,Bool>) -> Type:
  @+w: Nat -> @+h: Bool -> {P.path(D.at(pair(c,k),D.ready(judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),run(c))) ==
   D.ret(True{},D.together(operand(r,x),operand(t,y)),left_locals(r,x,t,judged(5n,w,h,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),1n) : W.Flow}

def skipped(r: Maybe<&2,Bool>,+c: Site,+k: W.Code,+ls: W.Locals) -> {P.path(D.at(pair(c,k),D.ret(True{},r,ls,1n),run(c))) == D.ret(True{},r,ls,1n) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

def own_flag(q: Bool,+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+l: Maybe<&2,Bool>,+v: Maybe<&2,Bool>,+o: W.Locals,+f: W.Flow,
             at: {P.path(f) == own_exit(c,i,d,b,w,q,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))) : W.Flow},
             ints: {Out.exact(integers(c,i,d,b)) == D.of(l) : S.Value},
             tail: {P.path(D.at(pair(c,k),D.ready(judged(5n,w,q,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),run(c))) == D.ret(True{},v,o,1n) : W.Flow}) ->
  {P.path(D.at(pair(c,k),W.leave(f),run(c))) ==
   D.ret(True{},Bool.pick(Maybe<&2,Bool>,q,v,l),Bool.pick(W.Locals,q,o,judged(5n,w,q,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))),1n) : W.Flow}:
  match q:
    case True{}:
      +ls = judged(5n,w,True{},both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))
      Equal.trans(W.Flow,P.path(D.at(pair(c,k),W.leave(f),run(c))),P.path(D.at(pair(c,k),D.ready(ls),run(c))),D.ret(True{},v,o,1n),
        block(c,pair(c,k),f,D.jump(ls,0n),at),tail)
    case False{}:
      +ls = judged(5n,w,False{},both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))
      +g = D.at(D.store(True{},2n),W.resume(integers(c,i,d,b),ls),run(c))
      +r = D.ret(True{},l,ls,1n)
      Equal.trans(W.Flow,P.path(D.at(pair(c,k),W.leave(f),run(c))),P.path(D.at(pair(c,k),r,run(c))),r,
        P.exec_at(pair(c,k),W.leave(f),modulus(c),visits(c),r,left_twice(f,g,r,at,D.twice(integers(c,i,d,b),ls,l,run(c),ints))),
        skipped(l,c,k,ls))

def own_side(z: Maybe<&2,Nat>,+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+l: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,
             +t: Maybe<&2,Nat>,+y: Maybe<&2,Bool>,+f: W.Flow,
             at: {P.path(f) == P.path(D.at(after(own(c,k)),returned(z,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),run(c))) : W.Flow},
             ints: {Out.exact(integers(c,i,d,b)) == D.of(l) : S.Value},tail: Sides(root,e,c,k,i,d,b,n,j,s,r,x,t,y)) ->
  {P.path(D.at(pair(c,k),W.leave(f),run(c))) ==
   D.ret(True{},operate(z,l,D.together(operand(r,x),operand(t,y))),own_locals(z,r,x,t,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),1n) : W.Flow}:
  match z:
    case None{}: P.exec_at(pair(c,k),W.leave(f),modulus(c),visits(c),W.Trap{},P.leave(f,W.Trap{},at))
    case Some{+w}:
      +ls = both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))
      +g = P.path(D.at(after(own(c,k)),returned(Some{w},ls),run(c)))
      +u = Nat.is_eq(w,10n)
      +v = Nat.is_eq(w,11n)
      +h = own_exit(c,i,d,b,w,single(w),ls)
      own_flag(single(w),root,e,c,k,i,d,b,n,j,s,w,l,D.together(operand(r,x),operand(t,y)),left_locals(r,x,t,judged(5n,w,single(w),ls)),f,
        Equal.trans(W.Flow,P.path(f),g,h,at,Equal.trans(W.Flow,g,pick(u,own_exit(c,i,d,b,w,True{},ls),own_exit(c,i,d,b,w,v,ls)),h,
          owns(root,e,c,k,i,d,b,n,j,s,w),own_merged(u,v,c,i,d,b,w,ls))),
        ints,tail(w,single(w)))

def computed(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+z: Maybe<&2,Nat>,+l: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,
             +t: Maybe<&2,Nat>,+y: Maybe<&2,Bool>,
             ask: {Out.exact(typing(c,L.link(n,10n),b)) == type_of(z) : S.Value},
             ints: {Out.exact(integers(c,i,d,b)) == D.of(l) : S.Value},tail: Sides(root,e,c,k,i,d,b,n,j,s,r,x,t,y)) ->
  {P.path(D.at(D.from(operands(c,k)),D.ready(both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),run(c))) ==
   D.ret(True{},operate(z,l,D.together(operand(r,x),operand(t,y))),own_locals(z,r,x,t,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),1n) : W.Flow}:
  +ls = both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))
  +f = D.at(own(c,k),D.ready(ls),run(c))
  +g = typing(c,L.link(n,10n),b)
  own_side(z,root,e,c,k,i,d,b,n,j,s,l,r,x,t,y,f,
    Equal.trans(W.Flow,P.path(f),P.path(D.at(after(own(c,k)),W.resume(g,ls),run(c))),P.path(D.at(after(own(c,k)),returned(z,ls),run(c))),
      asks_own(root,e,c,k,i,d,b,n,j,s),asked_type(c,after(own(c,k)),g,ls,z,ask)),ints,tail)

# A row that must exist, and the operators of arithmetic.
def ranged(q: Cmp,+r: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match q:
    case LT{}: r
    case EQ{}: None{}
    case GT{}: None{}

def any(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool) -> Bool:
  Bool.or(Bool.or(Bool.or(Bool.or(a,b),c),d),e)

def numeric_op(+n: List<&2,Nat>) -> Bool:
  any(op(n,21n),op(n,22n),op(n,23n),op(n,24n),op(n,25n))

def some_operator(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+ls: W.Locals) ->
  {pick(a,D.jump(ls,0n),pick(b,D.jump(ls,0n),pick(c,D.jump(ls,0n),pick(d,D.jump(ls,0n),pick(Bool.not(e),D.jump(ls,1n),D.ready(ls)))))) ==
   pick(any(a,b,c,d,e),pick(any(a,b,c,d,False{}),D.jump(ls,0n),D.ready(ls)),D.jump(ls,1n)) : W.Flow}:
  match a b c d e:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{}: {==}

# Leaving the block of the operators, the operands follow or the whole
# part is skipped.
def after_operators(a: Bool,f: Bool,+c: Site,+k: W.Code,+ls: W.Locals) ->
  {P.path(D.at(operands(c,k),W.leave(pick(a,pick(f,D.jump(ls,0n),D.ready(ls)),D.jump(ls,1n))),run(c))) ==
   pick(a,P.path(D.at(operands(c,k),D.ready(ls),run(c))),D.jump(ls,0n)) : W.Flow}:
  match a f:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def placed(p: Cmp,q: Cmp,+c: Site,+k: W.Code,+ls: W.Locals,+o: W.Locals,+r: Maybe<&2,Bool>,
           ok: {P.path(D.at(D.from(operands(c,k)),D.ready(ls),run(c))) == D.ret(True{},r,o,1n) : W.Flow}) ->
  {P.path(D.at(D.from(operands(c,k)),D.inside(p,D.inside(q,D.ready(ls))),run(c))) == D.ret(True{},ranged(p,ranged(q,r)),o,1n) : W.Flow}:
  match p q:
    case LT{} LT{}: ok
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def total(+c: Site,+n: List<&2,Nat>,+r: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  ranged(Nat.cmp(L.link(n,7n),S.rows(xs(c))),ranged(Nat.cmp(L.link(n,8n),S.rows(xs(c))),r))

def operated(a: Bool,+t: Maybe<&2,Bool>,+o: W.Locals,+f: W.Flow,+ls: W.Locals,ok: {f == D.ret(True{},t,o,1n) : W.Flow}) ->
  {pick(a,f,D.jump(ls,0n)) == pick(a,D.ret(True{},t,o,1n),D.jump(ls,0n)) : W.Flow}:
  match a:
    case True{}: ok
    case False{}: {==}

def entered(q: Bool,+a: Bool,+c: Site,+k: W.Code,+ls: W.Locals,+t: Maybe<&2,Bool>,+o: W.Locals,
            ok: {P.path(D.at(D.from(D.head(binary(c,k))),D.ready(ls),run(c))) == pick(a,D.ret(True{},t,o,1n),D.jump(ls,0n)) : W.Flow}) ->
  {P.path(D.at(D.from(D.head(binary(c,k))),pick(Bool.not(q),D.jump(ls,0n),D.ready(ls)),run(c))) == pick(Bool.and(q,a),D.ret(True{},t,o,1n),D.jump(ls,0n)) : W.Flow}:
  match q:
    case True{}: ok
    case False{}: {==}

def operands_path(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+t: Maybe<&2,Bool>,+o: W.Locals,
                  ok: {P.path(D.at(D.from(operands(c,k)),D.ready(both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),run(c))) == D.ret(True{},t,o,1n) : W.Flow}) ->
  {P.path(D.at(operands(c,k),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) == D.ret(True{},total(c,n,t),o,1n) : W.Flow}:
  +ls = over(e,c,j,s,start(root,c,i,d,b,n))
  +m = run(c)
  +g = D.at(D.before(operands(c,k)),D.ready(ls),m)
  +in = D.inside(Nat.cmp(L.link(n,7n),S.rows(xs(c))),D.inside(Nat.cmp(L.link(n,8n),S.rows(xs(c))),D.ready(both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))))
  +end = D.ret(True{},total(c,n,t),o,1n)
  %Equal.sym(W.Flow,D.at(operands(c,k),D.ready(ls),m),D.at(D.from(operands(c,k)),g,m),follows(root,e,c,k,i,d,b,n,j,s)) : {P.path(_) == end : W.Flow}
  Equal.trans(W.Flow,P.path(D.at(D.from(operands(c,k)),g,m)),P.path(D.at(D.from(operands(c,k)),in,m)),end,
    P.exec_at(D.from(operands(c,k)),g,modulus(c),visits(c),in,reads(root,e,c,k,i,d,b,n,j,s)),
    placed(Nat.cmp(L.link(n,7n),S.rows(xs(c))),Nat.cmp(L.link(n,8n),S.rows(xs(c))),c,k,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))),o,t,ok))

def arithmetic_path(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+t: Maybe<&2,Bool>,+o: W.Locals,
                    ok: {P.path(D.at(D.from(operands(c,k)),D.ready(both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n)))),run(c))) == D.ret(True{},t,o,1n) : W.Flow}) ->
  {P.path(D.at(D.head(binary(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) == pick(Bool.and(kind(n,19n),numeric_op(n)),D.ret(True{},total(c,n,t),o,1n),
    D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n)) : W.Flow}:
  +ls = over(e,c,j,s,start(root,c,i,d,b,n))
  +m = run(c)
  +g = D.at(D.before(D.head(binary(c,k))),D.ready(ls),m)
  +h = pick(Bool.not(kind(n,19n)),D.jump(ls,0n),D.ready(ls))
  +a = numeric_op(n)
  +f = any(op(n,21n),op(n,22n),op(n,23n),op(n,24n),False{})
  +ops = D.at(operators(c,k),D.ready(ls),m)
  +sel = pick(a,pick(f,D.jump(ls,0n),D.ready(ls)),D.jump(ls,1n))
  +raw = pick(op(n,21n),D.jump(ls,0n),pick(op(n,22n),D.jump(ls,0n),pick(op(n,23n),D.jump(ls,0n),pick(op(n,24n),D.jump(ls,0n),pick(Bool.not(op(n,25n)),D.jump(ls,1n),D.ready(ls))))))
  +rest = D.at(operands(c,k),D.ready(ls),m)
  +t2 = total(c,n,t)
  %Equal.sym(W.Flow,D.at(D.head(binary(c,k)),D.ready(ls),m),D.at(D.from(D.head(binary(c,k))),g,m),opens(root,e,c,k,i,d,b,n,j,s)) :
    {P.path(_) == pick(Bool.and(kind(n,19n),a),D.ret(True{},t2,o,1n),D.jump(ls,0n)) : W.Flow}
  Equal.trans(W.Flow,P.path(D.at(D.from(D.head(binary(c,k))),g,m)),P.path(D.at(D.from(D.head(binary(c,k))),h,m)),pick(Bool.and(kind(n,19n),a),D.ret(True{},t2,o,1n),D.jump(ls,0n)),
    P.exec_at(D.from(D.head(binary(c,k))),g,modulus(c),visits(c),h,arrives(root,e,c,k,i,d,b,n,j,s)),
    entered(kind(n,19n),a,c,k,ls,t2,o,
      Equal.trans(W.Flow,P.path(D.at(operands(c,k),W.leave(ops),m)),P.path(D.at(operands(c,k),W.leave(sel),m)),pick(a,D.ret(True{},t2,o,1n),D.jump(ls,0n)),
        block(c,operands(c,k),ops,sel,Equal.trans(W.Flow,P.path(ops),raw,sel,operates(root,e,c,k,i,d,b,n,j,s),some_operator(op(n,21n),op(n,22n),op(n,23n),op(n,24n),op(n,25n),ls))),
        Equal.trans(W.Flow,P.path(D.at(operands(c,k),W.leave(sel),m)),pick(a,P.path(rest),D.jump(ls,0n)),pick(a,D.ret(True{},t2,o,1n),D.jump(ls,0n)),
          after_operators(a,f,c,k,ls),operated(a,t2,o,P.path(rest),ls,operands_path(root,e,c,k,i,d,b,n,j,s,t,o,ok))))))

# Every local but the saved pointer may have changed by then.
def kept_right(r: Maybe<&2,Nat>,+ls: W.Locals,frame: {W.get(ls,8n) == W.Saved{} : W.Slot}) -> {W.get(right_locals(r,ls),8n) == W.Saved{} : W.Slot}:
  match r:
    case None{}: frame
    case Some{_}: frame

def kept_second(z: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+ls: W.Locals,frame: {W.get(ls,8n) == W.Saved{} : W.Slot}) -> {W.get(second_locals(z,r,ls),8n) == W.Saved{} : W.Slot}:
  match z:
    case None{}: frame
    case Some{False{}}: frame
    case Some{True{}}: kept_right(r,ls,frame)

def kept_left(l: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+ls: W.Locals,frame: {W.get(ls,8n) == W.Saved{} : W.Slot}) -> {W.get(left_locals(l,x,r,ls),8n) == W.Saved{} : W.Slot}:
  match l:
    case None{}: frame
    case Some{+w}: kept_second(operand(Some{w},x),r,judged(6n,w,integral(w),ls),frame)

def kept_flag(q: Bool,+w: Nat,+l: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+ls: W.Locals,frame: {W.get(ls,8n) == W.Saved{} : W.Slot}) ->
  {W.get(Bool.pick(W.Locals,q,left_locals(l,x,r,judged(5n,w,q,ls)),judged(5n,w,q,ls)),8n) == W.Saved{} : W.Slot}:
  match q:
    case True{}: kept_left(l,x,r,judged(5n,w,True{},ls),frame)
    case False{}: frame

def kept_own(t: Maybe<&2,Nat>,+l: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+ls: W.Locals,frame: {W.get(ls,8n) == W.Saved{} : W.Slot}) -> {W.get(own_locals(t,l,x,r,ls),8n) == W.Saved{} : W.Slot}:
  match t:
    case None{}: frame
    case Some{+w}: kept_flag(single(w),w,l,x,r,ls,frame)

# The answers that one call uses: those of the type query for the row and
# its operands, those of its nested calls and that of the integer check.
type Facts is Data:
  Known{own: Maybe<&2,Nat>, first: Maybe<&2,Nat>, second: Maybe<&2,Nat>, last: Maybe<&2,Bool>, right: Maybe<&2,Bool>, third: Maybe<&2,Bool>, left: Maybe<&2,Bool>, value: Maybe<&2,Bool>, whole: Maybe<&2,Bool>}

def arithmetic(+c: Site,+n: List<&2,Nat>,u: Facts) -> Maybe<&2,Bool>:
  match u:
    case Known{z,r,t,v5,y,v9,x,v,l}:
      Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,19n),numeric_op(n)),total(c,n,operate(z,l,D.together(operand(r,x),operand(t,y)))),Some{False{}})

def negated(+c: Site,+n: List<&2,Nat>,+u: Facts) -> Maybe<&2,Bool>:
  match u:
    case Known{z,r,t,v5,y,v9,+x,v,l}: Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,18n),op(n,22n)),x,arithmetic(c,n,u))

def chosen(+c: Site,+n: List<&2,Nat>,+u: Facts) -> Maybe<&2,Bool>:
  match u:
    case Known{z,r,t,v5,+y,+v9,x,v,l}: Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,27n),Cmp.is_ge(Z.compare32(S.cell(n,9n),0n))),D.together(y,v9),negated(c,n,u))

def nameless(+c: Site,+n: List<&2,Nat>,+u: Facts) -> Maybe<&2,Bool>:
  match u:
    case Known{z,r,t,+v5,y,v9,x,v,l}: Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,11n),Bool.not(Nat.is_eq(B.masked(64n,S.cell(n,1n),64n),0n))),v5,chosen(c,n,u))

# What the calls of one level answer in the emitted code.
def Holds(+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,u: Facts) -> Type:
  match u:
    case Known{z,r,t,v5,y,v9,x,v,l}:
      {Out.exact(typing(c,L.link(n,10n),b)) == type_of(z) : S.Value} & {Out.exact(typing(c,link_type(c,L.link(n,7n)),b)) == type_of(r) : S.Value} &
      {Out.exact(typing(c,link_type(c,L.link(n,8n)),b)) == type_of(t) : S.Value} & {Out.exact(nested(c,k,L.link(n,5n),d,b)) == D.of(v5) : S.Value} &
      {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value} & {Out.exact(nested(c,k,L.link(n,9n),d,b)) == D.of(v9) : S.Value} &
      {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value} &
      {Out.exact(nested(c,k,aim(c,S.row_at(ys(c),L.link(n,11n))),d,b)) == D.of(v) : S.Value} & {Out.exact(integers(c,i,d,b)) == D.of(l) : S.Value}

# A part of the body that answers, or leaves the rest to do.
def answered(q: Bool,+root: Bool,+t: W.Code,+r: Maybe<&2,Bool>,+v: Maybe<&2,Bool>,+o: W.Locals,+c: Site,+ls: W.Locals,frame: {W.get(o,8n) == W.Saved{} : W.Slot},
             tail: {D.ends(root,t,D.jump(ls,0n),run(c)) == D.of(v) : S.Value}) ->
  {D.ends(root,t,pick(q,D.ret(True{},r,o,1n),D.jump(ls,0n)),run(c)) == D.of(Bool.pick(Maybe<&2,Bool>,q,r,v)) : S.Value}:
  match q:
    case True{}: D.recorded(root,t,r,o,run(c),frame)
    case False{}: tail

def two_tests(a: Bool,b: Bool,+one: W.Flow,+two: W.Flow) -> {pick(Bool.not(a),two,pick(Bool.not(b),two,one)) == pick(Bool.and(a,b),one,two) : W.Flow}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def masked_test(a: Bool,q: Cmp,+one: W.Flow,+two: W.Flow) -> {pick(Bool.not(a),two,pick(Cmp.is_eq(q),two,one)) == pick(Bool.and(a,Bool.not(Cmp.is_eq(q))),one,two) : W.Flow}:
  match a q:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} _: {==}

def linked_test(a: Bool,q: Cmp,+one: W.Flow,+two: W.Flow) -> {pick(Bool.not(a),two,pick(Cmp.is_lt(q),two,one)) == pick(Bool.and(a,Cmp.is_ge(q)),one,two) : W.Flow}:
  match a q:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} _: {==}

def step(+root: Bool,+t: W.Code,+f: W.Flow,+q: Bool,+r: Maybe<&2,Bool>,+v: Maybe<&2,Bool>,+o: W.Locals,+c: Site,+ls: W.Locals,+frame: {W.get(o,8n) == W.Saved{} : W.Slot},
         at: {P.path(f) == pick(q,D.ret(True{},r,o,1n),D.jump(ls,0n)) : W.Flow},tail: {D.ends(root,t,D.jump(ls,0n),run(c)) == D.of(v) : S.Value}) ->
  {D.ends(root,t,f,run(c)) == D.of(Bool.pick(Maybe<&2,Bool>,q,r,v)) : S.Value}:
  +g = pick(q,D.ret(True{},r,o,1n),D.jump(ls,0n))
  Equal.trans(S.Value,D.ends(root,t,f,run(c)),D.ends(root,t,g,run(c)),D.of(Bool.pick(Maybe<&2,Bool>,q,r,v)),D.moved(root,t,f,g,run(c),at),
    answered(q,root,t,r,v,o,c,ls,frame,tail))

def behind_binary(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+z: Maybe<&2,Nat>,+l: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,
                  +t: Maybe<&2,Nat>,+y: Maybe<&2,Bool>,
                  ask: {Out.exact(typing(c,L.link(n,10n),b)) == type_of(z) : S.Value},
                  +first: {Out.exact(typing(c,link_type(c,L.link(n,7n)),b)) == type_of(r) : S.Value},
                  +last: {Out.exact(typing(c,link_type(c,L.link(n,8n)),b)) == type_of(t) : S.Value},
                  +one: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value},
                  +two: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value},
                  ints: {Out.exact(integers(c,i,d,b)) == D.of(l) : S.Value}) ->
  {D.ends(root,binary(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) ==
   D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,19n),numeric_op(n)),total(c,n,operate(z,l,D.together(operand(r,x),operand(t,y)))),Some{False{}})) : S.Value}:
  +ls = over(e,c,j,s,start(root,c,i,d,b,n))
  +v = operate(z,l,D.together(operand(r,x),operand(t,y)))
  +o = own_locals(z,r,x,t,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))))
  step(root,finish(c,k),D.at(D.head(binary(c,k)),D.ready(ls),run(c)),Bool.and(kind(n,19n),numeric_op(n)),total(c,n,v),Some{False{}},o,c,ls,
    kept_own(z,r,x,t,both_typed(c,n,over(e,c,j,s,start(root,c,i,d,b,n))),framed(root,e,c,i,d,b,n,j,s)),
    arithmetic_path(root,e,c,k,i,d,b,n,j,s,v,o,computed(root,e,c,k,i,d,b,n,j,s,z,l,r,x,t,y,ask,ints,+w => +h => sides(root,e,c,k,i,d,b,n,j,s,w,h,r,x,t,y,first,last,one,two))),
    D.closed(root,False{},ls,run(c),framed(root,e,c,i,d,b,n,j,s)))

def behind_prefix(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+x: Maybe<&2,Bool>,+v: Maybe<&2,Bool>,
                  one: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value},
                  tail: {D.ends(root,binary(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(v) : S.Value}) ->
  {D.ends(root,prefix(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,18n),op(n,22n)),x,v)) : S.Value}:
  +ls = over(e,c,j,s,start(root,c,i,d,b,n))
  +f = D.at(D.head(prefix(c,k)),D.ready(ls),run(c))
  +g = nested(c,k,L.link(n,7n),d,b)
  +o = D.ret(True{},x,ls,1n)
  +u = pick(Bool.not(kind(n,18n)),D.jump(ls,0n),pick(Bool.not(op(n,22n)),D.jump(ls,0n),o))
  step(root,binary(c,k),f,Bool.and(kind(n,18n),op(n,22n)),x,v,ls,c,ls,framed(root,e,c,i,d,b,n,j,s),
    Equal.trans(W.Flow,P.path(f),u,pick(Bool.and(kind(n,18n),op(n,22n)),o,D.jump(ls,0n)),
      %D.once(g,ls,x,run(c),one) : {P.path(f) == pick(Bool.not(kind(n,18n)),D.jump(ls,0n),pick(Bool.not(op(n,22n)),D.jump(ls,0n),_)) : W.Flow}
      prefixes(root,e,c,k,i,d,b,n,j,s),
      two_tests(kind(n,18n),op(n,22n),o,D.jump(ls,0n))),tail)

def both_arms(x: Maybe<&2,Bool>,+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+y: Maybe<&2,Bool>,
              right: {Out.exact(nested(c,k,L.link(n,9n),d,b)) == D.of(y) : S.Value}) ->
  {P.path(D.at(D.after(D.head(branch(c,k))),D.pushed(x,over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) == D.ret(True{},D.together(x,y),over(e,c,j,s,start(root,c,i,d,b,n)),1n) : W.Flow}:
  match x:
    case None{}: {==}
    case Some{False{}}: {==}
    case Some{True{}}:
      +ls = over(e,c,j,s,start(root,c,i,d,b,n))
      +f = nested(c,k,L.link(n,9n),d,b)
      +g = W.leave(D.at(W.End{},W.resume(f,ls),run(c)))
      +u = P.path(D.at(D.after(D.head(branch(c,k))),D.pushed(Some{True{}},ls),run(c)))
      +v = P.path(D.at(D.store(True{},1n),g,run(c)))
      +t = P.path(D.at(D.store(True{},1n),D.pushed(y,ls),run(c)))
      Equal.trans(W.Flow,u,v,D.ret(True{},y,ls,1n),otherwise(root,e,c,k,i,d,b,n,j,s),
        Equal.trans(W.Flow,v,t,D.ret(True{},y,ls,1n),
          P.exec_at(D.store(True{},1n),g,modulus(c),visits(c),D.pushed(y,ls),arm(c,f,ls,y,right)),D.stored(y,ls,run(c))))

def behind_branch(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+v: Maybe<&2,Bool>,
                  one: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(x) : S.Value},two: {Out.exact(nested(c,k,L.link(n,9n),d,b)) == D.of(y) : S.Value},
                  tail: {D.ends(root,prefix(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(v) : S.Value}) ->
  {D.ends(root,branch(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,27n),Cmp.is_ge(Z.compare32(S.cell(n,9n),0n))),D.together(x,y),v)) : S.Value}:
  +ls = over(e,c,j,s,start(root,c,i,d,b,n))
  +f = D.at(D.head(branch(c,k)),D.ready(ls),run(c))
  +g = nested(c,k,L.link(n,8n),d,b)
  +a = D.after(D.head(branch(c,k)))
  +o = D.ret(True{},D.together(x,y),ls,1n)
  +q = Z.compare32(S.cell(n,9n),0n)
  +u = pick(Bool.not(kind(n,27n)),D.jump(ls,0n),pick(Cmp.is_lt(q),D.jump(ls,0n),o))
  joined = Equal.trans(W.Flow,P.path(D.at(a,W.resume(g,ls),run(c))),P.path(D.at(a,D.pushed(x,ls),run(c))),o,D.answers(a,g,ls,x,run(c),one),both_arms(x,root,e,c,k,i,d,b,n,j,s,y,two))
  step(root,prefix(c,k),f,Bool.and(kind(n,27n),Cmp.is_ge(q)),D.together(x,y),v,ls,c,ls,framed(root,e,c,i,d,b,n,j,s),
    Equal.trans(W.Flow,P.path(f),u,pick(Bool.and(kind(n,27n),Cmp.is_ge(q)),o,D.jump(ls,0n)),
      %joined : {P.path(f) == pick(Bool.not(kind(n,27n)),D.jump(ls,0n),pick(Cmp.is_lt(q),D.jump(ls,0n),_)) : W.Flow}
      branches(root,e,c,k,i,d,b,n,j,s),
      linked_test(kind(n,27n),q,o,D.jump(ls,0n))),tail)

def behind_last(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+x: Maybe<&2,Bool>,+v: Maybe<&2,Bool>,
                one: {Out.exact(nested(c,k,L.link(n,5n),d,b)) == D.of(x) : S.Value},
                tail: {D.ends(root,branch(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(v) : S.Value}) ->
  {D.ends(root,last(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,11n),Bool.not(Nat.is_eq(B.masked(64n,S.cell(n,1n),64n),0n))),x,v)) : S.Value}:
  +ls = over(e,c,j,s,start(root,c,i,d,b,n))
  +f = D.at(D.head(last(c,k)),D.ready(ls),run(c))
  +g = nested(c,k,L.link(n,5n),d,b)
  +o = D.ret(True{},x,ls,1n)
  +q = Nat.cmp(B.masked(64n,S.cell(n,1n),64n),0n)
  +u = pick(Bool.not(kind(n,11n)),D.jump(ls,0n),pick(Cmp.is_eq(q),D.jump(ls,0n),o))
  step(root,branch(c,k),f,Bool.and(kind(n,11n),Bool.not(Cmp.is_eq(q))),x,v,ls,c,ls,framed(root,e,c,i,d,b,n,j,s),
    Equal.trans(W.Flow,P.path(f),u,pick(Bool.and(kind(n,11n),Bool.not(Cmp.is_eq(q))),o,D.jump(ls,0n)),
      %D.once(g,ls,x,run(c),one) : {P.path(f) == pick(Bool.not(kind(n,11n)),D.jump(ls,0n),pick(Cmp.is_eq(q),D.jump(ls,0n),_)) : W.Flow}
      lasts(root,e,c,k,i,d,b,n,j,s),
      masked_test(kind(n,11n),q,o,D.jump(ls,0n))),tail)

def joined(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+z: Maybe<&2,Nat>,+r: Maybe<&2,Nat>,+t: Maybe<&2,Nat>,+v5: Maybe<&2,Bool>,
           +y: Maybe<&2,Bool>,+v9: Maybe<&2,Bool>,+x: Maybe<&2,Bool>,+l: Maybe<&2,Bool>,
           +own: {Out.exact(typing(c,L.link(n,10n),b)) == type_of(z) : S.Value},+first: {Out.exact(typing(c,link_type(c,L.link(n,7n)),b)) == type_of(r) : S.Value},
           +second: {Out.exact(typing(c,link_type(c,L.link(n,8n)),b)) == type_of(t) : S.Value},h5: {Out.exact(nested(c,k,L.link(n,5n),d,b)) == D.of(v5) : S.Value},
           +h8: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value},h9: {Out.exact(nested(c,k,L.link(n,9n),d,b)) == D.of(v9) : S.Value},
           +h7: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value},hl: {Out.exact(integers(c,i,d,b)) == D.of(l) : S.Value}) ->
  {D.ends(root,last(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(nameless(c,n,Known{z,r,t,v5,y,v9,x,None{},l})) : S.Value}:
  +a = Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,19n),numeric_op(n)),total(c,n,operate(z,l,D.together(operand(r,x),operand(t,y)))),Some{False{}})
  +p = Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,18n),op(n,22n)),x,a)
  +q = Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,27n),Cmp.is_ge(Z.compare32(S.cell(n,9n),0n))),D.together(y,v9),p)
  behind_last(root,e,c,k,i,d,b,n,j,s,v5,q,h5,behind_branch(root,e,c,k,i,d,b,n,j,s,y,v9,p,h8,h9,behind_prefix(root,e,c,k,i,d,b,n,j,s,x,a,h7,
    behind_binary(root,e,c,k,i,d,b,n,j,s,z,l,r,x,t,y,own,first,second,h7,h8,hl))))

# What follows a name that is no literal, after any of the exits.
def continues(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,u: Facts,
              holds: Holds(c,k,i,d,b,n,u)) -> {D.ends(root,last(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(nameless(c,n,u)) : S.Value}:
  match u:
    case Known{+z,+r,+t,+v5,+y,+v9,+x,+v,+l}:
      match holds:
        case (own,first,second,h5,h8,h9,h7,hv,hl): joined(root,e,c,k,i,d,b,n,j,s,z,r,t,v5,y,v9,x,l,own,first,second,h5,h8,h9,h7,hl)

# A literal behind a name, from the row of its symbol and its declaration.
def declared_value(+c: Site,+s: List<&2,Nat>,+v: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  +row = S.row_at(xs(c),S.cell(s,2n))
  Bool.pick(Maybe<&2,Bool>,Cmp.is_ge(Z.compare(S.cell(s,2n),0n)),Bool.pick(Maybe<&2,Bool>,Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n),
    ranged(Nat.cmp(S.cell(s,2n),S.rows(xs(c))),Bool.pick(Maybe<&2,Bool>,Nat.is_eq(L.link(row,2n),10n),Bool.pick(Maybe<&2,Bool>,Cmp.is_lt(Z.compare32(S.cell(row,7n),0n)),v,rest),rest)),rest),rest)

def symbol_of(+c: Site,+n: List<&2,Nat>) -> List<&2,Nat>:
  S.row_at(ys(c),L.link(n,11n))

def by_type(z: Maybe<&2,Nat>,+c: Site,+n: List<&2,Nat>,+v: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match z:
    case None{}: None{}
    case Some{+w}: Bool.pick(Maybe<&2,Bool>,single(w),ranged(Nat.cmp(L.link(n,11n),S.rows(ys(c))),declared_value(c,symbol_of(c,n),v,rest)),rest)

def by_name(+c: Site,+n: List<&2,Nat>,+u: Facts) -> Maybe<&2,Bool>:
  match u:
    case Known{+z,r,t,v5,y,v9,x,+v,l}:
      Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,17n),Cmp.is_ge(Z.compare32(S.cell(n,11n),0n))),by_type(z,c,n,v,nameless(c,n,u)),nameless(c,n,u))

def at_node(+c: Site,+n: List<&2,Nat>,+u: Facts) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,kind(n,13n),Some{True{}},Bool.pick(Maybe<&2,Bool>,kind(n,12n),Some{True{}},by_name(c,n,u)))

def at_call(+c: Site,+i: Nat,+d: Nat,+u: Facts) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,Cmp.is_lt(Z.compare(i,0n)),Some{False{}},Bool.pick(Maybe<&2,Bool>,Cmp.is_le(Z.compare(d,64n)),
    ranged(Nat.cmp(i,S.rows(xs(c))),at_node(c,S.row_at(xs(c),i),u)),Some{False{}}))

# The code continues with the same tests after every exit of a name.
def Continues(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+rest: Maybe<&2,Bool>) -> Type:
  @+e: Exit -> {D.ends(root,last(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(rest) : S.Value}

def finished(+root: Bool,+t: W.Code,r: Maybe<&2,Bool>,+ls: W.Locals,+c: Site,frame: {W.get(ls,8n) == W.Saved{} : W.Slot}) ->
  {D.ends(root,t,W.leave(D.ret(True{},r,ls,2n)),run(c)) == D.of(r) : S.Value}:
  match r:
    case Some{+v}: D.recorded(root,t,Some{v},ls,run(c),frame)
    case None{}: D.fails(root,t,run(c))

def looked(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,a: Bool,f: Bool,q: Cmp,v: Bool,u: Bool,+z: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>,
           tail: Continues(root,c,k,i,d,b,n,j,s,rest)) ->
  {D.ends(root,last(c,k),W.leave(look(a,f,v,u,q,D.jump(over(Named{w},c,j,s,start(root,c,i,d,b,n)),0n),D.jump(over(Read{w},c,j,s,start(root,c,i,d,b,n)),0n),D.jump(over(Typed{w},c,j,s,start(root,c,i,d,b,n)),0n),
     D.ret(True{},z,seen(c,over(Typed{w},c,j,s,start(root,c,i,d,b,n))),2n))),run(c)) ==
   D.of(Bool.pick(Maybe<&2,Bool>,a,Bool.pick(Maybe<&2,Bool>,f,ranged(q,Bool.pick(Maybe<&2,Bool>,v,Bool.pick(Maybe<&2,Bool>,u,z,rest),rest)),rest),rest)) : S.Value}:
  match a f q v u:
    case False{} _ _ _ _: tail(Named{w})
    case True{} False{} _ _ _: tail(Named{w})
    case True{} True{} EQ{} _ _: D.fails(root,last(c,k),run(c))
    case True{} True{} GT{} _ _: D.fails(root,last(c,k),run(c))
    case True{} True{} LT{} False{} _: tail(Read{w})
    case True{} True{} LT{} True{} False{}: tail(Typed{w})
    case True{} True{} LT{} True{} True{}: finished(root,last(c,k),z,seen(c,over(Typed{w},c,j,s,start(root,c,i,d,b,n))),c,framed(root,Typed{w},c,i,d,b,n,j,s))

def stored_twice(r: Maybe<&2,Bool>,+c: Site,+ls: W.Locals) -> {P.path(D.at(D.store(True{},2n),D.pushed(r,ls),run(c))) == D.ret(True{},r,ls,2n) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

def followed(+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+s: List<&2,Nat>,+ls: W.Locals,+z: Maybe<&2,Bool>,ran: {Out.exact(nested(c,k,aim(c,s),d,b)) == D.of(z) : S.Value}) ->
  {follow(c,k,d,b,s,ls) == D.ret(True{},z,seen(c,ls),2n) : W.Flow}:
  +f = nested(c,k,aim(c,s),d,b)
  Equal.trans(W.Flow,follow(c,k,d,b,s,ls),P.path(D.at(D.store(True{},2n),D.pushed(z,seen(c,ls)),run(c))),D.ret(True{},z,seen(c,ls),2n),
    D.answers(D.store(True{},2n),f,seen(c,ls),z,run(c),ran),stored_twice(z,c,seen(c,ls)))

def tested(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+z: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>,
           ran: {Out.exact(nested(c,k,aim(c,s),d,b)) == D.of(z) : S.Value},tail: Continues(root,c,k,i,d,b,n,j,s,rest)) ->
  {D.ends(root,last(c,k),D.at(W.Block{tests(c,k),W.End{}},D.ready(over(Named{w},c,j,s,start(root,c,i,d,b,n))),run(c)),run(c)) == D.of(declared_value(c,s,z,rest)) : S.Value}:
  +m = run(c)
  +t = S.cell(s,2n)
  +row = S.row_at(xs(c),t)
  +q = Nat.cmp(t,S.rows(xs(c)))
  +a = Cmp.is_ge(Z.compare(t,0n))
  +l = Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n)
  +v = Nat.is_eq(L.link(row,2n),10n)
  +u = Cmp.is_lt(Z.compare32(S.cell(row,7n),0n))
  +at = over(Named{w},c,j,s,start(root,c,i,d,b,n))
  +ls = over(Typed{w},c,j,s,start(root,c,i,d,b,n))
  +o1 = D.jump(at,0n)
  +o2 = D.jump(over(Read{w},c,j,s,start(root,c,i,d,b,n)),0n)
  +o3 = D.jump(ls,0n)
  +open = D.at(tests(c,k),D.ready(at),m)
  +path = look(a,l,v,u,q,o1,o2,o3,D.ret(True{},z,seen(c,ls),2n))
  +want = D.of(declared_value(c,s,z,rest))
  %Equal.sym(W.Flow,D.at(W.Block{tests(c,k),W.End{}},D.ready(at),m),W.leave(open),P.end_limit(W.leave(open),modulus(c),W.scratch(),visits(c))) :
    {D.ends(root,last(c,k),_,m) == want : S.Value}
  Equal.trans(S.Value,D.ends(root,last(c,k),W.leave(open),m),D.ends(root,last(c,k),W.leave(path),m),want,
    D.move(root,last(c,k),W.leave(open),W.leave(path),m,P.leave(open,path,
      %followed(c,k,d,b,s,ls,z,ran) : {P.path(open) == look(a,l,v,u,q,o1,o2,o3,_) : W.Flow}
      declared(root,c,k,i,d,b,n,j,s,w))),
    looked(root,c,k,i,d,b,n,j,s,w,a,l,q,v,u,z,rest,tail))

def judged_exit(h: Bool,q: Cmp,+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+v: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>,
                tail: {D.ends(root,last(c,k),D.jump(over(Judged{w,False{}},c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == D.of(rest) : S.Value},
                ok: {D.ends(root,last(c,k),D.at(W.Block{tests(c,k),W.End{}},D.ready(over(Named{w},c,j,s,start(root,c,i,d,b,n))),run(c)),run(c)) == D.of(v) : S.Value}) ->
  {D.ends(root,last(c,k),D.at(W.Block{tests(c,k),W.End{}},pick(Bool.not(h),D.jump(judged(4n,w,h,start(root,c,i,d,b,n)),0n),
     D.inside(q,D.ready(named(c,j,s,judged(4n,w,h,start(root,c,i,d,b,n)))))),run(c)),run(c)) == D.of(Bool.pick(Maybe<&2,Bool>,h,ranged(q,v),rest)) : S.Value}:
  match h q:
    case False{} _: tail
    case True{} LT{}: ok
    case True{} EQ{}: D.fails(root,last(c,k),run(c))
    case True{} GT{}: D.fails(root,last(c,k),run(c))

def typed_exit(z: Maybe<&2,Nat>,+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+v: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>,
               ran: {Out.exact(nested(c,k,aim(c,symbol_of(c,n)),d,b)) == D.of(v) : S.Value},
               tail: Continues(root,c,k,i,d,b,n,L.link(n,11n),symbol_of(c,n),rest),
               again: Continues(root,c,k,i,d,b,n,L.link(n,11n),symbol_of(c,n),rest)) ->
  {D.ends(root,last(c,k),D.at(judged_name(c,k),returned(z,start(root,c,i,d,b,n)),run(c)),run(c)) == D.of(by_type(z,c,n,v,rest)) : S.Value}:
  match z:
    case None{}: D.fails(root,last(c,k),run(c))
    case Some{+w}:
      +m = run(c)
      +ls = start(root,c,i,d,b,n)
      +j = L.link(n,11n)
      +s = symbol_of(c,n)
      +t : W.Code = W.Block{tests(c,k),W.End{}}
      +f = D.at(upto(judged_name(c,k)),returned(Some{w},ls),m)
      +g = name_exit(c,n,w,single(w),ls)
      +u = Nat.is_eq(w,10n)
      +h = Nat.is_eq(w,11n)
      %Equal.sym(W.Flow,D.at(judged_name(c,k),returned(Some{w},ls),m),D.at(t,f,m),splits(root,c,k,i,d,b,n,w)) :
        {D.ends(root,last(c,k),_,m) == D.of(by_type(Some{w},c,n,v,rest)) : S.Value}
      Equal.trans(S.Value,D.ends(root,last(c,k),D.at(t,f,m),m),D.ends(root,last(c,k),D.at(t,g,m),m),D.of(by_type(Some{w},c,n,v,rest)),
        D.move(root,last(c,k),D.at(t,f,m),D.at(t,g,m),m,P.exec_at(t,f,modulus(c),visits(c),g,
          Equal.trans(W.Flow,P.path(f),pick(u,name_exit(c,n,w,True{},ls),name_exit(c,n,w,h,ls)),g,judges(root,c,k,i,d,b,n,w),name_merged(u,h,c,n,w,ls)))),
        judged_exit(single(w),Nat.cmp(j,S.rows(ys(c))),root,c,k,i,d,b,n,j,s,w,declared_value(c,s,v,rest),rest,
          tail(Judged{w,False{}}),tested(root,c,k,i,d,b,n,j,s,w,v,rest,ran,again)))

# The rows behind a name: its symbol exists only when the row has one.
def name_path(z: Maybe<&2,Nat>,+root: Bool,+c: Site,+k: W.Code,+a: Bool,q: Cmp,+f: W.Flow,+ls: W.Locals,
              at: {P.path(f) == pick(Bool.not(a),D.jump(ls,0n),pick(Cmp.is_lt(q),D.jump(ls,0n),P.path(D.at(judged_name(c,k),returned(z,ls),run(c))))) : W.Flow},
              +v: S.Value,+x: S.Value,tail: {D.ends(root,last(c,k),D.jump(ls,0n),run(c)) == x : S.Value},
              ok: {D.ends(root,last(c,k),D.at(judged_name(c,k),returned(z,ls),run(c)),run(c)) == v : S.Value}) ->
  {D.ends(root,last(c,k),f,run(c)) == Bool.pick(S.Value,Bool.and(a,Cmp.is_ge(q)),v,x) : S.Value}:
  match a q:
    case False{} _: Equal.trans(S.Value,D.ends(root,last(c,k),f,run(c)),D.ends(root,last(c,k),D.jump(ls,0n),run(c)),x,D.moved(root,last(c,k),f,D.jump(ls,0n),run(c),at),tail)
    case True{} LT{}: Equal.trans(S.Value,D.ends(root,last(c,k),f,run(c)),D.ends(root,last(c,k),D.jump(ls,0n),run(c)),x,D.moved(root,last(c,k),f,D.jump(ls,0n),run(c),at),tail)
    case True{} EQ{}:
      +g = D.at(judged_name(c,k),returned(z,ls),run(c))
      Equal.trans(S.Value,D.ends(root,last(c,k),f,run(c)),D.ends(root,last(c,k),g,run(c)),v,D.move(root,last(c,k),f,g,run(c),at),ok)
    case True{} GT{}:
      +g = D.at(judged_name(c,k),returned(z,ls),run(c))
      Equal.trans(S.Value,D.ends(root,last(c,k),f,run(c)),D.ends(root,last(c,k),g,run(c)),v,D.move(root,last(c,k),f,g,run(c),at),ok)

def both_paths(a: Bool,h: Bool,+ls: W.Locals,+x: W.Flow,+y: W.Flow,ok: {x == y : W.Flow}) ->
  {pick(Bool.not(a),D.jump(ls,0n),pick(h,D.jump(ls,0n),x)) == pick(Bool.not(a),D.jump(ls,0n),pick(h,D.jump(ls,0n),y)) : W.Flow}:
  match a h:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: ok

def chosen_value(a: Bool,+v: Maybe<&2,Bool>,+x: Maybe<&2,Bool>) -> {Bool.pick(S.Value,a,D.of(v),D.of(x)) == D.of(Bool.pick(Maybe<&2,Bool>,a,v,x)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def behind_name(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+z: Maybe<&2,Nat>,+v: Maybe<&2,Bool>,+rest: Maybe<&2,Bool>,
                asked: {Out.exact(typing(c,L.link(n,10n),b)) == type_of(z) : S.Value},
                ran: {Out.exact(nested(c,k,aim(c,symbol_of(c,n)),d,b)) == D.of(v) : S.Value},
                one: Continues(root,c,k,i,d,b,n,L.link(n,11n),symbol_of(c,n),rest),two: Continues(root,c,k,i,d,b,n,L.link(n,11n),symbol_of(c,n),rest),
                three: Continues(root,c,k,i,d,b,n,L.link(n,11n),symbol_of(c,n),rest)) ->
  {D.ends(root,name(c,k),D.jump(start(root,c,i,d,b,n),0n),run(c)) ==
   D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(kind(n,17n),Cmp.is_ge(Z.compare32(S.cell(n,11n),0n))),by_type(z,c,n,v,rest),rest)) : S.Value}:
  +m = run(c)
  +ls = start(root,c,i,d,b,n)
  +a = kind(n,17n)
  +q = Z.compare32(S.cell(n,11n),0n)
  +y = by_type(z,c,n,v,rest)
  +f = D.at(D.head(name(c,k)),D.ready(ls),m)
  +x0 = P.path(D.at(judged_name(c,k),W.resume(typing(c,L.link(n,10n),b),ls),m))
  +x1 = P.path(D.at(judged_name(c,k),returned(z,ls),m))
  +g0 = pick(Bool.not(a),D.jump(ls,0n),pick(Cmp.is_lt(q),D.jump(ls,0n),x0))
  +g1 = pick(Bool.not(a),D.jump(ls,0n),pick(Cmp.is_lt(q),D.jump(ls,0n),x1))
  Equal.trans(S.Value,D.ends(root,last(c,k),f,m),Bool.pick(S.Value,Bool.and(a,Cmp.is_ge(q)),D.of(y),D.of(rest)),
    D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(a,Cmp.is_ge(q)),y,rest)),
    name_path(z,root,c,k,a,q,f,ls,
      Equal.trans(W.Flow,P.path(f),g0,g1,names(root,c,k,i,d,b,n),
        both_paths(a,Cmp.is_lt(q),ls,x0,x1,asked_type(c,judged_name(c,k),typing(c,L.link(n,10n),b),ls,z,asked))),
      D.of(y),D.of(rest),one(Unnamed{}),typed_exit(z,root,c,k,i,d,b,n,v,rest,ran,two,three)),
    chosen_value(Bool.and(a,Cmp.is_ge(q)),y,rest))

def number_step(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+a: Bool,+h: Bool,+v: Maybe<&2,Bool>,
                tail: {D.ends(root,name(c,k),D.jump(start(root,c,i,d,b,n),0n),run(c)) == D.of(v) : S.Value}) ->
  {D.ends(root,name(c,k),pick(a,D.ret(True{},Some{True{}},start(root,c,i,d,b,n),1n),pick(Bool.not(h),D.jump(start(root,c,i,d,b,n),0n),D.ret(True{},Some{True{}},start(root,c,i,d,b,n),1n))),run(c)) ==
   D.of(Bool.pick(Maybe<&2,Bool>,a,Some{True{}},Bool.pick(Maybe<&2,Bool>,h,Some{True{}},v))) : S.Value}:
  match a h:
    case True{} _: D.recorded(root,name(c,k),Some{True{}},start(root,c,i,d,b,n),run(c),framed(root,Unnamed{},c,i,d,b,n,0n,n))
    case False{} True{}: D.recorded(root,name(c,k),Some{True{}},start(root,c,i,d,b,n),run(c),framed(root,Unnamed{},c,i,d,b,n,0n,n))
    case False{} False{}: tail

def behind_number(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+v: Maybe<&2,Bool>,tail: {D.ends(root,name(c,k),D.jump(start(root,c,i,d,b,n),0n),run(c)) == D.of(v) : S.Value}) ->
  {D.final(root,D.at(number(c,k),D.ready(start(root,c,i,d,b,n)),run(c)),run(c)) ==
   D.of(Bool.pick(Maybe<&2,Bool>,kind(n,13n),Some{True{}},Bool.pick(Maybe<&2,Bool>,kind(n,12n),Some{True{}},v))) : S.Value}:
  +ls = start(root,c,i,d,b,n)
  +open = D.at(D.head(number(c,k)),D.ready(ls),run(c))
  +path = pick(kind(n,13n),D.ret(True{},Some{True{}},ls,1n),pick(Bool.not(kind(n,12n)),D.jump(ls,0n),D.ret(True{},Some{True{}},ls,1n)))
  %Equal.sym(S.Value,D.ends(root,name(c,k),open,run(c)),D.ends(root,name(c,k),path,run(c)),
    D.moved(root,name(c,k),open,path,run(c),numbers(root,c,k,i,d,b,n))) :
    {_ == D.of(Bool.pick(Maybe<&2,Bool>,kind(n,13n),Some{True{}},Bool.pick(Maybe<&2,Bool>,kind(n,12n),Some{True{}},v))) : S.Value}
  number_step(root,c,k,i,d,b,n,kind(n,13n),kind(n,12n),v,tail)

def at_row(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+u: Facts,one: Holds(c,k,i,d,b,n,u),two: Holds(c,k,i,d,b,n,u),three: Holds(c,k,i,d,b,n,u),four: Holds(c,k,i,d,b,n,u)) ->
  {D.final(root,D.at(number(c,k),D.ready(start(root,c,i,d,b,n)),run(c)),run(c)) == D.of(at_node(c,n,u)) : S.Value}:
  match u:
    case Known{+z,+r,+t,+v5,+y,+v9,+x,+v,+l}:
      match four:
        case (own,_,_,_,_,_,_,ran,_):
          +u : Facts = Known{z,r,t,v5,y,v9,x,v,l}
          +j = L.link(n,11n)
          +s = symbol_of(c,n)
          behind_number(root,c,k,i,d,b,n,by_name(c,n,u),behind_name(root,c,k,i,d,b,n,z,v,nameless(c,n,u),own,ran,
            +e => continues(root,e,c,k,i,d,b,n,j,s,u,one),+e => continues(root,e,c,k,i,d,b,n,j,s,u,two),+e => continues(root,e,c,k,i,d,b,n,j,s,u,three)))

def bounded(+root: Bool,+c: Site,+k: W.Code,+q: Cmp,+ls: W.Locals,+v: Maybe<&2,Bool>,ok: {D.final(root,D.at(number(c,k),D.ready(ls),run(c)),run(c)) == D.of(v) : S.Value}) ->
  {D.final(root,D.at(number(c,k),D.inside(q,D.ready(ls)),run(c)),run(c)) == D.of(ranged(q,v)) : S.Value}:
  match q:
    case LT{}: ok
    case EQ{}: D.nothing(root,run(c))
    case GT{}: D.nothing(root,run(c))

def guard_step(+root: Bool,+c: Site,+k: W.Code,+a: Bool,+q: Cmp,+ls: W.Locals,+v: Maybe<&2,Bool>,+frame: {W.get(ls,8n) == W.Saved{} : W.Slot},
               tail: {D.ends(root,loading(c,k),D.jump(ls,0n),run(c)) == D.of(v) : S.Value}) ->
  {D.ends(root,loading(c,k),pick(a,D.ret(True{},Some{False{}},ls,1n),pick(Cmp.is_le(q),D.jump(ls,0n),D.ret(True{},Some{False{}},ls,1n))),run(c)) ==
   D.of(Bool.pick(Maybe<&2,Bool>,a,Some{False{}},Bool.pick(Maybe<&2,Bool>,Cmp.is_le(q),v,Some{False{}}))) : S.Value}:
  match a q:
    case True{} _: D.recorded(root,loading(c,k),Some{False{}},ls,run(c),frame)
    case False{} LT{}: tail
    case False{} EQ{}: tail
    case False{} GT{}: D.recorded(root,loading(c,k),Some{False{}},ls,run(c),frame)

def based(root: Bool,+c: Site,+i: Nat,+d: Nat,+b: W.Locals) -> {W.get(bottom(root,c,i,d,b),8n) == W.Saved{} : W.Slot}:
  match root:
    case True{}: {==}
    case False{}: {==}

# One call, given what its nested calls answer.
def level(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+u: Facts,one: Holds(c,k,i,d,b,S.row_at(xs(c),i),u),two: Holds(c,k,i,d,b,S.row_at(xs(c),i),u),
          three: Holds(c,k,i,d,b,S.row_at(xs(c),i),u),four: Holds(c,k,i,d,b,S.row_at(xs(c),i),u)) ->
  {D.see(root,D.at(linked(c,k),D.ready(args(root,record(c),i,d,b)),run(c))) == D.of(at_call(c,i,d,u)) : S.Value}:
  +m = run(c)
  +a = bottom(root,c,i,d,b)
  +n = S.row_at(xs(c),i)
  +ls = start(root,c,i,d,b,n)
  +q = Nat.cmp(i,S.rows(xs(c)))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +top = Z.compare(d,64n)
  +v = ranged(q,at_node(c,n,u))
  +want = D.of(at_call(c,i,d,u))
  +open = D.at(D.head(D.main(linked(c,k))),D.ready(a),m)
  +path = pick(neg,D.ret(True{},Some{False{}},a,1n),pick(Cmp.is_le(top),D.jump(a,0n),D.ret(True{},Some{False{}},a,1n)))
  +f0 = D.at(D.before(loading(c,k)),D.ready(a),m)
  %Equal.sym(S.Value,D.see(root,D.at(linked(c,k),D.ready(args(root,record(c),i,d,b)),m)),D.final(root,D.at(D.main(linked(c,k)),D.ready(a),m),m),
    enters(root,c,k,i,d,b)) : {_ == want : S.Value}
  %Equal.sym(S.Value,D.ends(root,loading(c,k),open,m),D.ends(root,loading(c,k),path,m),
    D.moved(root,loading(c,k),open,path,m,guards(root,c,k,i,d,b))) : {_ == want : S.Value}
  guard_step(root,c,k,neg,top,a,v,based(root,c,i,d,b),
    %Equal.sym(W.Flow,D.at(loading(c,k),D.ready(a),m),D.at(number(c,k),f0,m),starts(root,c,k,i,d,b)) : {D.final(root,_,m) == D.of(v) : S.Value}
    %Equal.sym(S.Value,D.final(root,D.at(number(c,k),f0,m),m),D.final(root,D.at(number(c,k),D.inside(q,D.ready(ls)),m),m),
      D.go(root,number(c,k),f0,D.inside(q,D.ready(ls)),m,loads(root,c,k,i,d,b))) : {_ == D.of(v) : S.Value}
    bounded(root,c,k,q,ls,at_node(c,n,u),at_row(root,c,k,i,d,b,n,u,one,two,three,four)))
