import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Signed.bend as Z
import ./Bits.bend as B
import ./SelectedFlow.bend as P
import ./CallPath.bend as Path
import ./CallResult.bend as Out
import ./NumericState.bend as NS
import ./NumericChoice.bend as NC
import ./NumericBranches.bend as NX
import ./NumericWord.bend as NW
import ./LiteralTree.bend as L
import ./FloatTree.bend as F
import ./FloatTreeResult.bend as FR
import ./DepthCall.bend as D

# The query of check_float_constant_tree in optimized Wasm, as an entry or
# as the callee of another function that observes the same record.
#
# What all calls share: the tables of nodes, types and symbols with their
# data and header addresses, the numeric type query and the modulus.
type Table is Data:
  Of{rows: List<&2,List<&2,Nat>>, data: Nat, header: Nat}

type Site is Data:
  At{nodes: Table, types: Table, symbols: Table, program: Nat, query: W.Code, modulus: Nat}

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
    case At{x,t,y,r,q,m}: x

def types(c: Site) -> Table:
  match c:
    case At{x,t,y,r,q,m}: t

def symbols(c: Site) -> Table:
  match c:
    case At{x,t,y,r,q,m}: y

def program(c: Site) -> Nat:
  match c:
    case At{x,t,y,r,q,m}: r

def query(c: Site) -> W.Code:
  match c:
    case At{x,t,y,r,q,m}: q

def modulus(c: Site) -> Nat:
  match c:
    case At{x,t,y,r,q,m}: m

def xs(c: Site) -> List<&2,List<&2,Nat>>:
  rows(nodes(c))

def ts(c: Site) -> List<&2,List<&2,Nat>>:
  rows(types(c))

def ys(c: Site) -> List<&2,List<&2,Nat>>:
  rows(symbols(c))

def run(+c: Site) -> D.Run:
  D.With{modulus(c),1n+S.rows(ts(c)),1n,True{}}

def policy(+c: Site) -> S.Policy:
  S.Modulo{modulus(c)}

def source(+c: Site) -> S.Value:
  FR.record(xs(c),ts(c),ys(c))

# One level of the recursive query. The code of its nested calls and of
# the numeric type query is open.
def linked(+c: Site,+k: W.Code) -> W.Code:
  W.relink_as(W.relink_as(T.check_float_constant_tree_body(),T.check_float_constant_tree_index(),3n,k,1n),W.Groups{49n,4n},2n,query(c),1n)

def loading(+c: Site,+k: W.Code) -> W.Code:
  D.next(D.main(linked(c,k)))

def number(+c: Site,+k: W.Code) -> W.Code:
  D.from(loading(c,k))

def name(+c: Site,+k: W.Code) -> W.Code:
  D.next(number(c,k))

def prefix(+c: Site,+k: W.Code) -> W.Code:
  D.next(name(c,k))

def binary(+c: Site,+k: W.Code) -> W.Code:
  D.next(prefix(c,k))

def finish(+c: Site,+k: W.Code) -> W.Code:
  D.next(binary(c,k))

def tests(+c: Site,+k: W.Code) -> W.Code:
  D.head(D.from(D.head(name(c,k))))

# The locals of a call. The entry and the nested calls bind the same
# arguments in different orders.
def args(root: Bool,+rec: W.Slot,+i: Nat,+d: Nat,+b: W.Locals) -> W.Locals:
  match root:
    case True{}: W.SetAt{2n,W.Long{d},W.SetAt{1n,W.Long{i},W.SetAt{0n,rec,b}}}
    case False{}: W.SetAt{0n,rec,W.SetAt{1n,W.Long{i},W.SetAt{2n,W.Long{d},b}}}

def node_rows(+c: Site) -> W.Slot:
  W.Rows{data(nodes(c)),64n,W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{36n,7n,W.Dword{},
    W.Column{40n,8n,W.Dword{},W.Column{48n,10n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}}}},xs(c)}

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
  W.SetAt{5n,W.Saved{},args(root,record(c),i,d,b)}

def node(o: Nat,+n: List<&2,Nat>) -> W.Slot:
  W.Record{o,0n,W.RowData{64n,W.Cell{0n,W.Long{S.cell(n,0n)},W.Cell{16n,W.Full32{S.cell(n,2n)},W.Cell{36n,W.Full32{S.cell(n,7n)},
    W.Cell{40n,W.Full32{S.cell(n,8n)},W.Cell{48n,W.Full32{S.cell(n,10n)},W.Cell{52n,W.Full32{S.cell(n,11n)},W.Unknown{}}}}}}}}}

def loaded(+c: Site,+i: Nat,+n: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  W.SetAt{6n,node(Nat.add(data(nodes(c)),Nat.mul(i,64n)),n),W.SetAt{9n,node_rows(c),W.SetAt{6n,node_view(c),ls}}}

def symbol(o: Nat,+s: List<&2,Nat>) -> W.Slot:
  W.Record{o,0n,W.RowData{112n,W.Cell{16n,W.Long{S.cell(s,2n)},W.Cell{40n,W.Long{S.cell(s,5n)},W.Unknown{}}}}}

def named(+c: Site,+j: Nat,+s: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Long{S.cell(s,2n)},W.SetAt{7n,symbol(Nat.add(data(symbols(c)),Nat.mul(j,112n)),s),W.SetAt{10n,W.Long{j},
    W.SetAt{9n,symbol_rows(c),W.SetAt{7n,symbol_view(c),ls}}}}}

def seen(+c: Site,+ls: W.Locals) -> W.Locals:
  W.SetAt{10n,node_rows(c),W.SetAt{8n,node_view(c),ls}}

def again(+c: Site,+ls: W.Locals) -> W.Locals:
  W.SetAt{10n,node_rows(c),W.SetAt{4n,node_view(c),ls}}

# The code after the numeric type query and after all tests.
def judge() -> W.Code:
  W.Step{W.Set{10n},W.Block{W.Step{W.Get{10n},W.Step{W.Const64{10n},W.Step{W.Eq64{},
    W.If32{W.Step{W.True32{},W.End{}},W.Step{W.Get{10n},W.Step{W.Const64{11n},W.Step{W.Eq64{},W.End{}}}},
      W.Step{W.Set{4n},W.Step{W.Br{0n},W.End{}}}}}}},W.Step{W.Get{4n},W.End{}}}}

def rejoin(c: W.Code) -> W.Code:
  match c:
    case W.If32{_,_,t}: rejoin(t)
    case W.Step{op,t}: W.Step{op,t}
    case _: W.End{}

def decide(c: W.Code) -> W.Code:
  match c:
    case W.Step{_,t}: decide(t)
    case W.If32{_,_,t}: rejoin(t)
    case _: W.End{}

def start(+root: Bool,+c: Site,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>) -> W.Locals:
  loaded(c,i,n,bottom(root,c,i,d,b))

# The locals when the tests of a name end without an answer.
type Exit is Data:
  Unnamed{}
  Named{}
  Read{}
  Typed{}
  Judged{type_id: Nat, float: Bool}

def judged(w: Nat,h: Bool,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Flag{h},W.SetAt{10n,W.Long{w},ls}}

def over(e: Exit,+c: Site,+j: Nat,+s: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  match e:
    case Unnamed{}: ls
    case Named{}: named(c,j,s,ls)
    case Read{}: seen(c,named(c,j,s,ls))
    case Typed{}: seen(c,seen(c,named(c,j,s,ls)))
    case Judged{w,h}: judged(w,h,seen(c,seen(c,named(c,j,s,ls))))

def deeper(d: Nat) -> Nat:
  S.sum(64n,d,1n)

def nested(+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals) -> W.Flow:
  D.at(k,D.ready(args(False{},record(c),i,deeper(d),W.shared(b))),run(c))

def typing(+c: Site,+id: Nat,+b: W.Locals) -> W.Flow:
  D.at(query(c),D.ready(W.SetAt{0n,record(c),W.SetAt{1n,W.Long{id},W.shared(b)}}),run(c))

def pick(b: Bool,x: W.Flow,y: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,b,x,y)

def kind(+n: List<&2,Nat>,x: Nat) -> Bool:
  Nat.is_eq(L.link(n,2n),x)

def op(+n: List<&2,Nat>,x: Nat) -> Bool:
  Nat.is_eq(S.cell(n,0n),x)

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
  {P.path(D.at(D.before(D.head(name(c,k))),D.ready(start(root,c,i,d,b,n)),run(c))) ==
   pick(Bool.not(kind(n,17n)),D.jump(start(root,c,i,d,b,n),0n),
     pick(Cmp.is_lt(Z.compare32(S.cell(n,11n),0n)),D.jump(start(root,c,i,d,b,n),0n),
       D.inside(Nat.cmp(L.link(n,11n),S.rows(ys(c))),
         D.ready(named(c,L.link(n,11n),S.row_at(ys(c),L.link(n,11n)),start(root,c,i,d,b,n)))))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def splits(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>) ->
  {D.at(D.head(name(c,k)),D.ready(start(root,c,i,d,b,n)),run(c)) ==
   D.at(W.Block{tests(c,k),W.End{}},D.at(D.before(D.head(name(c,k))),D.ready(start(root,c,i,d,b,n)),run(c)),run(c)) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

# The tests on the declaration of a name, up to its value.
def look(+a: Bool,+f: Bool,+v: Bool,+u: Bool,+g: Bool,+q: Cmp,+one: W.Flow,two: W.Flow,three: W.Flow,direct: W.Flow,local: W.Flow) -> W.Flow:
  pick(a,pick(f,D.inside(q,pick(v,D.inside(q,pick(u,pick(g,D.inside(q,direct),local),three)),two)),one),one)

def aim(+c: Site,+s: List<&2,Nat>) -> Nat:
  L.link(S.row_at(xs(c),S.cell(s,2n)),8n)

def follow(+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+s: List<&2,Nat>,+ls: W.Locals) -> W.Flow:
  P.path(D.at(D.store(True{},2n),W.resume(nested(c,k,aim(c,s),d,b),again(c,ls)),run(c)))

def declared(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(tests(c,k),D.ready(named(c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   look(Cmp.is_ge(Z.compare(S.cell(s,2n),0n)),Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n),
     Nat.is_eq(L.link(S.row_at(xs(c),S.cell(s,2n)),2n),10n),Cmp.is_lt(Z.compare32(S.cell(S.row_at(xs(c),S.cell(s,2n)),7n),0n)),
     Nat.is_ne(B.masked(64n,S.cell(s,5n),2n),0n),Nat.cmp(S.cell(s,2n),S.rows(xs(c))),
     D.jump(over(Named{},c,j,s,start(root,c,i,d,b,n)),0n),D.jump(over(Read{},c,j,s,start(root,c,i,d,b,n)),0n),
     D.jump(over(Typed{},c,j,s,start(root,c,i,d,b,n)),0n),follow(c,k,d,b,s,over(Typed{},c,j,s,start(root,c,i,d,b,n))),
     P.path(D.at(decide(tests(c,k)),W.leave(W.leave(D.at(judge(),
       W.resume(typing(c,L.link(n,10n),b),over(Typed{},c,j,s,start(root,c,i,d,b,n))),run(c)))),run(c)))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def decides(root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool) ->
  {P.path(D.at(decide(tests(c,k)),D.pushed(Some{h},over(Judged{w,h},c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   pick(Bool.not(h),D.jump(over(Judged{w,h},c,j,s,start(root,c,i,d,b,n)),0n),
     D.inside(Nat.cmp(S.cell(s,2n),S.rows(xs(c))),follow(c,k,d,b,s,over(Judged{w,h},c,j,s,start(root,c,i,d,b,n))))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def prefixes(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.head(prefix(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   pick(Bool.not(kind(n,18n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),
     pick(Bool.not(op(n,22n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),
       P.path(D.at(D.store(True{},1n),W.resume(nested(c,k,L.link(n,7n),d,b),over(e,c,j,s,start(root,c,i,d,b,n))),run(c))))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Named{}: {==}
    case True{} Read{}: {==}
    case True{} Typed{}: {==}
    case True{} Judged{_,_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Named{}: {==}
    case False{} Read{}: {==}
    case False{} Typed{}: {==}
    case False{} Judged{_,_}: {==}

def binaries(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.head(binary(c,k)),D.ready(over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   pick(Bool.not(kind(n,19n)),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),
     P.path(D.at(D.after(D.head(binary(c,k))),W.resume(nested(c,k,L.link(n,7n),d,b),over(e,c,j,s,start(root,c,i,d,b,n))),run(c)))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Named{}: {==}
    case True{} Read{}: {==}
    case True{} Typed{}: {==}
    case True{} Judged{_,_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Named{}: {==}
    case False{} Read{}: {==}
    case False{} Typed{}: {==}
    case False{} Judged{_,_}: {==}

# The second operand runs only if the first one holds.
def second(root: Bool,e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {P.path(D.at(D.after(D.head(binary(c,k))),D.pushed(Some{True{}},over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   P.path(D.at(D.store(True{},1n),W.leave(D.at(W.End{},W.resume(nested(c,k,L.link(n,8n),d,b),over(e,c,j,s,start(root,c,i,d,b,n))),run(c))),run(c))) : W.Flow}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Named{}: {==}
    case True{} Read{}: {==}
    case True{} Typed{}: {==}
    case True{} Judged{_,_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Named{}: {==}
    case False{} Read{}: {==}
    case False{} Typed{}: {==}
    case False{} Judged{_,_}: {==}

def framed(root: Bool,e: Exit,+c: Site,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>) ->
  {W.get(over(e,c,j,s,start(root,c,i,d,b,n)),5n) == W.Saved{} : W.Slot}:
  match root e:
    case True{} Unnamed{}: {==}
    case True{} Named{}: {==}
    case True{} Read{}: {==}
    case True{} Typed{}: {==}
    case True{} Judged{_,_}: {==}
    case False{} Unnamed{}: {==}
    case False{} Named{}: {==}
    case False{} Read{}: {==}
    case False{} Typed{}: {==}
    case False{} Judged{_,_}: {==}

# What a call answers at a row, as the source computes it.
def value(+f: Nat,+c: Site,+j: Nat,+e: Nat) -> S.Value:
  F.walk(f,policy(c),source(c),S.word(j),S.word(e))

def numeric(+c: Site,+id: Nat) -> S.Value:
  F.numeric(policy(c),source(c),S.word(id))

# The operand tests, after any of the exits of a name.
def binary_step(+root: Bool,+c: Site,+k: W.Code,+q: Bool,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+ls: W.Locals,+frame: {W.get(ls,5n) == W.Saved{} : W.Slot}) ->
  {D.ends(root,finish(c,k),pick(Bool.not(q),D.jump(ls,0n),D.ret(True{},D.together(x,y),ls,1n)),run(c)) ==
   S.choose(S.bit(q),L.both(policy(c),D.of(x),D.of(y)),S.bit(False{})) : S.Value}:
  match q:
    case True{}:
      %D.conjunction(x,y,run(c)) : {D.ends(root,finish(c,k),D.ret(True{},D.together(x,y),ls,1n),run(c)) == _ : S.Value}
      D.recorded(root,finish(c,k),D.together(x,y),ls,run(c),frame)
    case False{}: D.closed(root,False{},ls,run(c),frame)

def both_operands(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
                  right: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value}) ->
  {P.path(D.at(D.after(D.head(binary(c,k))),D.pushed(x,over(e,c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   D.ret(True{},D.together(x,y),over(e,c,j,s,start(root,c,i,d,b,n)),1n) : W.Flow}:
  match x:
    case None{}: {==}
    case Some{False{}}: {==}
    case Some{True{}}:
      +ls = over(e,c,j,s,start(root,c,i,d,b,n))
      +f = nested(c,k,L.link(n,8n),d,b)
      +u = P.path(D.at(D.after(D.head(binary(c,k))),D.pushed(Some{True{}},ls),run(c)))
      +v = P.path(D.at(D.store(True{},1n),W.leave(D.at(W.End{},W.resume(f,ls),run(c))),run(c)))
      +w = P.path(D.at(D.store(True{},1n),W.leave(D.at(W.End{},D.pushed(y,ls),run(c))),run(c)))
      Equal.trans(W.Flow,u,v,D.ret(True{},y,ls,1n),second(root,e,c,k,i,d,b,n,j,s),
        Equal.trans(W.Flow,v,w,D.ret(True{},y,ls,1n),
          Path.block_at(D.store(True{},1n),D.at(W.End{},W.resume(f,ls),run(c)),D.at(W.End{},D.pushed(y,ls),run(c)),modulus(c),1n+S.rows(ts(c)),
            D.answers(W.End{},f,ls,y,run(c),right)),
          D.last(y,ls,run(c))))

def behind_binary(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
                  left: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value},right: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value}) ->
  {D.ends(root,binary(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) ==
   S.choose(S.bit(kind(n,19n)),L.both(policy(c),D.of(x),D.of(y)),S.bit(False{})) : S.Value}:
  +ls = over(e,c,j,s,start(root,c,i,d,b,n))
  +open = D.at(D.head(binary(c,k)),D.ready(ls),run(c))
  +path = pick(Bool.not(kind(n,19n)),D.jump(ls,0n),D.ret(True{},D.together(x,y),ls,1n))
  +call = nested(c,k,L.link(n,7n),d,b)
  +two = D.after(D.head(binary(c,k)))
  joined = Equal.trans(W.Flow,P.path(D.at(two,W.resume(call,ls),run(c))),P.path(D.at(two,D.pushed(x,ls),run(c))),D.ret(True{},D.together(x,y),ls,1n),
    D.answers(two,call,ls,x,run(c),left),both_operands(root,e,c,k,i,d,b,n,j,s,x,y,right))
  %Equal.sym(S.Value,D.ends(root,finish(c,k),open,run(c)),D.ends(root,finish(c,k),path,run(c)),
    D.moved(root,finish(c,k),open,path,run(c),
      %joined : {P.path(open) == pick(Bool.not(kind(n,19n)),D.jump(ls,0n),_) : W.Flow} binaries(root,e,c,k,i,d,b,n,j,s))) :
    {_ == S.choose(S.bit(kind(n,19n)),L.both(policy(c),D.of(x),D.of(y)),S.bit(False{})) : S.Value}
  binary_step(root,c,k,kind(n,19n),x,y,ls,framed(root,e,c,i,d,b,n,j,s))

def prefix_step(+root: Bool,+c: Site,+k: W.Code,+q: Bool,+a: Bool,+r: Maybe<&2,Bool>,+ls: W.Locals,+v: S.Value,+frame: {W.get(ls,5n) == W.Saved{} : W.Slot},
                tail: {D.ends(root,binary(c,k),D.jump(ls,0n),run(c)) == v : S.Value}) ->
  {D.ends(root,binary(c,k),pick(Bool.not(q),D.jump(ls,0n),pick(Bool.not(a),D.jump(ls,0n),D.ret(True{},r,ls,1n))),run(c)) ==
   S.choose(L.both(policy(c),S.bit(q),S.bit(a)),D.of(r),v) : S.Value}:
  match q a:
    case False{} _: tail
    case True{} False{}: tail
    case True{} True{}: D.recorded(root,binary(c,k),r,ls,run(c),frame)

# A name that is no constant continues with the operand tests.
def continues(+root: Bool,+e: Exit,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
              +left: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value},right: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value}) ->
  {D.ends(root,prefix(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == F.operands(policy(c),D.row(n),D.of(x),D.of(y)) : S.Value}:
  +ls = over(e,c,j,s,start(root,c,i,d,b,n))
  +open = D.at(D.head(prefix(c,k)),D.ready(ls),run(c))
  +path = pick(Bool.not(kind(n,18n)),D.jump(ls,0n),pick(Bool.not(op(n,22n)),D.jump(ls,0n),D.ret(True{},x,ls,1n)))
  +call = nested(c,k,L.link(n,7n),d,b)
  +want = F.operands(policy(c),D.row(n),D.of(x),D.of(y))
  %Equal.sym(S.Value,D.ends(root,binary(c,k),open,run(c)),D.ends(root,binary(c,k),path,run(c)),
    D.moved(root,binary(c,k),open,path,run(c),
      %D.once(call,ls,x,run(c),left) : {P.path(open) == pick(Bool.not(kind(n,18n)),D.jump(ls,0n),pick(Bool.not(op(n,22n)),D.jump(ls,0n),_)) : W.Flow}
      prefixes(root,e,c,k,i,d,b,n,j,s))) : {_ == want : S.Value}
  prefix_step(root,c,k,kind(n,18n),op(n,22n),x,ls,S.choose(S.bit(kind(n,19n)),L.both(policy(c),D.of(x),D.of(y)),S.bit(False{})),
    framed(root,e,c,i,d,b,n,j,s),behind_binary(root,e,c,k,i,d,b,n,j,s,x,y,left,right))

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

def returned(r: Maybe<&2,Nat>,+ls: W.Locals) -> W.Flow:
  match r:
    case Some{w}: W.Run{ls,W.Push{W.Long{w},W.EmptyStack{}},W.Plain{W.Saved{}}}
    case None{}: W.Trap{}

def returns(r: Maybe<&2,Nat>,+f: W.Flow,+ls: W.Locals,ok: Out.Returns(type_of(r),ls,W.EmptyStack{},P.path(W.resume(f,ls)))) ->
  {P.path(W.resume(f,ls)) == returned(r,ls) : W.Flow}:
  match r:
    case Some{_}: ok
    case None{}: ok

def single(+w: Nat) -> Bool:
  Bool.or(Nat.is_eq(w,10n),Nat.is_eq(w,11n))

def verdict(r: Maybe<&2,Nat>,+ls: W.Locals) -> W.Flow:
  match r:
    case Some{+w}: D.pushed(Some{single(w)},judged(w,single(w),ls))
    case None{}: W.Trap{}

def flagged(+a: Bool,+h: Bool,+w: Nat,+ls: W.Locals) ->
  {pick(a,D.pushed(Some{True{}},judged(w,True{},ls)),D.pushed(Some{h},judged(w,h,ls))) ==
   D.pushed(Some{Bool.or(a,h)},judged(w,Bool.or(a,h),ls)) : W.Flow}:
  match a:
    case True{}: {==}
    case False{}: {==}

def judges(r: Maybe<&2,Nat>,+c: Site,+ls: W.Locals) ->
  {P.path(W.leave(W.leave(D.at(judge(),returned(r,ls),run(c))))) == verdict(r,ls) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{+w}: flagged(Nat.is_eq(w,10n),Nat.is_eq(w,11n),w,ls)

# The part of a name that asks for the type, given the query's answer.
def judging(+c: Site,+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Nat>,eq: {Out.exact(f) == type_of(r) : S.Value}) ->
  {P.path(W.leave(W.leave(D.at(judge(),W.resume(f,ls),run(c))))) == verdict(r,ls) : W.Flow}:
  +a = D.at(judge(),W.resume(f,ls),run(c))
  +g = D.at(judge(),returned(r,ls),run(c))
  Equal.trans(W.Flow,P.path(W.leave(W.leave(a))),P.path(W.leave(W.leave(g))),verdict(r,ls),
    D.leaves(W.leave(a),W.leave(g),D.leaves(a,g,P.exec_at(judge(),W.resume(f,ls),modulus(c),1n+S.rows(ts(c)),returned(r,ls),
      returns(r,f,ls,%eq : Out.Returns(_,ls,W.EmptyStack{},P.path(W.resume(f,ls))) Out.resume(f,ls,W.EmptyStack{}))))),
    judges(r,c,ls))

def finished(+root: Bool,+t: W.Code,r: Maybe<&2,Bool>,+ls: W.Locals,+c: Site,frame: {W.get(ls,5n) == W.Saved{} : W.Slot}) ->
  {D.ends(root,t,W.leave(D.ret(True{},r,ls,2n)),run(c)) == D.of(r) : S.Value}:
  match r:
    case Some{+v}: D.recorded(root,t,Some{v},ls,run(c),frame)
    case None{}: D.fails(root,t,run(c))

# A value that is reached through a call, after the type query or not.
def local(r: Maybe<&2,Nat>,+q: Cmp,+z: Maybe<&2,Bool>,+c: Site,+j: Nat,+s: List<&2,Nat>,+ls: W.Locals) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{+w}: pick(Bool.not(single(w)),D.jump(over(Judged{w,single(w)},c,j,s,ls),0n),
      D.inside(q,D.ret(True{},z,again(c,over(Judged{w,single(w)},c,j,s,ls)),2n)))

def Continues(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+other: S.Value) -> Type:
  @+e: Exit -> {D.ends(root,prefix(c,k),D.jump(over(e,c,j,s,start(root,c,i,d,b,n)),0n),run(c)) == other : S.Value}

def judged_step(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+w: Nat,+h: Bool,+z: Maybe<&2,Bool>,+other: S.Value,
                tail: Continues(root,c,k,i,d,b,n,j,s,other)) ->
  {D.ends(root,prefix(c,k),W.leave(pick(Bool.not(h),D.jump(over(Judged{w,h},c,j,s,start(root,c,i,d,b,n)),0n),
     D.ret(True{},z,again(c,over(Judged{w,h},c,j,s,start(root,c,i,d,b,n))),2n))),run(c)) == S.choose(S.bit(h),D.of(z),other) : S.Value}:
  match h:
    case False{}: tail(Judged{w,False{}})
    case True{}: finished(root,prefix(c,k),z,again(c,over(Judged{w,True{}},c,j,s,start(root,c,i,d,b,n))),c,framed(root,Judged{w,True{}},c,i,d,b,n,j,s))

def value_step(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+g: Bool,r: Maybe<&2,Nat>,+z: Maybe<&2,Bool>,+other: S.Value,
               tail: Continues(root,c,k,i,d,b,n,j,s,other)) ->
  {D.ends(root,prefix(c,k),W.leave(pick(g,D.ret(True{},z,again(c,over(Typed{},c,j,s,start(root,c,i,d,b,n))),2n),local(r,LT{},z,c,j,s,start(root,c,i,d,b,n)))),run(c)) ==
   S.choose(L.either(policy(c),S.bit(g),F.float(policy(c),type_of(r))),D.of(z),other) : S.Value}:
  match g r:
    case True{} _: finished(root,prefix(c,k),z,again(c,over(Typed{},c,j,s,start(root,c,i,d,b,n))),c,framed(root,Typed{},c,i,d,b,n,j,s))
    case False{} None{}: D.fails(root,prefix(c,k),run(c))
    case False{} Some{+w}:
      %Equal.sym(S.Value,S.choose(S.bit(Nat.is_eq(w,10n)),S.bit(True{}),S.bit(Nat.is_eq(w,11n))),S.bit(single(w)),
        FR.either(Nat.is_eq(w,10n),Nat.is_eq(w,11n))) :
        {D.ends(root,prefix(c,k),W.leave(local(Some{w},LT{},z,c,j,s,start(root,c,i,d,b,n))),run(c)) == S.choose(_,D.of(z),other) : S.Value}
      judged_step(root,c,k,i,d,b,n,j,s,w,single(w),z,other,tail)

# Whether a name is a constant, from the row of its symbol and the
# values of its declaration.
def allowed(+c: Site,+a: Bool,+f: Bool,+g: Bool,+q: Cmp,+x: Nat,+w: Nat,+t: S.Value) -> S.Value:
  +p = policy(c)
  L.both(p,L.both(p,L.both(p,L.both(p,S.bit(a),S.bit(f)),L.equals(p,S.widen32(S.within(Cmp.is_lt(q),S.word(x))),10n)),
    S.binary(S.SignedLt32{},p,S.within(Cmp.is_lt(q),S.word(w)),S.word(0n))),L.either(p,S.bit(g),F.float(p,t)))

def Reads(q: Cmp,+v: S.Value,+z: Maybe<&2,Bool>) -> Type:
  @on: {Cmp.is_lt(q) == True{} : Bool} -> {v == D.of(z) : S.Value}

def look_step(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+a: Bool,+f: Bool,+q: Cmp,+v: Bool,+u: Bool,+g: Bool,+x: Nat,+w: Nat,
              +r: Maybe<&2,Nat>,+z: Maybe<&2,Bool>,+y: S.Value,+other: S.Value,
              iv: {Nat.is_eq(S.link(True{},x),10n) == v : Bool},iu: {Cmp.is_lt(Z.compare32(w,0n)) == u : Bool},iy: Reads(q,y,z),
              tail: Continues(root,c,k,i,d,b,n,j,s,other)) ->
  {D.ends(root,prefix(c,k),W.leave(look(a,f,v,u,g,q,D.jump(over(Named{},c,j,s,start(root,c,i,d,b,n)),0n),D.jump(over(Read{},c,j,s,start(root,c,i,d,b,n)),0n),
     D.jump(over(Typed{},c,j,s,start(root,c,i,d,b,n)),0n),D.ret(True{},z,again(c,over(Typed{},c,j,s,start(root,c,i,d,b,n))),2n),local(r,q,z,c,j,s,start(root,c,i,d,b,n)))),run(c)) ==
   S.choose(allowed(c,a,f,g,q,x,w,type_of(r)),y,other) : S.Value}:
  match a f q v u:
    case False{} _ _ _ _: tail(Named{})
    case True{} False{} _ _ _: tail(Named{})
    case True{} True{} EQ{} _ _: D.fails(root,prefix(c,k),run(c))
    case True{} True{} GT{} _ _: D.fails(root,prefix(c,k),run(c))
    case True{} True{} LT{} False{} _:
      %Equal.sym(Bool,Nat.is_eq(S.link(True{},x),10n),False{},iv) :
        {D.ends(root,prefix(c,k),D.ready(over(Read{},c,j,s,start(root,c,i,d,b,n))),run(c)) ==
         S.choose(L.both(policy(c),L.both(policy(c),S.bit(_),S.bit(Cmp.is_lt(Z.compare32(w,0n)))),L.either(policy(c),S.bit(g),F.float(policy(c),type_of(r)))),y,other) : S.Value}
      tail(Read{})
    case True{} True{} LT{} True{} False{}:
      %Equal.sym(Bool,Nat.is_eq(S.link(True{},x),10n),True{},iv) :
        {D.ends(root,prefix(c,k),D.ready(over(Typed{},c,j,s,start(root,c,i,d,b,n))),run(c)) ==
         S.choose(L.both(policy(c),L.both(policy(c),S.bit(_),S.bit(Cmp.is_lt(Z.compare32(w,0n)))),L.either(policy(c),S.bit(g),F.float(policy(c),type_of(r)))),y,other) : S.Value}
      %Equal.sym(Bool,Cmp.is_lt(Z.compare32(w,0n)),False{},iu) :
        {D.ends(root,prefix(c,k),D.ready(over(Typed{},c,j,s,start(root,c,i,d,b,n))),run(c)) ==
         S.choose(L.both(policy(c),S.bit(_),L.either(policy(c),S.bit(g),F.float(policy(c),type_of(r)))),y,other) : S.Value}
      tail(Typed{})
    case True{} True{} LT{} True{} True{}:
      +flow = pick(g,D.ret(True{},z,again(c,over(Typed{},c,j,s,start(root,c,i,d,b,n))),2n),local(r,LT{},z,c,j,s,start(root,c,i,d,b,n)))
      %Equal.sym(Bool,Nat.is_eq(S.link(True{},x),10n),True{},iv) :
        {D.ends(root,prefix(c,k),W.leave(flow),run(c)) ==
         S.choose(L.both(policy(c),L.both(policy(c),S.bit(_),S.bit(Cmp.is_lt(Z.compare32(w,0n)))),L.either(policy(c),S.bit(g),F.float(policy(c),type_of(r)))),y,other) : S.Value}
      %Equal.sym(Bool,Cmp.is_lt(Z.compare32(w,0n)),True{},iu) :
        {D.ends(root,prefix(c,k),W.leave(flow),run(c)) ==
         S.choose(L.both(policy(c),S.bit(_),L.either(policy(c),S.bit(g),F.float(policy(c),type_of(r)))),y,other) : S.Value}
      %Equal.sym(S.Value,y,D.of(z),iy({==})) :
        {D.ends(root,prefix(c,k),W.leave(flow),run(c)) == S.choose(L.either(policy(c),S.bit(g),F.float(policy(c),type_of(r))),_,other) : S.Value}
      value_step(root,c,k,i,d,b,n,j,s,g,r,z,other,tail)

def stored(r: Maybe<&2,Bool>,+ls: W.Locals,+c: Site) -> {P.path(D.at(D.store(True{},2n),D.pushed(r,ls),run(c))) == D.ret(True{},r,ls,2n) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

def followed(+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+s: List<&2,Nat>,+ls: W.Locals,+z: Maybe<&2,Bool>,
             ran: {Out.exact(nested(c,k,aim(c,s),d,b)) == D.of(z) : S.Value}) ->
  {follow(c,k,d,b,s,ls) == D.ret(True{},z,again(c,ls),2n) : W.Flow}:
  +f = nested(c,k,aim(c,s),d,b)
  Equal.trans(W.Flow,follow(c,k,d,b,s,ls),P.path(D.at(D.store(True{},2n),D.pushed(z,again(c,ls)),run(c))),D.ret(True{},z,again(c,ls),2n),
    D.answers(D.store(True{},2n),f,again(c,ls),z,run(c),ran),stored(z,again(c,ls),c))

def settles(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,r: Maybe<&2,Nat>,+z: Maybe<&2,Bool>,
            ran: {Out.exact(nested(c,k,aim(c,s),d,b)) == D.of(z) : S.Value}) ->
  {P.path(D.at(decide(tests(c,k)),verdict(r,over(Typed{},c,j,s,start(root,c,i,d,b,n))),run(c))) ==
   local(r,Nat.cmp(S.cell(s,2n),S.rows(xs(c))),z,c,j,s,start(root,c,i,d,b,n)) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{+w}:
      +h = single(w)
      +ls = over(Judged{w,h},c,j,s,start(root,c,i,d,b,n))
      +q = Nat.cmp(S.cell(s,2n),S.rows(xs(c)))
      %followed(c,k,d,b,s,ls,z,ran) :
        {P.path(D.at(decide(tests(c,k)),D.pushed(Some{h},ls),run(c))) == pick(Bool.not(h),D.jump(ls,0n),D.inside(q,_)) : W.Flow}
      decides(root,c,k,i,d,b,n,j,s,w,h)

def aimed(+f: Nat,+c: Site,+j: Nat,+e: Nat,+z: Maybe<&2,Bool>,eq: {value(f,c,L.link(S.row_at(xs(c),j),8n),e) == D.of(z) : S.Value},
          on: {Nat.is_lt(j,S.rows(xs(c))) == True{} : Bool}) ->
  {F.walk(f,policy(c),source(c),S.widen32(S.within(Nat.is_lt(j,S.rows(xs(c))),S.word(S.cell(S.row_at(xs(c),j),8n)))),S.word(e)) == D.of(z) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs(c))),True{},on) :
    {F.walk(f,policy(c),source(c),S.widen32(S.within(_,S.word(S.cell(S.row_at(xs(c),j),8n)))),S.word(e)) == D.of(z) : S.Value}
  eq

# The branch of a name, for any row of its symbol.
def behind(+f: Nat,+c: Site,+s: S.Value,+t: S.Value,+e: Nat,other: S.Value) -> S.Value:
  F.named(policy(c),source(c),s,t,F.walk(f,policy(c),source(c),S.widen32(L.column(source(c),s,8n)),S.word(e)),other)

def found(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+f: Nat,+r: Maybe<&2,Nat>,+z: Maybe<&2,Bool>,+other: S.Value,
          asked: {Out.exact(typing(c,L.link(n,10n),b)) == type_of(r) : S.Value},
          +ran: {Out.exact(nested(c,k,aim(c,s),d,b)) == D.of(z) : S.Value},
          eq: {value(f,c,aim(c,s),deeper(d)) == D.of(z) : S.Value},tail: Continues(root,c,k,i,d,b,n,j,s,other)) ->
  {D.ends(root,prefix(c,k),D.at(W.Block{tests(c,k),W.End{}},D.ready(named(c,j,s,start(root,c,i,d,b,n))),run(c)),run(c)) ==
   behind(f,c,D.row(s),type_of(r),deeper(d),other) : S.Value}:
  +m = run(c)
  +t = S.cell(s,2n)
  +row = S.row_at(xs(c),t)
  +q = Nat.cmp(t,S.rows(xs(c)))
  +a = Cmp.is_ge(Z.compare(t,0n))
  +l = Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n)
  +g = Nat.is_ne(B.masked(64n,S.cell(s,5n),2n),0n)
  +v = Nat.is_eq(L.link(row,2n),10n)
  +u = Cmp.is_lt(Z.compare32(S.cell(row,7n),0n))
  +ls = over(Typed{},c,j,s,start(root,c,i,d,b,n))
  +o1 = D.jump(over(Named{},c,j,s,start(root,c,i,d,b,n)),0n)
  +o2 = D.jump(over(Read{},c,j,s,start(root,c,i,d,b,n)),0n)
  +o3 = D.jump(ls,0n)
  +open = D.at(tests(c,k),D.ready(named(c,j,s,start(root,c,i,d,b,n))),m)
  +ask = W.leave(W.leave(D.at(judge(),W.resume(typing(c,L.link(n,10n),b),ls),m)))
  +end = P.path(D.at(decide(tests(c,k)),ask,m))
  +direct = D.ret(True{},z,again(c,ls),2n)
  +path = look(a,l,v,u,g,q,o1,o2,o3,direct,local(r,q,z,c,j,s,start(root,c,i,d,b,n)))
  +want = behind(f,c,D.row(s),type_of(r),deeper(d),other)
  last = Equal.trans(W.Flow,end,P.path(D.at(decide(tests(c,k)),verdict(r,ls),m)),local(r,q,z,c,j,s,start(root,c,i,d,b,n)),
    P.exec_at(decide(tests(c,k)),ask,modulus(c),1n+S.rows(ts(c)),verdict(r,ls),judging(c,typing(c,L.link(n,10n),b),ls,r,asked)),
    settles(root,c,k,i,d,b,n,j,s,r,z,ran))
  %Equal.sym(W.Flow,D.at(W.Block{tests(c,k),W.End{}},D.ready(named(c,j,s,start(root,c,i,d,b,n))),m),W.leave(open),
    P.end_limit(W.leave(open),modulus(c),W.scratch(),1n+S.rows(ts(c)))) : {D.ends(root,prefix(c,k),_,m) == want : S.Value}
  %Equal.sym(S.Value,D.ends(root,prefix(c,k),W.leave(open),m),D.ends(root,prefix(c,k),W.leave(path),m),
    D.move(root,prefix(c,k),W.leave(open),W.leave(path),m,P.leave(open,path,
      %last : {P.path(open) == look(a,l,v,u,g,q,o1,o2,o3,direct,_) : W.Flow}
      %followed(c,k,d,b,s,ls,z,ran) : {P.path(open) == look(a,l,v,u,g,q,o1,o2,o3,_,end) : W.Flow}
      declared(root,c,k,i,d,b,n,j,s)))) : {_ == want : S.Value}
  look_step(root,c,k,i,d,b,n,j,s,a,l,q,v,u,g,S.cell(row,2n),S.cell(row,7n),r,z,
    F.walk(f,policy(c),source(c),S.widen32(S.within(Nat.is_lt(t,S.rows(xs(c))),S.word(S.cell(row,8n)))),S.word(deeper(d))),other,
    {==},{==},on => aimed(f,c,t,deeper(d),z,eq,on),tail)

def name_step(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+a: Bool,+z: Cmp,+q: Cmp,+f: Nat,+t: S.Value,+e: Nat,+other: S.Value,
              +tail: {D.ends(root,prefix(c,k),D.jump(start(root,c,i,d,b,n),0n),run(c)) == other : S.Value},
              ok: {D.ends(root,prefix(c,k),D.at(W.Block{tests(c,k),W.End{}},D.ready(named(c,j,s,start(root,c,i,d,b,n))),run(c)),run(c)) == behind(f,c,D.row(s),t,e,other) : S.Value}) ->
  {D.ends(root,prefix(c,k),D.at(W.Block{tests(c,k),W.End{}},pick(Bool.not(a),D.jump(start(root,c,i,d,b,n),0n),
     pick(Cmp.is_lt(z),D.jump(start(root,c,i,d,b,n),0n),D.inside(q,D.ready(named(c,j,s,start(root,c,i,d,b,n)))))),run(c)),run(c)) ==
   S.choose(L.both(policy(c),S.bit(a),S.bit(Cmp.is_ge(z))),behind(f,c,S.within(Cmp.is_lt(q),D.row(s)),t,e,other),other) : S.Value}:
  match a z q:
    case False{} _ _: tail
    case True{} LT{} _: tail
    case True{} EQ{} LT{}: ok
    case True{} GT{} LT{}: ok
    case True{} EQ{} EQ{}: D.fails(root,prefix(c,k),run(c))
    case True{} EQ{} GT{}: D.fails(root,prefix(c,k),run(c))
    case True{} GT{} EQ{}: D.fails(root,prefix(c,k),run(c))
    case True{} GT{} GT{}: D.fails(root,prefix(c,k),run(c))

def number_step(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+a: Bool,+h: Bool,+v: S.Value,tail: {D.ends(root,name(c,k),D.jump(start(root,c,i,d,b,n),0n),run(c)) == v : S.Value}) ->
  {D.ends(root,name(c,k),pick(a,D.ret(True{},Some{True{}},start(root,c,i,d,b,n),1n),pick(Bool.not(h),D.jump(start(root,c,i,d,b,n),0n),D.ret(True{},Some{True{}},start(root,c,i,d,b,n),1n))),run(c)) ==
   S.choose(L.either(policy(c),S.bit(a),S.bit(h)),S.bit(True{}),v) : S.Value}:
  match a h:
    case True{} _: D.recorded(root,name(c,k),Some{True{}},start(root,c,i,d,b,n),run(c),framed(root,Unnamed{},c,i,d,b,n,0n,n))
    case False{} True{}: D.recorded(root,name(c,k),Some{True{}},start(root,c,i,d,b,n),run(c),framed(root,Unnamed{},c,i,d,b,n,0n,n))
    case False{} False{}: tail

def symbol_of(+c: Site,+n: List<&2,Nat>) -> List<&2,Nat>:
  S.row_at(ys(c),L.link(n,11n))

def name_value(+f: Nat,+c: Site,+n: List<&2,Nat>,+t: S.Value,+e: Nat,+other: S.Value) -> S.Value:
  S.choose(L.both(policy(c),S.bit(kind(n,17n)),S.bit(Cmp.is_ge(Z.compare32(S.cell(n,11n),0n)))),
    behind(f,c,S.within(Nat.is_lt(L.link(n,11n),S.rows(ys(c))),D.row(symbol_of(c,n))),t,e,other),other)

def behind_name(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+f: Nat,+r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+z: Maybe<&2,Bool>,
                asked: {Out.exact(typing(c,L.link(n,10n),b)) == type_of(r) : S.Value},
                +left: {Out.exact(nested(c,k,L.link(n,7n),d,b)) == D.of(x) : S.Value},+right: {Out.exact(nested(c,k,L.link(n,8n),d,b)) == D.of(y) : S.Value},
                +ran: {Out.exact(nested(c,k,aim(c,symbol_of(c,n)),d,b)) == D.of(z) : S.Value},
                eq: {value(f,c,aim(c,symbol_of(c,n)),deeper(d)) == D.of(z) : S.Value}) ->
  {D.ends(root,name(c,k),D.jump(start(root,c,i,d,b,n),0n),run(c)) == name_value(f,c,n,type_of(r),deeper(d),F.operands(policy(c),D.row(n),D.of(x),D.of(y))) : S.Value}:
  +m = run(c)
  +j = L.link(n,11n)
  +s = symbol_of(c,n)
  +ls = start(root,c,i,d,b,n)
  +q = Nat.cmp(j,S.rows(ys(c)))
  +w = Z.compare32(S.cell(n,11n),0n)
  +tail : W.Code = W.Block{tests(c,k),W.End{}}
  +f0 = D.at(D.before(D.head(name(c,k))),D.ready(ls),m)
  +path = pick(Bool.not(kind(n,17n)),D.jump(ls,0n),pick(Cmp.is_lt(w),D.jump(ls,0n),D.inside(q,D.ready(named(c,j,s,ls)))))
  +other = F.operands(policy(c),D.row(n),D.of(x),D.of(y))
  +want = name_value(f,c,n,type_of(r),deeper(d),other)
  %Equal.sym(W.Flow,D.at(D.head(name(c,k)),D.ready(ls),m),D.at(tail,f0,m),splits(root,c,k,i,d,b,n)) :
    {D.ends(root,prefix(c,k),_,m) == want : S.Value}
  %Equal.sym(S.Value,D.ends(root,prefix(c,k),D.at(tail,f0,m),m),D.ends(root,prefix(c,k),D.at(tail,path,m),m),
    D.move(root,prefix(c,k),D.at(tail,f0,m),D.at(tail,path,m),m,
      P.exec_at(tail,f0,modulus(c),1n+S.rows(ts(c)),path,names(root,c,k,i,d,b,n)))) : {_ == want : S.Value}
  name_step(root,c,k,i,d,b,n,j,s,kind(n,17n),w,q,f,type_of(r),deeper(d),other,
    continues(root,Unnamed{},c,k,i,d,b,n,j,s,x,y,left,right),
    found(root,c,k,i,d,b,n,j,s,f,r,z,other,asked,ran,eq,+e => continues(root,e,c,k,i,d,b,n,j,s,x,y,left,right)))

def behind_number(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+v: S.Value,tail: {D.ends(root,name(c,k),D.jump(start(root,c,i,d,b,n),0n),run(c)) == v : S.Value}) ->
  {D.final(root,D.at(number(c,k),D.ready(start(root,c,i,d,b,n)),run(c)),run(c)) ==
   S.choose(L.either(policy(c),S.bit(kind(n,13n)),S.bit(kind(n,12n))),S.bit(True{}),v) : S.Value}:
  +ls = start(root,c,i,d,b,n)
  +open = D.at(D.head(number(c,k)),D.ready(ls),run(c))
  +path = pick(kind(n,13n),D.ret(True{},Some{True{}},ls,1n),pick(Bool.not(kind(n,12n)),D.jump(ls,0n),D.ret(True{},Some{True{}},ls,1n)))
  %Equal.sym(S.Value,D.ends(root,name(c,k),open,run(c)),D.ends(root,name(c,k),path,run(c)),
    D.moved(root,name(c,k),open,path,run(c),numbers(root,c,k,i,d,b,n))) :
    {_ == S.choose(L.either(policy(c),S.bit(kind(n,13n)),S.bit(kind(n,12n))),S.bit(True{}),v) : S.Value}
  number_step(root,c,k,i,d,b,n,kind(n,13n),kind(n,12n),v,tail)

# Every call answers with a boolean or fails.
def boolean(+f: Nat,+c: Site,+i: S.Value,+d: S.Value) -> D.Binary(F.walk(f,policy(c),source(c),i,d)):
  match f:
    case 0n: D.given(i,S.seq(d,S.Fault{}),D.given(d,S.Fault{},Unit{}))
    case 1n+ +k:
      +p = policy(c)
      +r = source(c)
      +e = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +x = F.walk(k,p,r,L.child(v,7n),e)
      +y = F.walk(k,p,r,L.child(v,8n),e)
      +z = F.walk(k,p,r,S.widen32(L.column(r,s,8n)),e)
      +kind = L.child(v,2n)
      +t = F.numeric(p,r,L.child(v,10n))
      +other = F.operands(p,v,x,y)
      +cond = F.kept(p,s,L.column(r,s,2n),L.column(r,s,7n),t)
      +pick = S.choose(cond,z,other)
      +deep = S.seq(S.member(s,2n),pick)
      +stop = L.either(p,S.binary(S.SignedLt{},p,i,S.word(0n)),S.binary(S.SignedGt{},p,d,S.word(64n)))
      +a = L.either(p,L.equals(p,kind,13n),L.equals(p,kind,12n))
      +g = L.both(p,L.equals(p,kind,17n),S.binary(S.SignedGe32{},p,S.member(v,11n),S.word(0n)))
      +in = S.choose(g,S.seq(s,deep),other)
      +all = S.choose(a,S.bit(True{}),in)
      +u = L.both(p,L.equals(p,kind,18n),L.equals(p,S.member(v,0n),22n))
      +h = L.equals(p,kind,19n)
      D.given(i,S.seq(d,S.choose(stop,S.bit(False{}),S.seq(v,all))),D.given(d,S.choose(stop,S.bit(False{}),S.seq(v,all)),
        D.either(stop,S.bit(False{}),S.seq(v,all),Unit{},D.given(v,all,D.either(a,S.bit(True{}),in,Unit{},
          D.either(g,S.seq(s,deep),other,D.given(s,deep,D.given(S.member(s,2n),pick,
            D.either(cond,z,other,boolean(k,c,S.widen32(L.column(r,s,8n)),e),
              D.either(u,x,S.choose(h,L.both(p,x,y),S.bit(False{})),boolean(k,c,L.child(v,7n),e),
                D.either(h,L.both(p,x,y),S.bit(False{}),D.joined(p,x,y,boolean(k,c,L.child(v,7n),e),boolean(k,c,L.child(v,8n),e)),Unit{}))))),
            D.either(u,x,S.choose(h,L.both(p,x,y),S.bit(False{})),boolean(k,c,L.child(v,7n),e),
              D.either(h,L.both(p,x,y),S.bit(False{}),D.joined(p,x,y,boolean(k,c,L.child(v,7n),e),boolean(k,c,L.child(v,8n),e)),Unit{}))))))))

def reply(+f: Nat,+c: Site,+j: Nat,+e: Nat) -> Maybe<&2,Bool>:
  S.predicate(value(f,c,j,e))

def replies(+f: Nat,+c: Site,+j: Nat,+e: Nat) -> {D.of(reply(f,c,j,e)) == value(f,c,j,e) : S.Value}:
  D.kept(value(f,c,j,e),boolean(f,c,S.word(j),S.word(e)))

def answer(+c: Site,+id: Nat) -> S.Value:
  NC.run(ts(c),id,policy(c))

def resolved(+c: Site,+id: Nat) -> Maybe<&2,Nat>:
  found_type(answer(c,id))

def resolves(+c: Site,+id: Nat) -> {type_of(resolved(c,id)) == answer(c,id) : S.Value}:
  kept_type(answer(c,id),NW.word(ts(c),id,modulus(c)))

# The type query and the nested calls agree with the source.
def Asks(+c: Site) -> Type:
  @+id: Nat -> @+b: W.Locals -> {Out.exact(typing(c,id,b)) == answer(c,id) : S.Value}

def Agrees(+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+f: Nat) -> Type:
  @+j: Nat -> {Out.exact(nested(c,k,j,d,b)) == value(f,c,j,deeper(d)) : S.Value}

def reading(+c: Site,+k: W.Code,+d: Nat,+b: W.Locals,+f: Nat,+j: Nat,ih: Agrees(c,k,d,b,f)) ->
  {Out.exact(nested(c,k,j,d,b)) == D.of(reply(f,c,j,deeper(d))) : S.Value}:
  +v = value(f,c,j,deeper(d))
  Equal.trans(S.Value,Out.exact(nested(c,k,j,d,b)),v,D.of(reply(f,c,j,deeper(d))),ih(j),
    Equal.sym(S.Value,D.of(reply(f,c,j,deeper(d))),v,replies(f,c,j,deeper(d))))

def at_row(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+f: Nat,asks: Asks(c),ia: Agrees(c,k,d,b,f),ib: Agrees(c,k,d,b,f),ic: Agrees(c,k,d,b,f)) ->
  {D.final(root,D.at(number(c,k),D.ready(start(root,c,i,d,b,n)),run(c)),run(c)) == F.rest(f,policy(c),source(c),S.word(deeper(d)),D.row(n)) : S.Value}:
  +p = policy(c)
  +e = deeper(d)
  +id = L.link(n,10n)
  +j7 = L.link(n,7n)
  +j8 = L.link(n,8n)
  +j3 = aim(c,symbol_of(c,n))
  +r = resolved(c,id)
  +x = reply(f,c,j7,e)
  +y = reply(f,c,j8,e)
  +z = reply(f,c,j3,e)
  +v = D.row(n)
  +open = D.final(root,D.at(number(c,k),D.ready(start(root,c,i,d,b,n)),run(c)),run(c))
  +num = L.either(p,S.bit(kind(n,13n)),S.bit(kind(n,12n)))
  %Equal.sym(S.Value,F.numeric(p,source(c),S.word(id)),answer(c,id),NC.normal(ts(c),id,p)) : {open == S.choose(num,S.bit(True{}),name_value(f,c,n,_,e,F.operands(p,v,value(f,c,j7,e),value(f,c,j8,e)))) : S.Value}
  %resolves(c,id) : {open == S.choose(num,S.bit(True{}),name_value(f,c,n,_,e,F.operands(p,v,value(f,c,j7,e),value(f,c,j8,e)))) : S.Value}
  %replies(f,c,j7,e) : {open == S.choose(num,S.bit(True{}),name_value(f,c,n,type_of(r),e,F.operands(p,v,_,value(f,c,j8,e)))) : S.Value}
  %replies(f,c,j8,e) : {open == S.choose(num,S.bit(True{}),name_value(f,c,n,type_of(r),e,F.operands(p,v,D.of(x),_))) : S.Value}
  behind_number(root,c,k,i,d,b,n,name_value(f,c,n,type_of(r),e,F.operands(p,v,D.of(x),D.of(y))),
    behind_name(root,c,k,i,d,b,n,f,r,x,y,z,
      Equal.trans(S.Value,Out.exact(typing(c,id,b)),answer(c,id),type_of(r),asks(id,b),Equal.sym(S.Value,type_of(r),answer(c,id),resolves(c,id))),
      reading(c,k,d,b,f,j7,ia),reading(c,k,d,b,f,j8,ib),reading(c,k,d,b,f,j3,ic),
      Equal.sym(S.Value,D.of(z),value(f,c,j3,e),replies(f,c,j3,e))))

def bounded(+root: Bool,+c: Site,+k: W.Code,+q: Cmp,+ls: W.Locals,+n: List<&2,Nat>,+f: Nat,+e: Nat,
            ok: {D.final(root,D.at(number(c,k),D.ready(ls),run(c)),run(c)) == F.rest(f,policy(c),source(c),S.word(e),D.row(n)) : S.Value}) ->
  {D.final(root,D.at(number(c,k),D.inside(q,D.ready(ls)),run(c)),run(c)) == F.rest(f,policy(c),source(c),S.word(e),S.within(Cmp.is_lt(q),D.row(n))) : S.Value}:
  match q:
    case LT{}: ok
    case EQ{}: D.nothing(root,run(c))
    case GT{}: D.nothing(root,run(c))

def guard_step(+root: Bool,+c: Site,+k: W.Code,+a: Bool,+q: Cmp,+ls: W.Locals,+v: S.Value,+frame: {W.get(ls,5n) == W.Saved{} : W.Slot},
               tail: {D.ends(root,loading(c,k),D.jump(ls,0n),run(c)) == v : S.Value}) ->
  {D.ends(root,loading(c,k),pick(a,D.ret(True{},Some{False{}},ls,1n),pick(Cmp.is_le(q),D.jump(ls,0n),D.ret(True{},Some{False{}},ls,1n))),run(c)) ==
   S.choose(L.either(policy(c),S.bit(a),S.bit(Cmp.is_gt(q))),S.bit(False{}),v) : S.Value}:
  match a q:
    case True{} _: D.recorded(root,loading(c,k),Some{False{}},ls,run(c),frame)
    case False{} LT{}: tail
    case False{} EQ{}: tail
    case False{} GT{}: D.recorded(root,loading(c,k),Some{False{}},ls,run(c),frame)

def based(root: Bool,+c: Site,+i: Nat,+d: Nat,+b: W.Locals) -> {W.get(bottom(root,c,i,d,b),5n) == W.Saved{} : W.Slot}:
  match root:
    case True{}: {==}
    case False{}: {==}

# One call, given that its nested calls agree.
def level(+root: Bool,+c: Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,+f: Nat,asks: Asks(c),
          ia: Agrees(c,k,d,b,f),ib: Agrees(c,k,d,b,f),ic: Agrees(c,k,d,b,f)) ->
  {D.see(root,D.at(linked(c,k),D.ready(args(root,record(c),i,d,b)),run(c))) == value(1n+f,c,i,d) : S.Value}:
  +m = run(c)
  +e = deeper(d)
  +a = bottom(root,c,i,d,b)
  +n = S.row_at(xs(c),i)
  +ls = start(root,c,i,d,b,n)
  +q = Nat.cmp(i,S.rows(xs(c)))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +top = Z.compare(d,64n)
  +v = F.rest(f,policy(c),source(c),S.word(e),S.within(Cmp.is_lt(q),D.row(n)))
  +open = D.at(D.head(D.main(linked(c,k))),D.ready(a),m)
  +path = pick(neg,D.ret(True{},Some{False{}},a,1n),pick(Cmp.is_le(top),D.jump(a,0n),D.ret(True{},Some{False{}},a,1n)))
  +f0 = D.at(D.before(loading(c,k)),D.ready(a),m)
  %Equal.sym(S.Value,D.see(root,D.at(linked(c,k),D.ready(args(root,record(c),i,d,b)),m)),D.final(root,D.at(D.main(linked(c,k)),D.ready(a),m),m),
    enters(root,c,k,i,d,b)) : {_ == value(1n+f,c,i,d) : S.Value}
  %Equal.sym(S.Value,D.ends(root,loading(c,k),open,m),D.ends(root,loading(c,k),path,m),
    D.moved(root,loading(c,k),open,path,m,guards(root,c,k,i,d,b))) : {_ == value(1n+f,c,i,d) : S.Value}
  guard_step(root,c,k,neg,top,a,v,based(root,c,i,d,b),
    %Equal.sym(W.Flow,D.at(loading(c,k),D.ready(a),m),D.at(number(c,k),f0,m),starts(root,c,k,i,d,b)) : {D.final(root,_,m) == v : S.Value}
    %Equal.sym(S.Value,D.final(root,D.at(number(c,k),f0,m),m),D.final(root,D.at(number(c,k),D.inside(q,D.ready(ls)),m),m),
      D.go(root,number(c,k),f0,D.inside(q,D.ready(ls)),m,loads(root,c,k,i,d,b))) : {_ == v : S.Value}
    bounded(root,c,k,q,ls,n,f,e,at_row(root,c,k,i,d,b,n,f,asks,ia,ib,ic)))

# The code of the emitted function calls itself and the type query.
def here(+x: Table,+t: Table,+y: Table,+r: Nat,+m: Nat) -> Site:
  At{x,t,y,r,NS.callee(T.check_float_constant_tree_body()),m}

def child(n: Nat,+t: Table) -> W.Code:
  W.descend_as(n,1n+S.rows(rows(t)),T.check_float_constant_tree_index(),3n,T.check_float_constant_tree_body())

def asked(+x: Table,+t: Table,+y: Table,+r: Nat,+m: Nat,+id: Nat,+b: W.Locals) ->
  {Out.exact(typing(here(x,t,y,r,m),id,b)) == answer(here(x,t,y,r,m),id) : S.Value}:
  +c = here(x,t,y,r,m)
  %NX.open(True{},rows(t),id,place(c),W.SetAt{0n,record(c),W.SetAt{1n,W.Long{id},W.shared(b)}},m) :
    {Out.exact(typing(c,id,b)) == _ : S.Value}
  {==}

def inner(n: Nat,+x: Table,+t: Table,+y: Table,+r: Nat,+m: Nat,+i: Nat,+d: Nat,+b: W.Locals) ->
  {Out.exact(D.at(child(n,t),D.ready(args(False{},record(here(x,t,y,r,m)),i,d,b)),run(here(x,t,y,r,m)))) == value(n,here(x,t,y,r,m),i,d) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +f:
      level(False{},here(x,t,y,r,m),child(f,t),i,d,b,f,+id => +b => asked(x,t,y,r,m,id,b),
        +j => inner(f,x,t,y,r,m,j,deeper(d),W.shared(b)),+j => inner(f,x,t,y,r,m,j,deeper(d),W.shared(b)),
        +j => inner(f,x,t,y,r,m,j,deeper(d),W.shared(b)))
