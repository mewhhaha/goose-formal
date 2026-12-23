import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Signed.bend as Z
import ./Bits.bend as B
import ./SelectedFlow.bend as P
import ./CallPath.bend as Path
import ./CallResult.bend as Out
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./DepthCall.bend as D

# The query of check_literal_tree in optimized Wasm, as an entry or as the
# callee of another function. A caller can observe the table of types too,
# or also more columns of the nodes. It may allow more loop steps,
# although no loop runs here.
type Other is Data:
  Alone{}
  Beside{types: List<&2,List<&2,Nat>>, data: Nat, header: Nat}
  Wide{types: List<&2,List<&2,Nat>>, data: Nat, header: Nat}

type Use is Data:
  Per{modulus: Nat, visits: Nat}

def modulus(m: Use) -> Nat:
  match m:
    case Per{n,v}: n

def visits(m: Use) -> Nat:
  match m:
    case Per{n,v}: v

# The function has no temporary locals.
def run(+m: Use) -> D.Run:
  D.With{modulus(m),visits(m),0n,True{}}

# One level of the recursive query. The code of its nested calls is open.
def linked(+k: W.Code) -> W.Code:
  W.relink_as(T.check_literal_tree_body(),T.check_literal_tree_index(),3n,k,1n)

def child(n: Nat,+v: Nat) -> W.Code:
  W.descend_as(n,v,T.check_literal_tree_index(),3n,T.check_literal_tree_body())

def loading(+k: W.Code) -> W.Code:
  D.next(D.main(linked(k)))

def number(+k: W.Code) -> W.Code:
  D.from(loading(k))

def prefix(+k: W.Code) -> W.Code:
  D.next(number(k))

def binary(+k: W.Code) -> W.Code:
  D.next(prefix(k))

def name(+k: W.Code) -> W.Code:
  D.next(binary(k))

def finish(+k: W.Code) -> W.Code:
  D.next(name(k))

# The locals of a call. The entry and the nested calls bind the same
# arguments in different orders.
def args(root: Bool,+rec: W.Slot,+i: Nat,+d: Nat,+b: W.Locals) -> W.Locals:
  match root:
    case True{}: W.SetAt{2n,W.Long{d},W.SetAt{1n,W.Long{i},W.SetAt{0n,rec,b}}}
    case False{}: W.SetAt{0n,rec,W.SetAt{1n,W.Long{i},W.SetAt{2n,W.Long{d},b}}}

def nodes(o: Other,+xs: List<&2,List<&2,Nat>>,p: Nat) -> W.Slot:
  match o:
    case Alone{}:
      W.Rows{p,64n,W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{36n,7n,W.Dword{},
        W.Column{40n,8n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}}},xs}
    case Beside{ts,u,w}:
      W.Rows{p,64n,W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{36n,7n,W.Dword{},
        W.Column{40n,8n,W.Dword{},W.Column{48n,10n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}}}},xs}
    case Wide{ts,u,w}:
      W.Rows{p,64n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{28n,5n,W.Dword{},W.Column{36n,7n,W.Dword{},
        W.Column{40n,8n,W.Dword{},W.Column{44n,9n,W.Dword{},W.Column{48n,10n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}}}}}}},xs}

def symbols(+ys: List<&2,List<&2,Nat>>,q: Nat) -> W.Slot:
  W.Rows{q,112n,W.Column{16n,2n,W.Word{},W.Column{40n,5n,W.Word{},W.Unknown{}}},ys}

def types(+ts: List<&2,List<&2,Nat>>,u: Nat) -> W.Slot:
  W.Rows{u,180n,W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Word{},W.Column{40n,5n,W.Word{},W.Column{80n,10n,W.Word{},W.Unknown{}}}}},ts}

def record(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,o: Other) -> W.Slot:
  match o:
    case Alone{}:
      W.Record{r,0n,W.Cell{16n,W.Header{h,nodes(Alone{},xs,p)},W.Cell{48n,W.Header{g,symbols(ys,q)},W.Unknown{}}}}
    case Beside{+ts,+u,+w}:
      W.Record{r,0n,W.Cell{16n,W.Header{h,nodes(Beside{ts,u,w},xs,p)},W.Cell{20n,W.Header{w,types(ts,u)},
        W.Cell{48n,W.Header{g,symbols(ys,q)},W.Unknown{}}}}}
    case Wide{+ts,+u,+w}:
      W.Record{r,0n,W.Cell{16n,W.Header{h,nodes(Wide{ts,u,w},xs,p)},W.Cell{20n,W.Header{w,types(ts,u)},
        W.Cell{48n,W.Header{g,symbols(ys,q)},W.Unknown{}}}}}

def node(o: Other,a: Nat,+n: List<&2,Nat>) -> W.Slot:
  match o:
    case Alone{}:
      W.Record{a,0n,W.RowData{64n,W.Cell{0n,W.Long{S.cell(n,0n)},W.Cell{16n,W.Full32{S.cell(n,2n)},W.Cell{36n,W.Full32{S.cell(n,7n)},
        W.Cell{40n,W.Full32{S.cell(n,8n)},W.Cell{52n,W.Full32{S.cell(n,11n)},W.Unknown{}}}}}}}}
    case Beside{ts,u,w}:
      W.Record{a,0n,W.RowData{64n,W.Cell{0n,W.Long{S.cell(n,0n)},W.Cell{16n,W.Full32{S.cell(n,2n)},W.Cell{36n,W.Full32{S.cell(n,7n)},
        W.Cell{40n,W.Full32{S.cell(n,8n)},W.Cell{48n,W.Full32{S.cell(n,10n)},W.Cell{52n,W.Full32{S.cell(n,11n)},W.Unknown{}}}}}}}}}
    case Wide{ts,u,w}:
      W.Record{a,0n,W.RowData{64n,W.Cell{0n,W.Long{S.cell(n,0n)},W.Cell{8n,W.Long{S.cell(n,1n)},W.Cell{16n,W.Full32{S.cell(n,2n)},
        W.Cell{28n,W.Full32{S.cell(n,5n)},W.Cell{36n,W.Full32{S.cell(n,7n)},W.Cell{40n,W.Full32{S.cell(n,8n)},W.Cell{44n,W.Full32{S.cell(n,9n)},
        W.Cell{48n,W.Full32{S.cell(n,10n)},W.Cell{52n,W.Full32{S.cell(n,11n)},W.Unknown{}}}}}}}}}}}}

def symbol(o: Nat,+s: List<&2,Nat>) -> W.Slot:
  W.Record{o,0n,W.RowData{112n,W.Cell{16n,W.Long{S.cell(s,2n)},W.Cell{40n,W.Long{S.cell(s,5n)},W.Unknown{}}}}}

def saved(+ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Saved{},ls}

def loaded(+o: Other,+xs: List<&2,List<&2,Nat>>,+p: Nat,+h: Nat,+i: Nat,+n: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  W.SetAt{5n,node(o,Nat.add(p,Nat.mul(i,64n)),n),W.SetAt{7n,nodes(o,xs,p),W.SetAt{5n,W.Header{h,nodes(o,xs,p)},ls}}}

def named(+ys: List<&2,List<&2,Nat>>,+q: Nat,+g: Nat,+j: Nat,+s: List<&2,Nat>,+ls: W.Locals) -> W.Locals:
  W.SetAt{5n,symbol(Nat.add(q,Nat.mul(j,112n)),s),W.SetAt{8n,W.Long{j},W.SetAt{7n,symbols(ys,q),W.SetAt{6n,W.Header{g,symbols(ys,q)},ls}}}}

def typed(+o: Other,+xs: List<&2,List<&2,Nat>>,+p: Nat,+h: Nat,+j: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{j},W.SetAt{7n,nodes(o,xs,p),W.SetAt{6n,W.Header{h,nodes(o,xs,p)},ls}}}

def query(+k: W.Code,+rec: W.Slot,+i: Nat,+d: Nat,+b: W.Locals,+m: Use) -> W.Flow:
  D.at(k,D.ready(args(False{},rec,i,d,W.shared(b))),run(m))

# The declaration behind a symbol: two flags, its row and no type.
def look(+f: Bool,+u: Bool,+q: Cmp,+c: Cmp,+z: Cmp,+same: W.Flow,+wide: W.Flow,+leaf: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Bool.not(f),Bool.pick(W.Flow,u,Bool.pick(W.Flow,Cmp.is_ge(q),
    Bool.pick(W.Flow,Cmp.is_ge(c),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(c),
      Bool.pick(W.Flow,Bool.not(Cmp.is_lt(z)),wide,Bool.pick(W.Flow,Cmp.is_ge(c),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(c),leaf,W.Trap{}))),
      W.Trap{})),same),same),same)

def looked(+f: Bool,+u: Bool,+q: Cmp,+c: Cmp,+x: Nat,+v: S.Value,+m: Use) -> S.Value:
  +p = D.policy(run(m))
  S.choose(L.both(p,L.both(p,L.both(p,S.bit(Bool.not(f)),S.bit(u)),S.bit(Cmp.is_ge(q))),
    S.binary(S.SignedLt32{},p,S.within(Cmp.is_lt(c),S.word(x)),S.word(0n))),v,S.bit(False{}))

def nameless(+root: Bool,+k: W.Code,+ls: W.Locals,+m: Use,frame: {W.get(ls,4n) == W.Saved{} : W.Slot}) ->
  {D.ends(root,finish(k),D.ready(ls),run(m)) == S.bit(False{}) : S.Value}:
  D.closed(root,False{},ls,run(m),frame)

def looks(+root: Bool,+k: W.Code,+f: Bool,+u: Bool,+q: Cmp,+c: Cmp,+z: Cmp,+x: Nat,+v: S.Value,+r: Maybe<&2,Bool>,
          +la: W.Locals,+lb: W.Locals,+lc: W.Locals,+m: Use,
          +fa: {W.get(la,4n) == W.Saved{} : W.Slot},+fb: {W.get(lb,4n) == W.Saved{} : W.Slot},+fc: {W.get(lc,4n) == W.Saved{} : W.Slot},
          iz: {Z.compare32(x,0n) == z : Cmp},iv: @on: {Cmp.is_lt(c) == True{} : Bool} -> {v == D.of(r) : S.Value}) ->
  {D.ends(root,finish(k),look(f,u,q,c,z,D.ready(la),D.ready(lb),D.ret(True{},r,lc,1n)),run(m)) == looked(f,u,q,c,x,v,m) : S.Value}:
  match f u q c z:
    case True{} _ _ _ _: nameless(root,k,la,m,fa)
    case False{} False{} _ _ _: nameless(root,k,la,m,fa)
    case False{} True{} LT{} _ _: nameless(root,k,la,m,fa)
    case False{} True{} EQ{} EQ{} _: D.fails(root,finish(k),run(m))
    case False{} True{} EQ{} GT{} _: D.fails(root,finish(k),run(m))
    case False{} True{} GT{} EQ{} _: D.fails(root,finish(k),run(m))
    case False{} True{} GT{} GT{} _: D.fails(root,finish(k),run(m))
    case False{} True{} EQ{} LT{} EQ{}:
      %Equal.sym(Cmp,Z.compare32(x,0n),EQ{},iz) : {D.ends(root,finish(k),D.ready(lb),run(m)) == S.choose(S.bit(Cmp.is_lt(_)),v,S.bit(False{})) : S.Value}
      nameless(root,k,lb,m,fb)
    case False{} True{} EQ{} LT{} GT{}:
      %Equal.sym(Cmp,Z.compare32(x,0n),GT{},iz) : {D.ends(root,finish(k),D.ready(lb),run(m)) == S.choose(S.bit(Cmp.is_lt(_)),v,S.bit(False{})) : S.Value}
      nameless(root,k,lb,m,fb)
    case False{} True{} GT{} LT{} EQ{}:
      %Equal.sym(Cmp,Z.compare32(x,0n),EQ{},iz) : {D.ends(root,finish(k),D.ready(lb),run(m)) == S.choose(S.bit(Cmp.is_lt(_)),v,S.bit(False{})) : S.Value}
      nameless(root,k,lb,m,fb)
    case False{} True{} GT{} LT{} GT{}:
      %Equal.sym(Cmp,Z.compare32(x,0n),GT{},iz) : {D.ends(root,finish(k),D.ready(lb),run(m)) == S.choose(S.bit(Cmp.is_lt(_)),v,S.bit(False{})) : S.Value}
      nameless(root,k,lb,m,fb)
    case False{} True{} EQ{} LT{} LT{}:
      %Equal.sym(Cmp,Z.compare32(x,0n),LT{},iz) : {D.ends(root,finish(k),D.ret(True{},r,lc,1n),run(m)) == S.choose(S.bit(Cmp.is_lt(_)),v,S.bit(False{})) : S.Value}
      %Equal.sym(S.Value,v,D.of(r),iv({==})) : {D.ends(root,finish(k),D.ret(True{},r,lc,1n),run(m)) == _ : S.Value}
      D.recorded(root,finish(k),r,lc,run(m),fc)
    case False{} True{} GT{} LT{} LT{}:
      %Equal.sym(Cmp,Z.compare32(x,0n),LT{},iz) : {D.ends(root,finish(k),D.ret(True{},r,lc,1n),run(m)) == S.choose(S.bit(Cmp.is_lt(_)),v,S.bit(False{})) : S.Value}
      %Equal.sym(S.Value,v,D.of(r),iv({==})) : {D.ends(root,finish(k),D.ret(True{},r,lc,1n),run(m)) == _ : S.Value}
      D.recorded(root,finish(k),r,lc,run(m),fc)

def bottom(+root: Bool,+rec: W.Slot,+i: Nat,+d: Nat,+b: W.Locals) -> W.Locals:
  saved(args(root,rec,i,d,b))

def deeper(d: Nat) -> Nat:
  S.sum(64n,d,1n)

def flag(+s: List<&2,Nat>,mask: Nat) -> Bool:
  Nat.is_eq(B.masked(64n,S.cell(s,5n),mask),0n)

def declaration(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+m: Use) ->
  {P.path(D.at(D.from(D.head(name(k))),D.ready(named(ys,q,g,j,s,loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)))),run(m))) ==
   look(flag(s,2n),flag(s,8n),Z.compare(S.cell(s,2n),0n),Nat.cmp(S.cell(s,2n),S.rows(xs)),
     Z.compare32(S.cell(S.row_at(xs,S.cell(s,2n)),7n),0n),
     D.ready(named(ys,q,g,j,s,loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)))),
     D.ready(typed(o,xs,p,h,S.cell(s,2n),named(ys,q,g,j,s,loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))))),
     P.path(W.leave(D.at(D.store(True{},2n),W.resume(query(k,record(xs,ys,r,p,h,q,g,o),L.link(S.row_at(xs,S.cell(s,2n)),8n),deeper(d),b,m),
       typed(o,xs,p,h,S.cell(s,2n),typed(o,xs,p,h,S.cell(s,2n),named(ys,q,g,j,s,loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)))))),run(m))))) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def kind(+n: List<&2,Nat>,x: Nat) -> Bool:
  Nat.is_eq(L.link(n,2n),x)

def op(+n: List<&2,Nat>,x: Nat) -> Bool:
  Nat.is_eq(S.cell(n,0n),x)

def numbers(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Use) ->
  {P.path(D.at(D.head(number(k)),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m))) ==
   D.pick(Bool.not(kind(n,12n)),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),D.ret(True{},Some{True{}},loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),1n)) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def prefixes(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Use) ->
  {P.path(D.at(D.head(prefix(k)),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m))) ==
   D.pick(Bool.not(kind(n,18n)),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),
     D.pick(op(n,22n),P.path(D.at(D.store(True{},1n),W.resume(query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,7n),deeper(d),b,m),loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m))),
       D.pick(Bool.not(op(n,48n)),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),
         P.path(D.at(D.store(True{},1n),W.resume(query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,7n),deeper(d),b,m),loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)))))) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def binaries(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Use) ->
  {P.path(D.at(D.head(binary(k)),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m))) ==
   D.pick(Bool.not(kind(n,19n)),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),
     P.path(D.at(D.after(D.head(binary(k))),W.resume(query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,7n),deeper(d),b,m),loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)))) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def names(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Use) ->
  {P.path(D.at(D.before(D.head(name(k))),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m))) ==
   D.pick(Bool.not(kind(n,17n)),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),D.pick(Cmp.is_lt(Z.compare32(S.cell(n,11n),0n)),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),
     D.inside(Nat.cmp(L.link(n,11n),S.rows(ys)),
       D.ready(named(ys,q,g,L.link(n,11n),S.row_at(ys,L.link(n,11n)),loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))))))) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def loads(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+m: Use) ->
  {P.path(D.at(D.before(loading(k)),D.ready(bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m))) ==
   D.inside(Nat.cmp(i,S.rows(xs)),D.ready(loaded(o,xs,p,h,i,S.row_at(xs,i),bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)))) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def guards(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+m: Use) ->
  {P.path(D.at(D.head(D.main(linked(k))),D.ready(bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m))) ==
   D.pick(Cmp.is_lt(Z.compare(i,0n)),D.ret(True{},Some{False{}},bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b),1n),
     D.pick(Cmp.is_le(Z.compare(d,64n)),D.jump(bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b),0n),D.ret(True{},Some{False{}},bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b),1n))) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def enters(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+m: Use) ->
  {D.see(root,D.at(linked(k),D.ready(args(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m))) == D.final(root,D.at(D.main(linked(k)),D.ready(bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m)),run(m)) : S.Value}:
  match root:
    case True{}: P.observe(D.at(linked(k),D.ready(args(True{},record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m)))
    case False{}: D.selected(D.at(linked(k),D.ready(args(False{},record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m)))

def second(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Use) ->
  {P.path(D.at(D.after(D.head(binary(k))),D.pushed(Some{True{}},loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m))) ==
   P.path(D.at(D.store(True{},1n),W.leave(D.at(W.End{},W.resume(query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,8n),deeper(d),b,m),loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m))),run(m))) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def operands(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Use,x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
             right: {Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,8n),deeper(d),b,m)) == D.of(y) : S.Value}) ->
  {P.path(D.at(D.after(D.head(binary(k))),D.pushed(x,loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m))) == D.ret(True{},D.together(x,y),loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),1n) : W.Flow}:
  match x:
    case None{}: {==}
    case Some{False{}}: {==}
    case Some{True{}}:
      +ls = loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))
      +f = query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,8n),deeper(d),b,m)
      +u = P.path(D.at(D.after(D.head(binary(k))),D.pushed(Some{True{}},ls),run(m)))
      +v = P.path(D.at(D.store(True{},1n),W.leave(D.at(W.End{},W.resume(f,ls),run(m))),run(m)))
      +w = P.path(D.at(D.store(True{},1n),W.leave(D.at(W.End{},D.pushed(y,ls),run(m))),run(m)))
      Equal.trans(W.Flow,u,v,D.ret(True{},y,ls,1n),second(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,m),
        Equal.trans(W.Flow,v,w,D.ret(True{},y,ls,1n),
          Path.block_at(D.store(True{},1n),D.at(W.End{},W.resume(f,ls),run(m)),D.at(W.End{},D.pushed(y,ls),run(m)),modulus(m),visits(m),D.answers(W.End{},f,ls,y,run(m),right)),
          D.last(y,ls,run(m))))

# Each test of the source follows the one in the emitted code.
def number_step(+root: Bool,+k: W.Code,+e: Bool,+ls: W.Locals,+m: Use,+v: S.Value,+frame: {W.get(ls,4n) == W.Saved{} : W.Slot},
                tail: {D.ends(root,prefix(k),D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,prefix(k),D.pick(Bool.not(e),D.jump(ls,0n),D.ret(True{},Some{True{}},ls,1n)),run(m)) == S.choose(S.bit(e),S.bit(True{}),v) : S.Value}:
  match e:
    case True{}: D.recorded(root,prefix(k),Some{True{}},ls,run(m),frame)
    case False{}: tail

def prefix_step(+root: Bool,+k: W.Code,+e: Bool,+a: Bool,+b: Bool,+r: Maybe<&2,Bool>,+ls: W.Locals,+m: Use,+v: S.Value,
                +frame: {W.get(ls,4n) == W.Saved{} : W.Slot},tail: {D.ends(root,binary(k),D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,binary(k),D.pick(Bool.not(e),D.jump(ls,0n),D.pick(a,D.ret(True{},r,ls,1n),D.pick(Bool.not(b),D.jump(ls,0n),D.ret(True{},r,ls,1n)))),run(m)) ==
   S.choose(L.both(D.policy(run(m)),S.bit(e),L.either(D.policy(run(m)),S.bit(a),S.bit(b))),D.of(r),v) : S.Value}:
  match e a b:
    case False{} _ _: tail
    case True{} True{} _: D.recorded(root,binary(k),r,ls,run(m),frame)
    case True{} False{} True{}: D.recorded(root,binary(k),r,ls,run(m),frame)
    case True{} False{} False{}: tail

def binary_step(+root: Bool,+k: W.Code,+e: Bool,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+ls: W.Locals,+m: Use,+v: S.Value,
                +frame: {W.get(ls,4n) == W.Saved{} : W.Slot},tail: {D.ends(root,name(k),D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,name(k),D.pick(Bool.not(e),D.jump(ls,0n),D.ret(True{},D.together(x,y),ls,1n)),run(m)) ==
   S.choose(S.bit(e),L.both(D.policy(run(m)),D.of(x),D.of(y)),v) : S.Value}:
  match e:
    case True{}:
      %D.conjunction(x,y,run(m)) : {D.ends(root,name(k),D.ret(True{},D.together(x,y),ls,1n),run(m)) == _ : S.Value}
      D.recorded(root,name(k),D.together(x,y),ls,run(m),frame)
    case False{}: tail

# The branch of a name, for any row of its symbol.
def behind(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+s: S.Value,+e: Nat,+m: Use) -> S.Value:
  +r = LR.record(xs,ys)
  +p = D.policy(run(m))
  S.seq(s,S.choose(L.constant(p,s,L.column(r,s,7n)),L.walk(n,p,r,S.widen32(L.column(r,s,8n)),S.word(e)),S.bit(False{})))

def name_step(+root: Bool,+k: W.Code,+e: Bool,+z: Cmp,+c: Cmp,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +s: List<&2,Nat>,+o: Nat,+la: W.Locals,+lb: W.Locals,+m: Use,+frame: {W.get(la,4n) == W.Saved{} : W.Slot},
              found: {D.ends(root,finish(k),D.at(D.from(D.head(name(k))),D.ready(lb),run(m)),run(m)) == behind(n,xs,ys,D.row(s),o,m) : S.Value}) ->
  {D.ends(root,finish(k),D.at(D.from(D.head(name(k))),D.pick(Bool.not(e),D.jump(la,0n),D.pick(Cmp.is_lt(z),D.jump(la,0n),D.inside(c,D.ready(lb)))),run(m)),run(m)) ==
   S.choose(L.both(D.policy(run(m)),S.bit(e),S.bit(Cmp.is_ge(z))),behind(n,xs,ys,S.within(Cmp.is_lt(c),D.row(s)),o,m),S.bit(False{})) : S.Value}:
  match e z c:
    case False{} _ _: nameless(root,k,la,m,frame)
    case True{} LT{} _: nameless(root,k,la,m,frame)
    case True{} EQ{} LT{}: found
    case True{} GT{} LT{}: found
    case True{} EQ{} EQ{}: D.fails(root,finish(k),run(m))
    case True{} EQ{} GT{}: D.fails(root,finish(k),run(m))
    case True{} GT{} EQ{}: D.fails(root,finish(k),run(m))
    case True{} GT{} GT{}: D.fails(root,finish(k),run(m))

def splits(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Use) ->
  {D.at(D.head(name(k)),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)) == D.at(D.from(D.head(name(k))),D.at(D.before(D.head(name(k))),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)),run(m)) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

def starts(root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+m: Use) ->
  {D.at(loading(k),D.ready(bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m)) == D.at(number(k),D.at(D.before(loading(k)),D.ready(bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m)),run(m)) : W.Flow}:
  match root o:
    case True{} Alone{}: {==}
    case True{} Beside{_,_,_}: {==}
    case True{} Wide{_,_,_}: {==}
    case False{} Alone{}: {==}
    case False{} Beside{_,_,_}: {==}
    case False{} Wide{_,_,_}: {==}

# What a nested call answers at a row, as the source computes it.
def value(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+e: Nat,+m: Use) -> S.Value:
  L.walk(n,D.policy(run(m)),LR.record(xs,ys),S.word(j),S.word(e))

def aimed(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+e: Nat,+m: Use,+r: Maybe<&2,Bool>,
          eq: {value(n,xs,ys,L.link(S.row_at(xs,j),8n),e,m) == D.of(r) : S.Value},on: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  {L.walk(n,D.policy(run(m)),LR.record(xs,ys),S.widen32(S.within(Nat.is_lt(j,S.rows(xs)),S.word(S.cell(S.row_at(xs,j),8n)))),S.word(e)) == D.of(r) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},on) :
    {L.walk(n,D.policy(run(m)),LR.record(xs,ys),S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,j),8n)))),S.word(e)) == D.of(r) : S.Value}
  eq

def found(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+j: Nat,+s: List<&2,Nat>,+f: Nat,+m: Use,+z: Maybe<&2,Bool>,
          ran: {Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),L.link(S.row_at(xs,S.cell(s,2n)),8n),deeper(d),b,m)) == D.of(z) : S.Value},
          eq: {value(f,xs,ys,L.link(S.row_at(xs,S.cell(s,2n)),8n),deeper(d),m) == D.of(z) : S.Value}) ->
  {D.ends(root,finish(k),D.at(D.from(D.head(name(k))),D.ready(named(ys,q,g,j,s,loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)))),run(m)),run(m)) == behind(f,xs,ys,D.row(s),deeper(d),m) : S.Value}:
  +t = S.cell(s,2n)
  +la = named(ys,q,g,j,s,loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)))
  +lb = typed(o,xs,p,h,t,la)
  +lc = typed(o,xs,p,h,t,lb)
  +x = S.cell(S.row_at(xs,t),7n)
  +c = Nat.cmp(t,S.rows(xs))
  +a = Z.compare(t,0n)
  +y = Z.compare32(x,0n)
  +call = query(k,record(xs,ys,r,p,h,q,g,o),L.link(S.row_at(xs,t),8n),deeper(d),b,m)
  +start = D.at(D.from(D.head(name(k))),D.ready(la),run(m))
  +path = look(flag(s,2n),flag(s,8n),a,c,y,D.ready(la),D.ready(lb),D.ret(True{},z,lc,1n))
  +v = L.walk(f,D.policy(run(m)),LR.record(xs,ys),S.widen32(S.within(Nat.is_lt(t,S.rows(xs)),S.word(S.cell(S.row_at(xs,t),8n)))),S.word(deeper(d)))
  %Equal.sym(S.Value,D.ends(root,finish(k),start,run(m)),D.ends(root,finish(k),path,run(m)),
    D.moved(root,finish(k),start,path,run(m),
      %D.twice(call,lc,z,run(m),ran) : {P.path(start) == look(flag(s,2n),flag(s,8n),a,c,y,D.ready(la),D.ready(lb),_) : W.Flow}
      declaration(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,j,s,m))) :
    {_ == behind(f,xs,ys,D.row(s),deeper(d),m) : S.Value}
  looks(root,k,flag(s,2n),flag(s,8n),a,c,y,x,v,z,la,lb,lc,m,{==},{==},{==},{==},on => aimed(f,xs,ys,t,deeper(d),m,z,eq,on))

def boolean(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: S.Value,+d: S.Value,+m: Use) ->
  D.Binary(L.walk(n,D.policy(run(m)),LR.record(xs,ys),i,d)):
  match n:
    case 0n: D.given(i,S.seq(d,S.Fault{}),D.given(d,S.Fault{},Unit{}))
    case 1n+ +k:
      +p = D.policy(run(m))
      +r = LR.record(xs,ys)
      +e = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +x = L.walk(k,p,r,L.child(v,7n),e)
      +y = L.walk(k,p,r,L.child(v,8n),e)
      +z = L.walk(k,p,r,S.widen32(L.column(r,s,8n)),e)
      +kind = L.child(v,2n)
      +op = S.member(v,0n)
      +cond = L.constant(p,s,L.column(r,s,7n))
      +deep = S.choose(cond,z,S.bit(False{}))
      +sym = L.both(p,L.equals(p,kind,17n),S.binary(S.SignedGe32{},p,S.member(v,11n),S.word(0n)))
      +a4 = S.choose(sym,S.seq(s,deep),S.bit(False{}))
      +a3 = S.choose(L.equals(p,kind,19n),L.both(p,x,y),a4)
      +c2 = L.both(p,L.equals(p,kind,18n),L.either(p,L.equals(p,op,22n),L.equals(p,op,48n)))
      +a2 = S.choose(c2,x,a3)
      +a1 = S.choose(L.equals(p,kind,12n),S.bit(True{}),a2)
      +stop = L.either(p,S.binary(S.SignedLt{},p,i,S.word(0n)),S.binary(S.SignedGt{},p,d,S.word(64n)))
      D.given(i,S.seq(d,S.choose(stop,S.bit(False{}),S.seq(v,a1))),D.given(d,S.choose(stop,S.bit(False{}),S.seq(v,a1)),
        D.either(stop,S.bit(False{}),S.seq(v,a1),Unit{},D.given(v,a1,
          D.either(L.equals(p,kind,12n),S.bit(True{}),a2,Unit{},D.either(c2,x,a3,boolean(k,xs,ys,L.child(v,7n),e,m),
            D.either(L.equals(p,kind,19n),L.both(p,x,y),a4,D.joined(p,x,y,boolean(k,xs,ys,L.child(v,7n),e,m),boolean(k,xs,ys,L.child(v,8n),e,m)),
              D.either(sym,S.seq(s,deep),S.bit(False{}),D.given(s,deep,
                D.either(cond,z,S.bit(False{}),boolean(k,xs,ys,S.widen32(L.column(r,s,8n)),e,m),Unit{})),Unit{}))))))))

def reply(+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+e: Nat,+m: Use) -> Maybe<&2,Bool>:
  S.predicate(value(f,xs,ys,j,e,m))

def replies(+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+e: Nat,+m: Use) ->
  {D.of(reply(f,xs,ys,j,e,m)) == value(f,xs,ys,j,e,m) : S.Value}:
  D.kept(value(f,xs,ys,j,e,m),boolean(f,xs,ys,S.word(j),S.word(e),m))

def named_value(+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+e: Nat,+m: Use) -> S.Value:
  S.choose(L.both(D.policy(run(m)),S.bit(kind(n,17n)),S.bit(Cmp.is_ge(Z.compare32(S.cell(n,11n),0n)))),
    behind(f,xs,ys,S.within(Nat.is_lt(L.link(n,11n),S.rows(ys)),D.row(S.row_at(ys,L.link(n,11n)))),e,m),S.bit(False{}))

def binary_value(+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+e: Nat,+m: Use,+x: S.Value,y: S.Value) -> S.Value:
  S.choose(S.bit(kind(n,19n)),L.both(D.policy(run(m)),x,y),named_value(f,xs,ys,n,e,m))

def prefix_value(+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: List<&2,Nat>,+e: Nat,+m: Use,+x: S.Value,y: S.Value) -> S.Value:
  S.choose(L.both(D.policy(run(m)),S.bit(kind(n,18n)),L.either(D.policy(run(m)),S.bit(op(n,22n)),S.bit(op(n,48n)))),x,binary_value(f,xs,ys,n,e,m,x,y))

def behind_name(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+f: Nat,+m: Use,+z: Maybe<&2,Bool>,
                ran: {Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(n,11n)),2n)),8n),deeper(d),b,m)) == D.of(z) : S.Value},
                eq: {value(f,xs,ys,L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(n,11n)),2n)),8n),deeper(d),m) == D.of(z) : S.Value}) ->
  {D.ends(root,finish(k),D.at(D.head(name(k)),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)),run(m)) == named_value(f,xs,ys,n,deeper(d),m) : S.Value}:
  +j = L.link(n,11n)
  +s = S.row_at(ys,j)
  +ls = loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))
  +lb = named(ys,q,g,j,s,ls)
  +c = Nat.cmp(j,S.rows(ys))
  +w = Z.compare32(S.cell(n,11n),0n)
  +tail = D.from(D.head(name(k)))
  +f0 = D.at(D.before(D.head(name(k))),D.ready(ls),run(m))
  +path = D.pick(Bool.not(kind(n,17n)),D.jump(ls,0n),D.pick(Cmp.is_lt(w),D.jump(ls,0n),D.inside(c,D.ready(lb))))
  %Equal.sym(W.Flow,D.at(D.head(name(k)),D.ready(ls),run(m)),D.at(tail,f0,run(m)),splits(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,m)) :
    {D.ends(root,finish(k),_,run(m)) == named_value(f,xs,ys,n,deeper(d),m) : S.Value}
  %Equal.sym(S.Value,D.ends(root,finish(k),D.at(tail,f0,run(m)),run(m)),D.ends(root,finish(k),D.at(tail,path,run(m)),run(m)),
    D.move(root,finish(k),D.at(tail,f0,run(m)),D.at(tail,path,run(m)),run(m),
      P.exec_at(tail,f0,modulus(m),visits(m),path,names(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,m)))) :
    {_ == named_value(f,xs,ys,n,deeper(d),m) : S.Value}
  name_step(root,k,kind(n,17n),w,c,f,xs,ys,s,deeper(d),ls,lb,m,{==},
    found(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,j,s,f,m,z,ran,eq))

def behind_binary(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+f: Nat,+m: Use,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
                  left: {Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,7n),deeper(d),b,m)) == D.of(x) : S.Value},right: {Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,8n),deeper(d),b,m)) == D.of(y) : S.Value},
                  tail: {D.ends(root,name(k),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),run(m)) == named_value(f,xs,ys,n,deeper(d),m) : S.Value}) ->
  {D.ends(root,name(k),D.at(D.head(binary(k)),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)),run(m)) == binary_value(f,xs,ys,n,deeper(d),m,D.of(x),D.of(y)) : S.Value}:
  +ls = loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))
  +start = D.at(D.head(binary(k)),D.ready(ls),run(m))
  +path = D.pick(Bool.not(kind(n,19n)),D.jump(ls,0n),D.ret(True{},D.together(x,y),ls,1n))
  +call = query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,7n),deeper(d),b,m)
  +two = D.after(D.head(binary(k)))
  both = Equal.trans(W.Flow,P.path(D.at(two,W.resume(call,ls),run(m))),P.path(D.at(two,D.pushed(x,ls),run(m))),D.ret(True{},D.together(x,y),ls,1n),
    D.answers(two,call,ls,x,run(m),left),operands(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,m,x,y,right))
  %Equal.sym(S.Value,D.ends(root,name(k),start,run(m)),D.ends(root,name(k),path,run(m)),
    D.moved(root,name(k),start,path,run(m),
      %both : {P.path(start) == D.pick(Bool.not(kind(n,19n)),D.jump(ls,0n),_) : W.Flow} binaries(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,m))) :
    {_ == binary_value(f,xs,ys,n,deeper(d),m,D.of(x),D.of(y)) : S.Value}
  binary_step(root,k,kind(n,19n),x,y,ls,m,named_value(f,xs,ys,n,deeper(d),m),{==},tail)

def behind_prefix(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+f: Nat,+m: Use,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
                  left: {Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,7n),deeper(d),b,m)) == D.of(x) : S.Value},
                  tail: {D.ends(root,binary(k),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),run(m)) == binary_value(f,xs,ys,n,deeper(d),m,D.of(x),D.of(y)) : S.Value}) ->
  {D.ends(root,binary(k),D.at(D.head(prefix(k)),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)),run(m)) == prefix_value(f,xs,ys,n,deeper(d),m,D.of(x),D.of(y)) : S.Value}:
  +ls = loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))
  +start = D.at(D.head(prefix(k)),D.ready(ls),run(m))
  +a = Bool.not(kind(n,18n))
  +u = op(n,22n)
  +w = Bool.not(op(n,48n))
  +path = D.pick(a,D.jump(ls,0n),D.pick(u,D.ret(True{},x,ls,1n),D.pick(w,D.jump(ls,0n),D.ret(True{},x,ls,1n))))
  +call = query(k,record(xs,ys,r,p,h,q,g,o),L.link(n,7n),deeper(d),b,m)
  %Equal.sym(S.Value,D.ends(root,binary(k),start,run(m)),D.ends(root,binary(k),path,run(m)),
    D.moved(root,binary(k),start,path,run(m),
      %D.once(call,ls,x,run(m),left) : {P.path(start) == D.pick(a,D.jump(ls,0n),D.pick(u,_,D.pick(w,D.jump(ls,0n),_))) : W.Flow}
      prefixes(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,m))) :
    {_ == prefix_value(f,xs,ys,n,deeper(d),m,D.of(x),D.of(y)) : S.Value}
  prefix_step(root,k,kind(n,18n),u,op(n,48n),x,ls,m,binary_value(f,xs,ys,n,deeper(d),m,D.of(x),D.of(y)),{==},tail)

def behind_number(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+m: Use,+v: S.Value,
                  tail: {D.ends(root,prefix(k),D.jump(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),0n),run(m)) == v : S.Value}) ->
  {D.ends(root,prefix(k),D.at(D.head(number(k)),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)),run(m)) == S.choose(S.bit(kind(n,12n)),S.bit(True{}),v) : S.Value}:
  +ls = loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))
  +start = D.at(D.head(number(k)),D.ready(ls),run(m))
  +path = D.pick(Bool.not(kind(n,12n)),D.jump(ls,0n),D.ret(True{},Some{True{}},ls,1n))
  %Equal.sym(S.Value,D.ends(root,prefix(k),start,run(m)),D.ends(root,prefix(k),path,run(m)),
    D.moved(root,prefix(k),start,path,run(m),numbers(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,m))) :
    {_ == S.choose(S.bit(kind(n,12n)),S.bit(True{}),v) : S.Value}
  number_step(root,k,kind(n,12n),ls,m,v,{==},tail)

# A nested call agrees with the source at every row.
def Agrees(+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+f: Nat,+m: Use) -> Type:
  @+j: Nat -> {Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),j,deeper(d),b,m)) == value(f,xs,ys,j,deeper(d),m) : S.Value}

def reading(+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+f: Nat,+m: Use,+j: Nat,ih: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m)) ->
  {Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),j,deeper(d),b,m)) == D.of(reply(f,xs,ys,j,deeper(d),m)) : S.Value}:
  +v = value(f,xs,ys,j,deeper(d),m)
  Equal.trans(S.Value,Out.exact(query(k,record(xs,ys,r,p,h,q,g,o),j,deeper(d),b,m)),v,D.of(reply(f,xs,ys,j,deeper(d),m)),ih(j),
    Equal.sym(S.Value,D.of(reply(f,xs,ys,j,deeper(d),m)),v,replies(f,xs,ys,j,deeper(d),m)))

def at_row(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+n: List<&2,Nat>,+f: Nat,+m: Use,
           ia: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m),ib: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m),
           ic: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m),ie: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m)) ->
  {D.final(root,D.at(number(k),D.ready(loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))),run(m)),run(m)) == L.rest(f,D.policy(run(m)),LR.record(xs,ys),S.word(deeper(d)),D.row(n)) : S.Value}:
  +e = deeper(d)
  +j7 = L.link(n,7n)
  +j8 = L.link(n,8n)
  +j3 = L.link(S.row_at(xs,S.cell(S.row_at(ys,L.link(n,11n)),2n)),8n)
  +x = reply(f,xs,ys,j7,e,m)
  +y = reply(f,xs,ys,j8,e,m)
  +z = reply(f,xs,ys,j3,e,m)
  +ls = loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))
  %replies(f,xs,ys,j7,e,m) : {D.final(root,D.at(number(k),D.ready(ls),run(m)),run(m)) ==
    S.choose(S.bit(kind(n,12n)),S.bit(True{}),prefix_value(f,xs,ys,n,e,m,_,value(f,xs,ys,j8,e,m))) : S.Value}
  %replies(f,xs,ys,j8,e,m) : {D.final(root,D.at(number(k),D.ready(ls),run(m)),run(m)) ==
    S.choose(S.bit(kind(n,12n)),S.bit(True{}),prefix_value(f,xs,ys,n,e,m,D.of(x),_)) : S.Value}
  behind_number(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,m,prefix_value(f,xs,ys,n,e,m,D.of(x),D.of(y)),
    behind_prefix(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,f,m,x,y,reading(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m,j7,ia),
      behind_binary(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,f,m,x,y,reading(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m,j7,ib),
        reading(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m,j8,ic),
        behind_name(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,f,m,z,reading(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m,j3,ie),
          Equal.sym(S.Value,D.of(z),value(f,xs,ys,j3,e,m),replies(f,xs,ys,j3,e,m))))))

def bounded(+root: Bool,+k: W.Code,+c: Cmp,+ls: W.Locals,+n: List<&2,Nat>,+f: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+e: Nat,+m: Use,
            ok: {D.final(root,D.at(number(k),D.ready(ls),run(m)),run(m)) == L.rest(f,D.policy(run(m)),LR.record(xs,ys),S.word(e),D.row(n)) : S.Value}) ->
  {D.final(root,D.at(number(k),D.inside(c,D.ready(ls)),run(m)),run(m)) == L.rest(f,D.policy(run(m)),LR.record(xs,ys),S.word(e),S.within(Cmp.is_lt(c),D.row(n))) : S.Value}:
  match c:
    case LT{}: ok
    case EQ{}: D.nothing(root,run(m))
    case GT{}: D.nothing(root,run(m))

def guard_step(+root: Bool,+k: W.Code,+a: Bool,+c: Cmp,+ls: W.Locals,+m: Use,+v: S.Value,+frame: {W.get(ls,4n) == W.Saved{} : W.Slot},
               tail: {D.ends(root,loading(k),D.jump(ls,0n),run(m)) == v : S.Value}) ->
  {D.ends(root,loading(k),D.pick(a,D.ret(True{},Some{False{}},ls,1n),D.pick(Cmp.is_le(c),D.jump(ls,0n),D.ret(True{},Some{False{}},ls,1n))),run(m)) ==
   S.choose(L.either(D.policy(run(m)),S.bit(a),S.bit(Cmp.is_gt(c))),S.bit(False{}),v) : S.Value}:
  match a c:
    case True{} _: D.recorded(root,loading(k),Some{False{}},ls,run(m),frame)
    case False{} LT{}: tail
    case False{} EQ{}: tail
    case False{} GT{}: D.recorded(root,loading(k),Some{False{}},ls,run(m),frame)

# One call, given that its nested calls agree.
def level(+root: Bool,+k: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
                +i: Nat,+d: Nat,+b: W.Locals,+f: Nat,+m: Use,
          ia: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m),ib: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m),
          ic: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m),ie: Agrees(k,xs,ys,r,p,h,q,g,o,i,d,b,f,m)) ->
  {D.see(root,D.at(linked(k),D.ready(args(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m))) == value(1n+f,xs,ys,i,d,m) : S.Value}:
  +e = deeper(d)
  +a = bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b)
  +n = S.row_at(xs,i)
  +ls = loaded(o,xs,p,h,i,n,bottom(root,record(xs,ys,r,p,h,q,g,o),i,d,b))
  +c = Nat.cmp(i,S.rows(xs))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +top = Z.compare(d,64n)
  +v = L.rest(f,D.policy(run(m)),LR.record(xs,ys),S.word(e),S.within(Cmp.is_lt(c),D.row(n)))
  +open = D.at(D.head(D.main(linked(k))),D.ready(a),run(m))
  +path = D.pick(neg,D.ret(True{},Some{False{}},a,1n),D.pick(Cmp.is_le(top),D.jump(a,0n),D.ret(True{},Some{False{}},a,1n)))
  +f0 = D.at(D.before(loading(k)),D.ready(a),run(m))
  %Equal.sym(S.Value,D.see(root,D.at(linked(k),D.ready(args(root,record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m))),D.final(root,D.at(D.main(linked(k)),D.ready(a),run(m)),run(m)),
    enters(root,k,xs,ys,r,p,h,q,g,o,i,d,b,m)) : {_ == value(1n+f,xs,ys,i,d,m) : S.Value}
  %Equal.sym(S.Value,D.ends(root,loading(k),open,run(m)),D.ends(root,loading(k),path,run(m)),
    D.moved(root,loading(k),open,path,run(m),guards(root,k,xs,ys,r,p,h,q,g,o,i,d,b,m))) : {_ == value(1n+f,xs,ys,i,d,m) : S.Value}
  guard_step(root,k,neg,top,a,m,v,{==},
    %Equal.sym(W.Flow,D.at(loading(k),D.ready(a),run(m)),D.at(number(k),f0,run(m)),starts(root,k,xs,ys,r,p,h,q,g,o,i,d,b,m)) : {D.final(root,_,run(m)) == v : S.Value}
    %Equal.sym(S.Value,D.final(root,D.at(number(k),f0,run(m)),run(m)),D.final(root,D.at(number(k),D.inside(c,D.ready(ls)),run(m)),run(m)),
      D.go(root,number(k),f0,D.inside(c,D.ready(ls)),run(m),loads(root,k,xs,ys,r,p,h,q,g,o,i,d,b,m))) : {_ == v : S.Value}
    bounded(root,k,c,ls,n,f,xs,ys,e,m,at_row(root,k,xs,ys,r,p,h,q,g,o,i,d,b,n,f,m,ia,ib,ic,ie)))

def nested(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+o: Other,
           +i: Nat,+d: Nat,+b: W.Locals,+m: Use) ->
  {Out.exact(D.at(child(n,visits(m)),D.ready(args(False{},record(xs,ys,r,p,h,q,g,o),i,d,b)),run(m))) == value(n,xs,ys,i,d,m) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +f:
      level(False{},child(f,visits(m)),xs,ys,r,p,h,q,g,o,i,d,b,f,m,
        +j => nested(f,xs,ys,r,p,h,q,g,o,j,deeper(d),W.shared(b),m),+j => nested(f,xs,ys,r,p,h,q,g,o,j,deeper(d),W.shared(b),m),
        +j => nested(f,xs,ys,r,p,h,q,g,o,j,deeper(d),W.shared(b),m),+j => nested(f,xs,ys,r,p,h,q,g,o,j,deeper(d),W.shared(b),m))
