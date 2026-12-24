import Base
import ./Bits.bend as B
import ./CacheFrame.bend as A
import ./CacheRound.bend as C
import ./HashFrame.bend as F
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./FieldWords.bend as M
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeCode.bend as O
import ./SpongeReply.bend as Reply
import ./SpongeStage.bend as Stage
import ./SpongeWhole.bend as Whole
import ./Token.bend as K
import ./Wasm.bend as W

# The temporaries that the hash word of a number leaves behind. The code
# after it reads none of them, so their values stay parameters.
type Temps is Data:
  Temps{z: Nat, m: Nat, n: Nat, u1: Nat, u2: Nat, u3: Nat, u4: Nat, u5: Nat, u6: Nat, u7: Nat, u8: Nat, u9: Nat, u10: Nat, u11: Nat,
    v1: Nat, v2: Nat, v3: Nat, v4: Nat, v5: Nat, v6: Nat, v7: Nat, v8: Nat, v9: Nat, v10: Nat, v11: Nat}

def rest(+e: M.Entry,+x: Nat,t: Temps) -> W.Locals:
  match t:
    case Temps{+z,+m,+n,+u1,+u2,+u3,+u4,+u5,+u6,+u7,+u8,+u9,+u10,+u11,+v1,+v2,+v3,+v4,+v5,+v6,+v7,+v8,+v9,+v10,+v11}:
      F.closed(M.site(M.Numbered{}),M.owner(e),M.cells(e),m,n,
        M.both(M.Numbered{},e,x,z,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11))

def at(ls: W.Locals,h: H.State) -> W.Flow: F.flow(ls,h)

def naming() -> W.Code: O.back(38n,M.loading())
def found() -> W.Code: A.body(naming())
def inner() -> W.Code: A.body(O.back(39n,found()))

# A branch out of a block skips what is left of it.
def split(+code: W.Code,b: Bool,+ls: W.Locals,+st: W.State,+on: W.Flow,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(code,W.Fork{b,W.Jump{0n,ls,st},on},m,l,u)) == Bool.pick(W.Flow,b,W.Jump{0n,ls,st},P.path(W.limited_in(code,on,m,l,u))) : W.Flow}:
  match b:
    case True{}:
      +off : W.Flow = W.Jump{0n,ls,st}
      %Equal.sym(W.Flow,W.limited_in(code,W.Fork{True{},off,on},m,l,u),W.Fork{True{},W.limited_in(code,off,m,l,u),W.limited_in(code,on,m,l,u)},
          P.split_limit(code,True{},off,on,m,u,l)) : {P.path(_) == off : W.Flow}
      %Equal.sym(W.Flow,W.limited_in(code,off,m,l,u),off,Whole.skipped(code,0n,ls,st,m,l,u)) : {P.path(_) == off : W.Flow}
      {==}
    case False{}:
      +off : W.Flow = W.Jump{0n,ls,st}
      %Equal.sym(W.Flow,W.limited_in(code,W.Fork{False{},off,on},m,l,u),W.Fork{False{},W.limited_in(code,off,m,l,u),W.limited_in(code,on,m,l,u)},
          P.split_limit(code,False{},off,on,m,u,l)) : {P.path(_) == P.path(W.limited_in(code,on,m,l,u)) : W.Flow}
      {==}

def state(h: H.State) -> W.State: W.Editing{W.Saved{},F.cells(h)}

# A field with a canonical number is done after its first word.
def asked(+e: M.Entry,+x: Nat,+t: Temps,+h: H.State,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(4n,found(),tail),at(rest(e,x,t),h),m,l,u)) ==
   P.path(W.limited_in(tail,W.Fork{Cmp.is_ge(Z.compare(x,0n)),W.Jump{0n,rest(e,x,t),state(h)},at(rest(e,x,t),h)},m,l,u)) : W.Flow}:
  match e t h:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{f,g,o,i,j},n,r,s,d0,d1,d2,d3} Temps{z,m1,n1,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11} H.Hash{a,b,c,d,k}: {==}

def nodes(e: M.Entry) -> List<&2,List<&2,Nat>>:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},h,i,r,p,d0,d1,d2,d3}: xs
def tokens(e: M.Entry) -> List<&2,List<&2,Nat>>:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},h,i,r,p,d0,d1,d2,d3}: ys
def text(e: M.Entry) -> List<&2,Nat>:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},h,i,r,p,d0,d1,d2,d3}: zs
def id(e: M.Entry) -> Nat:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},h,i,r,p,d0,d1,d2,d3}: i

def named(+e: M.Entry) -> Nat: L.wide(S.cell(S.row_at(nodes(e),id(e)),3n))

# A table read checks the row number once more, as a word.
def gate(+c: Cmp,f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(c),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(c),f,W.Trap{}))

def node_read(e: M.Entry,y: Nat,ls: W.Locals) -> W.Locals:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},h,i,r,p,d0,d1,d2,d3}:
      A.put(W.SetAt{3n,W.Rows{d0,64n,W.Column{20n,3n,W.Dword{},W.Unknown{}},xs},ls},3n,y)

# The locals inside the block that reads the text.
def inside(+e: M.Entry,+x: Nat,+y: Nat,+t: Temps) -> W.Locals: node_read(e,y,rest(e,x,t))

def looked(+e: M.Entry,+x: Nat,+t: Temps,+h: H.State,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(35n,O.back(4n,found()),tail),at(rest(e,x,t),h),m,l,u)) ==
   gate(Nat.cmp(id(e),S.rows(nodes(e))),P.path(W.limited_in(tail,at(inside(e,x,named(e),t),h),m,l,u))) : W.Flow}:
  match e t h:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{f,g,o,i,j},n,r,s,d0,d1,d2,d3} Temps{z,m1,n1,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11} H.Hash{a,b,c,d,k}: {==}

def negative(+e: M.Entry,+x: Nat,+y: Nat,+t: Temps,+h: H.State,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(4n,inner(),tail),at(inside(e,x,y,t),h),m,l,u)) ==
   P.path(W.limited_in(tail,W.Fork{Cmp.is_lt(Z.compare(y,0n)),W.Jump{0n,inside(e,x,y,t),state(h)},at(inside(e,x,y,t),h)},m,l,u)) : W.Flow}:
  match e t h:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{f,g,o,i,j},n,r,s,d0,d1,d2,d3} Temps{z,m1,n1,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11} H.Hash{a,b,c,d,k}: {==}

def beyond(+e: M.Entry,+x: Nat,+y: Nat,+t: Temps,+h: H.State,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(15n,O.back(4n,inner()),tail),at(inside(e,x,y,t),h),m,l,u)) ==
   P.path(W.limited_in(tail,W.Fork{Cmp.is_ge(Z.compare(y,S.rows(tokens(e)))),W.Jump{0n,inside(e,x,y,t),state(h)},at(inside(e,x,y,t),h)},m,l,u)) : W.Flow}:
  match e t h:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{f,g,o,i,j},n,r,s,d0,d1,d2,d3} Temps{z,m1,n1,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11} H.Hash{a,b,c,d,k}: {==}

def token_table(e: M.Entry,ls: W.Locals) -> W.Locals:
  match e:
    case M.Inputs{M.Tables{xs,ys,zs,cs},h,i,r,p,d0,d1,d2,d3}:
      W.SetAt{4n,W.Rows{d1,32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}},ys},ls}

def fetched(+e: M.Entry,+x: Nat,+y: Nat,+t: Temps,+h: H.State,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(17n,O.back(19n,inner()),tail),at(inside(e,x,y,t),h),m,l,u)) ==
   P.path(W.limited_in(tail,W.Fork{Cmp.is_ge(Nat.cmp(y,S.rows(tokens(e)))),W.Trap{},at(token_table(e,inside(e,x,y,t)),h)},m,l,u)) : W.Flow}:
  match e t h:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{f,g,o,i,j},n,r,s,d0,d1,d2,d3} Temps{z,m1,n1,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11} H.Hash{a,b,c,d,k}: {==}

def row(+e: M.Entry,+y: Nat) -> List<&2,Nat>: S.row_at(tokens(e),y)

# The token's two text positions and the text that the record holds.
def positions(e: M.Entry,+y: Nat,ls: W.Locals) -> W.Locals:
  match e:
    case M.Inputs{M.Tables{xs,+ys,+zs,cs},h,i,r,p,d0,+d1,d2,d3}:
      A.put(A.put(W.SetAt{3n,W.Packed{d2,S.count(zs),zs},W.SetAt{16n,W.Record{Nat.add(d1,Nat.mul(y,32n)),0n,
        W.RowData{32n,W.Cell{8n,W.Full32{S.cell(S.row_at(ys,y),1n)},W.Cell{12n,W.Full32{S.cell(S.row_at(ys,y),2n)},W.Unknown{}}}}},
        W.SetAt{4n,W.Rows{d1,32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}},ys},ls}}},
        4n,K.start(S.row_at(ys,y))),5n,K.stop(S.row_at(ys,y)))

def reading(+e: M.Entry,+x: Nat,+y: Nat,+t: Temps) -> W.Locals: positions(e,y,inside(e,x,y,t))

# The stack of the coming call, where the text joins the hash address.
def waiting(e: M.Entry,ls: W.Locals,h: H.State) -> W.Flow:
  match e:
    case M.Inputs{ts,h0,i,r,p,d0,d1,d2,d3}:
      W.Run{ls,W.Push{W.Mutable{p,0n,F.cells(h0)},W.EmptyStack{}},state(h)}

def outside(r: List<&2,Nat>,+n: Nat) -> Bool:
  +r = r
  Bool.or(W.greater(K.start(r),K.stop(r)),W.greater(K.stop(r),n))

def spanned(+e: M.Entry,+x: Nat,+y: Nat,+t: Temps,+h: H.State,+tail: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(58n,O.back(36n,inner()),tail),at(token_table(e,inside(e,x,y,t)),h),m,l,u)) ==
   Bool.pick(W.Flow,Nat.is_lt(y,S.rows(tokens(e))),P.path(W.limited_in(tail,W.Fork{outside(row(e,y),S.count(text(e))),W.Trap{},
     waiting(e,reading(e,x,y,t),h)},m,l,u)),W.Trap{}) : W.Flow}:
  match e t h:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{f,g,o,i,j},n,r,s,d0,d1,d2,d3} Temps{z,m1,n1,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11} H.Hash{a,b,c,d,k}: {==}

# The callee sees only the bytes between the two positions, at the address
# where they start. It gets the current hash.
def joined(e: M.Entry,+s: Nat,+n: Nat,h: H.State) -> W.Flow:
  match e h:
    case M.Inputs{M.Tables{xs,ys,zs,cs},h0,i,r,p,d0,d1,d2,d3} H.Hash{+a,+b,+c,+d,+k}:
      W.Run{W.SetAt{1n,W.Packed{Nat.add(d2,s),n,S.take_bytes(n,S.drop_bytes(s,zs))},
        W.SetAt{0n,W.Mutable{p,0n,F.cells(H.Hash{a,b,c,d,k})},W.BaseLocals{}}},W.EmptyStack{},state(H.Hash{a,b,c,d,k})}

def called(+e: M.Entry,+x: Nat,+y: Nat,+t: Temps,+h: H.State,+i0: W.Immediate,+body: W.Code,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(O.front(12n,O.back(94n,inner()),W.Call{i0,2n,body,W.End{}}),waiting(e,reading(e,x,y,t),h),m,l,u)) ==
   Bool.pick(W.Flow,Nat.is_le(Nat.add(K.start(row(e,y)),S.difference(64n,K.stop(row(e,y)),K.start(row(e,y)))),S.count(text(e))),
     P.path(W.limited_in(W.End{},W.resume(W.limited_in(body,
       joined(e,K.start(row(e,y)),S.difference(64n,K.stop(row(e,y)),K.start(row(e,y))),h),m,l,u),reading(e,x,y,t)),m,l,u)),W.Trap{}) : W.Flow}:
  match e t h:
    case M.Inputs{M.Tables{xs,ys,zs,cs},H.Hash{f,g,o,i,j},n,r,s,d0,d1,d2,d3} Temps{z,m1,n1,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11} H.Hash{a,b,c,d,k}: {==}
