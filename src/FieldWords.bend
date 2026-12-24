import Base
import ./CacheFrame.bend as A
import ./Bits.bend as B
import ./CacheRound.bend as C
import ./HashFrame.bend as F
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeCode.bend as O
import ./SpongeStage.bend as Stage
import ./Target.bend as Target
import ./Wasm.bend as W

# The optimizer inlined the hash word at two places: the marker of a
# field outside the table, and the number of any other field.
type Place is Data:
  Marked{}
  Numbered{}

def site(p: Place) -> F.Site:
  match p:
    case Marked{}: F.Uses{16n,15n,3n,3n,3n}
    case Numbered{}: F.Uses{16n,5n,5n,9n,4n}

def root() -> W.Code: A.body(Target.code())
def choice() -> W.Code: A.body(root())
def test() -> W.Code: A.body(choice())
def marking() -> W.Code: O.back(1n,choice())
def loading() -> W.Code: O.back(1n,root())

# Number of instructions before the round inside each inlined word.
def lead(p: Place) -> Nat:
  match p:
    case Marked{}: 23n
    case Numbered{}: 21n

def content(p: Place) -> W.Code:
  match p:
    case Marked{}: A.body(O.back(8n,marking()))
    case Numbered{}: A.body(O.back(37n,loading()))

def round(+p: Place) -> W.Code: A.body(A.after(lead(p),content(p)))
def close(+p: Place) -> W.Code: A.after(1n+lead(p),content(p))

def item(p: Place,x: Nat) -> H.Item:
  match p:
    case Marked{}: H.Ones{}
    case Numbered{}: H.Cell{x}

type Tables is Data:
  Tables{nodes: List<&2,List<&2,Nat>>, tokens: List<&2,List<&2,Nat>>, text: List<&2,Nat>, canon: List<&2,List<&2,Nat>>}

# Every input of the function. Memory outside the hash stays in the
# parameters, so later table reads do not depend on the first word.
type Entry is Data:
  Inputs{tables: Tables, hash: H.State, id: Nat, record: Nat, parent: Nat, d0: Nat, d1: Nat, d2: Nat, d3: Nat}

def params(e: Entry) -> W.Locals:
  match e:
    case Inputs{Tables{xs,ys,+zs,cs},h,i,r,p,d0,d1,d2,d3}:
      W.SetAt{2n,W.Long{i},W.SetAt{1n,W.Mutable{p,0n,F.cells(h)},W.SetAt{0n,W.Record{r,0n,
        W.Cell{4n,W.Rows{d0,64n,W.Column{20n,3n,W.Dword{},W.Unknown{}},xs},
        W.Cell{36n,W.Rows{d1,32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}},ys},
        W.Cell{44n,W.Packed{d2,S.count(zs),zs},
        W.Cell{116n,W.Rows{d3,4n,W.Column{0n,0n,W.Dword{},W.Unknown{}},cs},W.Unknown{}}}}}},W.BaseLocals{}}}}

def owner(e: Entry) -> Nat:
  match e:
    case Inputs{t,h,i,r,p,d0,d1,d2,d3}: p

def cells(e: Entry) -> W.Slot:
  match e:
    case Inputs{t,h,i,r,p,d0,d1,d2,d3}: F.cells(h)

def started(e: Entry) -> H.State:
  match e:
    case Inputs{t,h,i,r,p,d0,d1,d2,d3}: h

def given(q: Place,+x: Nat,+e: Entry) -> W.Locals:
  match q e:
    case Marked{} _: A.address(params(e),16n,owner(e),0n,cells(e))
    case Numbered{} Inputs{Tables{+xs,+ys,+zs,+cs},+h,+i,+r,+p,+d0,+d1,+d2,+d3}:
      A.put(A.address(A.put(W.SetAt{3n,W.Rows{d3,4n,W.Column{0n,0n,W.Dword{},W.Unknown{}},cs},
        params(Inputs{Tables{xs,ys,zs,cs},h,i,r,p,d0,d1,d2,d3})},3n,x),16n,p,0n,F.cells(h)),4n,x)

def ready(+p: Place,+e: Entry,+x: Nat) -> W.Locals: given(p,x,e)

def mixed(+p: Place,+e: Entry,+x: Nat,z: Nat) -> W.Locals:
  F.ready(site(p),owner(e),cells(e),z,ready(p,e,x))

# The code after a block runs in the state that the block leaves.
def outside(tail: W.Code,f: W.Flow,m: Nat,l: Nat,u: Nat) -> W.Flow: W.limited_in(tail,W.leave(f),m,l,u)

def before(+p: Place,+e: Entry,+x: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat,
    +sub: W.Code,+post: W.Code) ->
  {P.path(W.limited_in(A.take(lead(p),content(p),W.Block{sub,post}),F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)) ==
   P.path(outside(post,W.limited_in(sub,F.flow(mixed(p,e,x,H.mix(d,item(p,x))),
     H.Hash{a,b,c,H.mix(d,item(p,x)),k}),m,l,u),m,l,u)) : W.Flow}:
  match p e:
    case Marked{} Inputs{Tables{xs,ys,zs,cs},H.Hash{f,g,h,i,j},n,r,s,d0,d1,d2,d3}: {==}
    case Numbered{} Inputs{Tables{xs,ys,zs,cs},H.Hash{f,g,h,i,j},n,r,s,d0,d1,d2,d3}: {==}

def halved(+p: Place,+e: Entry,+x: Nat,+z: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat,+rest: W.Code) ->
  {P.path(W.limited_in(A.take(157n,round(p),rest),F.flow(mixed(p,e,x,z),H.Hash{a,b,c,d,k}),m,l,u)) ==
   P.path(W.limited_in(rest,F.halfway(site(p),owner(e),cells(e),a,b,c,d,k,mixed(p,e,x,z)),m,l,u)) : W.Flow}:
  match p e:
    case Marked{} Inputs{Tables{xs,ys,zs,cs},H.Hash{f,g,h,i,j},n,r,s,d0,d1,d2,d3}: {==}
    case Numbered{} Inputs{Tables{xs,ys,zs,cs},H.Hash{f,g,h,i,j},n,r,s,d0,d1,d2,d3}: {==}

# The locals after the first half, whatever the temporaries hold.
def low(+p: Place,+e: Entry,+x: Nat,+z: Nat,+u1: Nat,+u2: Nat,+u3: Nat,+u4: Nat,+u5: Nat,+u6: Nat,+u7: Nat,+u8: Nat,+u9: Nat,+u10: Nat,+u11: Nat) -> W.Locals:
  F.low_at(site(p),owner(e),cells(e),u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,mixed(p,e,x,z))

def second_half(+p: Place,+e: Entry,+x: Nat,+z: Nat,+u1: Nat,+u2: Nat,+u3: Nat,+u4: Nat,+u5: Nat,+u6: Nat,+u7: Nat,+u8: Nat,+u9: Nat,+u10: Nat,+u11: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(A.after(157n,round(p)),F.flow(low(p,e,x,z,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11),H.Hash{a,b,c,d,k}),m,l,u)) ==
   P.path(F.lanes(C.second(a,b,c,d),k,F.high(site(p),owner(e),cells(e),a,b,c,d,low(p,e,x,z,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11)))) : W.Flow}:
  match p e:
    case Marked{} Inputs{Tables{xs,ys,zs,cs},H.Hash{f,g,h,i,j},n,r,s,d0,d1,d2,d3}: {==}
    case Numbered{} Inputs{Tables{xs,ys,zs,cs},H.Hash{f,g,h,i,j},n,r,s,d0,d1,d2,d3}: {==}

def ended(+p: Place,+e: Entry,+x: Nat,+z: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(A.after(157n,round(p)),F.halfway(site(p),owner(e),cells(e),a,b,c,d,k,mixed(p,e,x,z)),m,l,u)) ==
   P.path(F.turned(site(p),owner(e),cells(e),a,b,c,d,k,mixed(p,e,x,z))) : W.Flow}:
  +ab = S.sum(64n,a,b)
  +cd = S.sum(64n,c,d)
  +rb = C.rotate(b,13n,51n)
  +ra = C.rotate(ab,32n,32n)
  +rd = C.rotate(d,16n,48n)
  second_half(p,e,x,z,ab,b,rb,B.exclusive(64n,rb,ab),ab,ra,ra,cd,d,rd,B.exclusive(64n,rd,cd),
    ra,B.exclusive(64n,rb,ab),cd,B.exclusive(64n,rd,cd),k,m,l,u)

# The locals between the round and the closing stores.
def between(+p: Place,+e: Entry,+x: Nat,+z: Nat,+a: Nat,+b: Nat,+c: Nat) -> W.Locals:
  F.rounded(site(p),owner(e),cells(e),a,b,c,z,mixed(p,e,x,z))

def both(+p: Place,+e: Entry,+x: Nat,+z: Nat,+u1: Nat,+u2: Nat,+u3: Nat,+u4: Nat,+u5: Nat,+u6: Nat,+u7: Nat,+u8: Nat,+u9: Nat,+u10: Nat,+u11: Nat,+v1: Nat,+v2: Nat,+v3: Nat,+v4: Nat,+v5: Nat,+v6: Nat,+v7: Nat,+v8: Nat,+v9: Nat,+v10: Nat,+v11: Nat) -> W.Locals:
  F.high_at(site(p),owner(e),cells(e),v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,low(p,e,x,z,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11))

def stores(+p: Place,+e: Entry,+x: Nat,+z: Nat,+u1: Nat,+u2: Nat,+u3: Nat,+u4: Nat,+u5: Nat,+u6: Nat,+u7: Nat,+u8: Nat,+u9: Nat,+u10: Nat,+u11: Nat,+v1: Nat,+v2: Nat,+v3: Nat,+v4: Nat,+v5: Nat,+v6: Nat,+v7: Nat,+v8: Nat,+v9: Nat,+v10: Nat,+v11: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(outside(close(p),F.flow(both(p,e,x,z,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11),H.Hash{a,b,c,d,k}),m,l,u)) ==
   P.path(F.flow(F.finished(site(p),C.Four{a,b,c,d},owner(e),cells(e),k,item(p,x),both(p,e,x,z,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11)),
     H.after(C.Four{a,b,c,d},k,item(p,x)))) : W.Flow}:
  match p e:
    case Marked{} Inputs{Tables{xs,ys,zs,cs},H.Hash{f,g,h,i,j},n,r,s,d0,d1,d2,d3}: {==}
    case Numbered{} Inputs{Tables{xs,ys,zs,cs},H.Hash{f,g,h,i,j},n,r,s,d0,d1,d2,d3}: {==}

def closing(+p: Place,+e: Entry,+x: Nat,+z: Nat,+f: Nat,+g: Nat,+h: Nat,+lanes: C.Lanes,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(outside(close(p),F.lanes(lanes,k,between(p,e,x,z,f,g,h)),m,l,u)) ==
   P.path(F.flow(F.finished(site(p),lanes,owner(e),cells(e),k,item(p,x),between(p,e,x,z,f,g,h)),
     H.after(lanes,k,item(p,x)))) : W.Flow}:
  match lanes:
    case C.Four{+a,+b,+c,+d}:
      +ab = S.sum(64n,f,g)
      +cd = S.sum(64n,h,z)
      +rb = C.rotate(g,13n,51n)
      +ra = C.rotate(ab,32n,32n)
      +rd = C.rotate(z,16n,48n)
      +b2 = B.exclusive(64n,rb,ab)
      +d2 = B.exclusive(64n,rd,cd)
      +ad = S.sum(64n,ra,d2)
      +cb = S.sum(64n,cd,b2)
      +qd = C.rotate(d2,21n,43n)
      +qb = C.rotate(b2,17n,47n)
      +qc = C.rotate(cb,32n,32n)
      stores(p,e,x,z,ab,g,rb,b2,ab,ra,ra,cd,z,rd,d2,ad,d2,qd,B.exclusive(64n,qd,ad),cb,b2,qb,B.exclusive(64n,qb,cb),cb,qc,qc,a,b,c,d,k,m,l,u)

def middle(+p: Place) -> W.Code:
  A.take(157n,round(p),A.after(157n,round(p)))

def exact(+p: Place) -> {A.take(lead(p),content(p),W.Block{middle(p),close(p)}) == content(p) : W.Code}:
  match p:
    case Marked{}: {==}
    case Numbered{}: {==}

def inner(+p: Place,+e: Entry,+x: Nat,+a: Nat,+b: Nat,+c: Nat,+z: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(middle(p),F.flow(mixed(p,e,x,z),H.Hash{a,b,c,z,k}),m,l,u)) ==
   P.path(F.turned(site(p),owner(e),cells(e),a,b,c,z,k,mixed(p,e,x,z))) : W.Flow}:
  Equal.trans(W.Flow,P.path(W.limited_in(middle(p),F.flow(mixed(p,e,x,z),H.Hash{a,b,c,z,k}),m,l,u)),
    P.path(W.limited_in(A.after(157n,round(p)),F.halfway(site(p),owner(e),cells(e),a,b,c,z,k,mixed(p,e,x,z)),m,l,u)),
    P.path(F.turned(site(p),owner(e),cells(e),a,b,c,z,k,mixed(p,e,x,z))),
    halved(p,e,x,z,a,b,c,z,k,m,l,u,A.after(157n,round(p))),ended(p,e,x,z,a,b,c,z,k,m,l,u))

def opening(+p: Place,+e: Entry,+x: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(A.take(lead(p),content(p),W.Block{middle(p),close(p)}),F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)) == P.path(outside(close(p),W.limited_in(middle(p),F.flow(mixed(p,e,x,H.mix(d,item(p,x))),H.Hash{a,b,c,H.mix(d,item(p,x)),k}),m,l,u),m,l,u)) : W.Flow}:
  before(p,e,x,a,b,c,d,k,m,l,u,middle(p),close(p))

def spinning(+p: Place,+e: Entry,+x: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(outside(close(p),W.limited_in(middle(p),F.flow(mixed(p,e,x,H.mix(d,item(p,x))),H.Hash{a,b,c,H.mix(d,item(p,x)),k}),m,l,u),m,l,u)) == P.path(outside(close(p),F.turned(site(p),owner(e),cells(e),a,b,c,H.mix(d,item(p,x)),k,mixed(p,e,x,H.mix(d,item(p,x)))),m,l,u)) : W.Flow}:
  Stage.within(close(p),W.limited_in(middle(p),F.flow(mixed(p,e,x,H.mix(d,item(p,x))),H.Hash{a,b,c,H.mix(d,item(p,x)),k}),m,l,u),F.turned(site(p),owner(e),cells(e),a,b,c,H.mix(d,item(p,x)),k,mixed(p,e,x,H.mix(d,item(p,x)))),m,l,u,inner(p,e,x,a,b,c,H.mix(d,item(p,x)),k,m,l,u))

def storing(+p: Place,+e: Entry,+x: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(outside(close(p),F.turned(site(p),owner(e),cells(e),a,b,c,H.mix(d,item(p,x)),k,mixed(p,e,x,H.mix(d,item(p,x)))),m,l,u)) == P.path(F.done(site(p),owner(e),cells(e),H.Hash{a,b,c,d,k},item(p,x),ready(p,e,x))) : W.Flow}:
  closing(p,e,x,H.mix(d,item(p,x)),a,b,c,C.round(a,b,c,H.mix(d,item(p,x))),k,m,l,u)

def parted(+p: Place,+e: Entry,+x: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(content(p),F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)) == P.path(W.limited_in(A.take(lead(p),content(p),W.Block{middle(p),close(p)}),F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)) : W.Flow}:
  %exact(p) : {P.path(W.limited_in(_,F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)) == P.path(W.limited_in(A.take(lead(p),content(p),W.Block{middle(p),close(p)}),F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)) : W.Flow}
  {==}

# One inlined call performs exactly one hash step.
def stepped(+p: Place,+e: Entry,+x: Nat,h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(content(p),F.flow(ready(p,e,x),h),m,l,u)) ==
    P.path(F.done(site(p),owner(e),cells(e),h,item(p,x),ready(p,e,x))) : W.Flow}:
  match h:
    case H.Hash{+a,+b,+c,+d,+k}:
      Equal.trans(W.Flow,P.path(W.limited_in(content(p),F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)),
        P.path(W.limited_in(A.take(lead(p),content(p),W.Block{middle(p),close(p)}),F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)),
        P.path(F.done(site(p),owner(e),cells(e),H.Hash{a,b,c,d,k},item(p,x),ready(p,e,x))),parted(p,e,x,a,b,c,d,k,m,l,u),
        Equal.trans(W.Flow,P.path(W.limited_in(A.take(lead(p),content(p),W.Block{middle(p),close(p)}),F.flow(ready(p,e,x),H.Hash{a,b,c,d,k}),m,l,u)),
          P.path(outside(close(p),W.limited_in(middle(p),F.flow(mixed(p,e,x,H.mix(d,item(p,x))),H.Hash{a,b,c,H.mix(d,item(p,x)),k}),m,l,u),m,l,u)),
          P.path(F.done(site(p),owner(e),cells(e),H.Hash{a,b,c,d,k},item(p,x),ready(p,e,x))),opening(p,e,x,a,b,c,d,k,m,l,u),
          Equal.trans(W.Flow,P.path(outside(close(p),W.limited_in(middle(p),F.flow(mixed(p,e,x,H.mix(d,item(p,x))),H.Hash{a,b,c,H.mix(d,item(p,x)),k}),m,l,u),m,l,u)),
            P.path(outside(close(p),F.turned(site(p),owner(e),cells(e),a,b,c,H.mix(d,item(p,x)),k,mixed(p,e,x,H.mix(d,item(p,x)))),m,l,u)),
            P.path(F.done(site(p),owner(e),cells(e),H.Hash{a,b,c,d,k},item(p,x),ready(p,e,x))),
            spinning(p,e,x,a,b,c,d,k,m,l,u),storing(p,e,x,a,b,c,d,k,m,l,u))))
