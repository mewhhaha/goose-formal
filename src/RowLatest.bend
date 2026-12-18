import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Complement.bend as Cc
import ./Goose.bend as G
import ./LAWS.bend as L
import ./RowReverse.bend as Rev
import ./RowWalk.bend as Walk
import ./RowDescending.bend as Desc

def selected(+raw: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
             +e: G.Env, +k: Nat, +owner: {G.lookup(e,0n) == L.owner(xs) : S.Value},
             +key: {G.lookup(e,1n) == S.word(x) : S.Value}, +ord: {L.ordinal(e) == S.word(y) : S.Value},
             inside: Z.Below(k,S.rows(xs)),
             +ok: {Z.high(63n,1n+k) == False{} : Bool},
             ih: {Desc.trace(raw,1n+k,Walk.push(S.word(1n+k),e),S.word(k),p) ==
                  S.Good{Rev.answer(k,xs,L.find(x,y))} : S.Value}) ->
  {Desc.entry(raw,k,e,p,1n+k,False{},S.word(k)) == S.Good{Rev.answer(1n+k,xs,L.find(x,y))} : S.Value}:
  +q = L.find(x,y)
  +out : S.Value = S.Good{Rev.answer(1n+k,xs,q)}
  +policy = Desc.policy(raw,p)
  +tail = Desc.trace(raw,1n+k,Walk.push(S.word(1n+k),e),S.word(k),p)
  %Equal.sym(S.Value,G.lookup(e,0n),L.owner(xs),owner) :
    {Desc.turn(raw,policy,_,G.lookup(e,1n),L.ordinal(e),S.word(k),tail) == out : S.Value}
  %Equal.sym(S.Value,G.lookup(e,1n),S.word(x),key) :
    {Desc.turn(raw,policy,L.owner(xs),_,L.ordinal(e),S.word(k),tail) == out : S.Value}
  %Equal.sym(S.Value,L.ordinal(e),S.word(y),ord) :
    {Desc.turn(raw,policy,L.owner(xs),S.word(x),_,S.word(k),tail) == out : S.Value}
  %Rev.step(k,xs,q,tail,ok,ih) :
    {Desc.turn(raw,policy,L.owner(xs),S.word(x),S.word(y),S.word(k),tail) == _ : S.Value}
  Desc.loaded(raw,policy,xs,x,y,k,tail,inside)

def branch(+raw: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
             +e: G.Env, +k: Nat, +owner: {G.lookup(e,0n) == L.owner(xs) : S.Value},
             +key: {G.lookup(e,1n) == S.word(x) : S.Value}, +ord: {L.ordinal(e) == S.word(y) : S.Value},
             +sign: Bool, +v: S.Value, previous: {Z.high(63n,1n+k) == False{} : Bool} -> {v == S.word(k) : S.Value},
             +eq: {Z.high(63n,1n+k) == sign : Bool}, inside: Z.Below(k,S.rows(xs)),
             ih: {Desc.trace(raw,1n+k,Walk.push(S.word(1n+k),e),S.word(k),p) ==
                  S.Good{Rev.answer(k,xs,L.find(x,y))} : S.Value}) ->
  {Desc.entry(raw,k,e,p,1n+k,sign,v) ==
   S.Good{Rev.answer(1n+k,xs,L.find(x,y))} : S.Value}:
  match sign:
    case True{}:
      Rev.stop(k,xs,L.find(x,y),eq)
    case False{}:
      %Equal.sym(S.Value,v,S.word(k),previous(eq)) :
        {Desc.entry(raw,k,e,p,1n+k,False{},_) == S.Good{Rev.answer(1n+k,xs,L.find(x,y))} : S.Value}
      selected(raw,p,xs,x,y,e,k,owner,key,ord,inside,eq,ih)

def empty(+raw: Bool, +p: S.Policy, +e: G.Env, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat) ->
  {Desc.trace(raw,1n,e,S.word(0n),p) == S.Good{Rev.answer(0n,xs,L.find(x,y))} : S.Value}:
  match raw p:
    case False{} _: {==}
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}

def visit(+raw: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
             +k: Nat, +e: G.Env, +owner: {G.lookup(e,0n) == L.owner(xs) : S.Value},
             +key: {G.lookup(e,1n) == S.word(x) : S.Value}, +ord: {L.ordinal(e) == S.word(y) : S.Value},
             room: Z.Below(k,1n+S.rows(xs)) & Z.Below(k,1n+S.rows(xs))) ->
  {Desc.trace(raw,1n+k,e,S.word(k),p) == S.Good{Rev.answer(k,xs,L.find(x,y))} : S.Value}:
  match k:
    case 0n: empty(raw,p,e,xs,x,y)
    case 1n+ +j:
      (inside,h) = room
      +next = Walk.push(S.word(1n+j),e)
      ih = visit(raw,p,xs,x,y,j,next,owner,key,ord,Cc.twice(j,1n+S.rows(xs),A.weaken(j,S.rows(xs),h)))
      %Equal.sym(S.Value,Desc.trace(raw,2n+j,e,S.word(1n+j),p),
        Desc.entry(raw,j,e,p,1n+j,Z.high(63n,1n+j),S.calculate_at(63n,S.Minus{},False{},Desc.policy(raw,p),S.word(1n+j),S.word(1n))),Desc.one(raw,j,e,p,1n+j)) :
        {_ == S.Good{Rev.answer(1n+j,xs,L.find(x,y))} : S.Value}
      branch(raw,p,xs,x,y,e,j,owner,key,ord,Z.high(63n,1n+j),S.calculate_at(63n,S.Minus{},False{},Desc.policy(raw,p),S.word(1n+j),S.word(1n)),
        ok => Rev.previous(61n,j,Desc.policy(raw,p),ok),{==},inside,ih)
