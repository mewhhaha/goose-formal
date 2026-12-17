import Base
import ./Capture.bend as Capture
import ./Goose.bend as G
import ./Iteration.bend as I
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./SelectedFlow.bend as P
import ./Sequence.bend as Q
import ./StaticCompare.bend as C
import ./StaticViews.bend as V
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Target.bend as Target

# Each branch has two static addresses and two independent symbolic
# pointers in the ABI. Bind them to the rule before inspecting the code.
type Site is Data:
  Case{key: V.Address, value: V.Address, query: Nat, output: Nat}

def regs(i: Nat) -> C.Registers:
  match i:
    case 0n: C.Parse{}
    case 1n: C.Spmd{}
    case 2n+j: C.Other{j}

def test(address: V.Address) -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{0n},W.Step{V.literal(address),
    W.Step{W.Set{1n},W.Step{W.Br{1n},W.End{}}}}}}

def block(sites: List<&2,Site>, +i: Nat) -> W.Code:
  match sites:
    case Nil{}:
      W.Step{W.EmptyView{0n,92n,1n},W.Step{W.Set{1n},W.Step{W.Br{0n},W.End{}}}}
    case Case{key,value,p,q} <> rest:
      W.Block{V.branch(regs(i),key,test(value)),block(rest,1n+i)}

def Bound(sites: List<&2,Site>, rules: List<&2,L.Rule>, +images: W.Locals) -> Type:
  match sites rules:
    case Nil{} Nil{}: Unit
    case Case{key,value,p,q} <> rest L.Rename{xs,ys} <> more:
      {V.read(key,images) == I.packed(p,xs) : W.Slot} &
      {V.read(value,images) == I.packed(q,ys) : W.Slot} & Bound(rest,more,images)
    case _ _: Empty

def Input(xs: List<&2,Nat>, ptr: Nat, images: W.Locals, +ls: W.Locals) -> Type:
  {W.get(ls,0n) == I.packed(ptr,xs) : W.Slot} & {W.shared(ls) == images : W.Locals}

def frame(+i: Nat, +xs: List<&2,Nat>, +ptr: Nat, +images: W.Locals, +ls: W.Locals,
          ys: List<&2,Nat>, p: Nat, ok: Input(xs,ptr,images,ls)) ->
  C.Frame(regs(i),C.Inputs{xs,ys,ptr,p},images,ls):
  match i:
    case 0n:
      (arg,data) = ok
      (arg,data,{==})
    case 1n:
      (arg,data) = ok
      (arg,data,{==})
    case 2n+j:
      (arg,data) = ok
      (arg,data,{==})

def end() -> W.Code:
  W.Step{W.Get{1n},W.End{}}

def finish(f: W.Flow, m: Nat) -> S.Value:
  W.observe(W.exec(end(),W.leave(f),m))

def normalize(+f: W.Flow, +m: Nat) ->
  {finish(f,m) == W.observe(P.path(W.exec(end(),P.path(W.leave(P.path(f))),m))) : S.Value}:
  %P.leaving(f) :
    {finish(f,m) == W.observe(P.path(W.exec(end(),_,m))) : S.Value}
  %P.through(end(),W.leave(f),m) : {finish(f,m) == W.observe(_) : S.Value}
  P.observe(W.exec(end(),W.leave(f),m))

def agree(+f: W.Flow, +g: W.Flow, +m: Nat, ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {finish(f,m) == finish(g,m) : S.Value}:
  %Equal.sym(S.Value,finish(g,m),W.observe(P.path(W.exec(end(),P.path(W.leave(P.path(g))),m))),normalize(g,m)) :
    {finish(f,m) == _ : S.Value}
  %ok : {finish(f,m) == W.observe(P.path(W.exec(end(),P.path(W.leave(_)),m))) : S.Value}
  normalize(f,m)

def exit(+ls: W.Locals, out: W.Slot, depth: Nat) -> W.Flow:
  W.Jump{depth,W.SetAt{1n,out,ls},W.Plain{W.Saved{}}}

def skipped(+code: W.Code, +ls: W.Locals, +out: W.Slot, m: Nat) ->
  {W.exec(code,exit(ls,out,0n),m) == exit(ls,out,0n) : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{i,t}: {==}
    case W.Block{b,t}: {==}
    case W.Loop{b,t}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def hit(+z: V.Address, +ls: W.Locals, +m: Nat, +q: Nat, +value: List<&2,Nat>,
        ok: {V.read(z,ls) == I.packed(q,value) : W.Slot}) ->
  {P.path(W.exec(test(z),V.flag(True{},ls),m)) == exit(ls,I.packed(q,value),1n) : W.Flow}:
  match z:
    case V.At{+a,+b,+c,+n}:
      +tail : W.Code = W.Step{W.Set{1n},W.Step{W.Br{1n},W.End{}}}
      %Equal.sym(W.Slot,W.read_view(ls,a,b,c,n),I.packed(q,value),ok) :
        {P.path(W.exec(tail,W.Run{ls,W.Push{_,W.EmptyStack{}},W.Plain{W.Saved{}}},m)) ==
          exit(ls,I.packed(q,value),1n) : W.Flow}
      {==}

def miss(+z: V.Address, +ls: W.Locals, +m: Nat) ->
  {P.path(W.exec(test(z),V.flag(False{},ls),m)) == W.Jump{0n,ls,W.Plain{W.Saved{}}} : W.Flow}:
  {==}

def match_result(+z: V.Address, +ls: W.Locals, +m: Nat, +q: Nat, +value: List<&2,Nat>, +tail: W.Code, +f: W.Flow,
                 ok: {V.read(z,ls) == I.packed(q,value) : W.Slot},
                 eq: {P.path(f) == P.path(W.exec(test(z),V.flag(True{},ls),m)) : W.Flow}) ->
  {finish(W.exec(tail,W.leave(f),m),m) == S.view(value) : S.Value}:
  +out = I.packed(q,value)
  +dest = exit(ls,out,0n)
  +found = exit(ls,out,1n)
  +path = P.path(W.exec(test(z),V.flag(True{},ls),m))
  +answer = W.exec(tail,W.leave(f),m)
  agree(answer,dest,m,
    %skipped(tail,ls,out,m) : {P.path(answer) == P.path(_) : W.Flow}
    P.exec(tail,W.leave(f),m,dest,
      P.leave(f,found,Equal.trans(W.Flow,P.path(f),path,found,eq,hit(z,ls,m,q,value,ok)))))

def fallthrough(+z: V.Address, +ls: W.Locals, +m: Nat, +rest: List<&2,Nat>, +tail: W.Code, +f: W.Flow,
                eq: {P.path(f) == P.path(W.exec(test(z),V.flag(False{},ls),m)) : W.Flow},
                later: {finish(W.exec(tail,C.run(ls),m),m) == S.view(rest) : S.Value}) ->
  {finish(W.exec(tail,W.leave(f),m),m) == S.view(rest) : S.Value}:
  +jump : W.Flow = W.Jump{0n,ls,W.Plain{W.Saved{}}}
  +path = P.path(W.exec(test(z),V.flag(False{},ls),m))
  %later : {finish(W.exec(tail,W.leave(f),m),m) == _ : S.Value}
  agree(W.exec(tail,W.leave(f),m),W.exec(tail,C.run(ls),m),m,
    P.exec(tail,W.leave(f),m,C.run(ls),P.leave(f,jump,Equal.trans(W.Flow,P.path(f),path,jump,eq,miss(z,ls,m)))))

def dispatch(+b: Bool, +xs: List<&2,Nat>, +ptr: Nat, +images: W.Locals, +ls: W.Locals, +m: Nat,
             +z: V.Address, +q: Nat, +value: List<&2,Nat>, +rest: List<&2,Nat>, +tail: W.Code, +f: W.Flow,
             arg: {W.get(ls,0n) == I.packed(ptr,xs) : W.Slot}, data: {W.shared(ls) == images : W.Locals},
             known: {V.read(z,images) == I.packed(q,value) : W.Slot},
             eq: {P.path(f) == P.path(W.exec(test(z),V.flag(b,ls),m)) : W.Flow},
             later: Input(xs,ptr,images,ls) -> {finish(W.exec(tail,C.run(ls),m),m) == S.view(rest) : S.Value}) ->
  {finish(W.exec(tail,W.leave(f),m),m) == S.view(Bool.pick(List<&2,Nat>,b,value,rest)) : S.Value}:
  match b:
    case True{}:
      match_result(z,ls,m,q,value,tail,f,V.bind(z,ls,images,I.packed(q,value),data,known),eq)
    case False{}:
      fallthrough(z,ls,m,rest,tail,f,eq,later((arg,data)))

def consume(+r: C.Registers, +xs: List<&2,Nat>, +ptr: Nat, +images: W.Locals, +m: Nat,
            +key: List<&2,Nat>, +p: Nat, +z: V.Address, +q: Nat, +value: List<&2,Nat>,
            +rest: List<&2,Nat>, +tail: W.Code, +f: W.Flow,
            known: {V.read(z,images) == I.packed(q,value) : W.Slot},
            proof: V.Suffix(r,C.Inputs{xs,key,ptr,p},images,Q.equal(xs,key),test(z),m,f),
            later: @+ls:W.Locals -> Input(xs,ptr,images,ls) ->
              {finish(W.exec(tail,C.run(ls),m),m) == S.view(rest) : S.Value}) ->
  {finish(W.exec(tail,W.leave(f),m),m) == S.view(Bool.pick(List<&2,Nat>,Q.equal(xs,key),value,rest)) : S.Value}:
  (+ls,eq,arg,data,_) = proof
  dispatch(Q.equal(xs,key),xs,ptr,images,ls,m,z,q,value,rest,tail,f,arg,data,known,eq,later(ls))

def traverse(sites: List<&2,Site>, rules: List<&2,L.Rule>, +i: Nat, +xs: List<&2,Nat>, +ptr: Nat,
             +images: W.Locals, +ls: W.Locals, +m: Nat, bound: Bound(sites,rules,images),
             ok: Input(xs,ptr,images,ls)) ->
  {finish(W.exec(block(sites,i),C.run(ls),m),m) == S.view(L.lookup(xs,rules)) : S.Value}:
  match sites rules:
    case Nil{} Nil{}: {==}
    case Nil{} head <> rest: match bound:
    case Case{a,b,p,q} <> rest Nil{}: match bound:
    case Case{+a,+b,+p,+q} <> +rest L.Rename{+key,+value} <> +more:
      (query,output,links) = bound
      +r = regs(i)
      +x : C.Args = C.Inputs{xs,key,ptr,p}
      +f = W.exec(V.branch(r,a,test(b)),C.run(ls),m)
      consume(r,xs,ptr,images,m,key,p,b,q,value,L.lookup(xs,more),block(rest,1n+i),f,output,
        V.execute(r,x,images,ls,a,test(b),m,query,frame(i,xs,ptr,images,ls,key,p,ok)),
        +base => current => traverse(rest,more,1n+i,xs,ptr,images,base,m,links,current))

def sites(p0: Nat,p1: Nat,p2: Nat,p3: Nat,p4: Nat,p5: Nat,p6: Nat,p7: Nat,p8: Nat,
          p9: Nat,p10: Nat,p11: Nat,p12: Nat,p13: Nat,p14: Nat,p15: Nat,p16: Nat,p17: Nat) -> List<&2,Site>:
  [Case{V.At{102n,124n,4n,17n},V.At{78n,7n,7n,14n},p0,p9},
   Case{V.At{119n,124n,4n,22n},V.At{92n,7n,7n,19n},p1,p10},
   Case{V.At{13n,125n,4n,16n},V.At{111n,7n,7n,13n},p2,p11},
   Case{V.At{45n,125n,4n,23n},V.At{124n,7n,7n,20n},p4,p12},
   Case{V.At{68n,125n,4n,20n},V.At{16n,8n,7n,17n},p5,p13},
   Case{V.At{88n,125n,4n,17n},V.At{33n,8n,7n,14n},p6,p14},
   Case{V.At{105n,125n,4n,16n},V.At{47n,8n,7n,13n},p7,p15},
   Case{V.At{121n,125n,4n,20n},V.At{60n,8n,7n,17n},p8,p16},
   Case{V.At{29n,125n,4n,16n},V.At{77n,8n,7n,13n},p3,p17}]

def checked(+xs: List<&2,Nat>, +ptr: Nat, +p0: Nat,+p1: Nat,+p2: Nat,+p3: Nat,+p4: Nat,
            +p5: Nat,+p6: Nat,+p7: Nat,+p8: Nat,+p9: Nat,+p10: Nat,+p11: Nat,+p12: Nat,
            +p13: Nat,+p14: Nat,+p15: Nat,+p16: Nat,+p17: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(xs,ptr,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17),m) ==
   S.view(L.lookup(xs,L.rules())) : S.Value}:
  +ls = Target.inputs(xs,ptr,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17)
  +steps = sites(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17)
  traverse(steps,L.rules(),0n,xs,ptr,W.shared(ls),ls,m,
    ({==},{==},{==},{==},{==},{==},{==},{==},{==},{==},{==},{==},{==},{==},{==},{==},{==},{==},Unit{}),({==},{==}))

def Target.execution(xs,ptr,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,m):
  +xs = xs
  +ptr = ptr
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  +p5 = p5
  +p6 = p6
  +p7 = p7
  +p8 = p8
  +p9 = p9
  +p10 = p10
  +p11 = p11
  +p12 = p12
  +p13 = p13
  +p14 = p14
  +p15 = p15
  +p16 = p16
  +p17 = p17
  +m = m
  +actual = G.eval(Capture.tree(),Capture.inputs(xs),S.Modulo{m})
  %Equal.sym(S.Value,actual,S.view(L.lookup(xs,L.rules())),User.captured(xs,S.Modulo{m})) :
    {W.run(Target.code(),Target.inputs(xs,ptr,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17),m) == _ : S.Value}
  checked(xs,ptr,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,m)
