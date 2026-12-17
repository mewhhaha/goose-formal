import Base
import ./Bits.bend as B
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

def either(body: W.Code, tail: W.Code) -> W.Code:
  W.If32{W.Step{W.True32{},W.End{}},body,tail}

def no(+x: C.Args, +images: W.Locals, +b: Bool, +body: W.Code, +tail: W.Code, +m: Nat, +ls: W.Locals,
       proof: V.Suffix(C.Vertex{},x,images,b,W.End{},m,W.exec(body,C.run(ls),m))) ->
  V.Suffix(C.Vertex{},x,images,b,tail,m,W.exec(either(body,tail),V.flag(False{},ls),m)):
  (+out,eq,frame) = proof
  +f : W.Flow = W.Fork{False{},V.flag(True{},ls),W.exec(body,C.run(ls),m)}
  (out,P.exec(tail,W.leave(f),m,V.flag(b,out),P.leave(f,V.flag(b,out),eq)),frame)

def choose(+x: C.Args, +images: W.Locals, +a: Bool, +b: Bool, +body: W.Code, +tail: W.Code,
           +m: Nat, +ls: W.Locals, ok: C.Frame(C.Vertex{},x,images,ls),
           rest: C.Frame(C.Vertex{},x,images,ls) ->
             V.Suffix(C.Vertex{},x,images,b,W.End{},m,W.exec(body,C.run(ls),m))) ->
  V.Suffix(C.Vertex{},x,images,Bool.or(a,b),tail,m,W.exec(either(body,tail),V.flag(a,ls),m)):
  match a:
    case True{}:
      +f : W.Flow = W.Fork{True{},V.flag(True{},ls),W.exec(body,C.run(ls),m)}
      (ls,P.exec(tail,W.leave(f),m,V.flag(True{},ls),{==}),ok)
    case False{}:
      no(x,images,b,body,tail,m,ls,rest(ok))

def then(+x: C.Args, +images: W.Locals, +answer: Bool, +tail: W.Code, +m: Nat,
         +f: W.Flow, +g: W.Flow, eq: {P.path(f) == P.path(g) : W.Flow},
         proof: V.Suffix(C.Vertex{},x,images,answer,tail,m,g)) ->
  V.Suffix(C.Vertex{},x,images,answer,tail,m,f):
  (+out,ok,frame) = proof
  (out,Equal.trans(W.Flow,P.path(f),P.path(g),P.path(W.exec(tail,V.flag(answer,out),m)),eq,ok),frame)

def append(+x: C.Args, +images: W.Locals, +a: Bool, +b: Bool, +body: W.Code, +tail: W.Code, +m: Nat, +f: W.Flow,
           prefix: V.Suffix(C.Vertex{},x,images,a,either(body,tail),m,f),
           rest: @+ls:W.Locals -> C.Frame(C.Vertex{},x,images,ls) ->
             V.Suffix(C.Vertex{},x,images,b,W.End{},m,W.exec(body,C.run(ls),m))) ->
  V.Suffix(C.Vertex{},x,images,Bool.or(a,b),tail,m,f):
  (+ls,eq,ok) = prefix
  then(x,images,Bool.or(a,b),tail,m,f,W.exec(either(body,tail),V.flag(a,ls),m),eq,
    choose(x,images,a,b,body,tail,m,ls,ok,rest(ls)))

def final() -> W.Code:
  W.Step{W.Set{1n},W.Step{W.Br{0n},W.End{}}}

def restore() -> W.Code:
  W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{1n},W.End{}}}}

def saved(+ls: W.Locals, +m: Nat, +b: Bool, ok: {W.get(ls,5n) == W.Saved{} : W.Slot}) ->
  {W.exec(restore(),C.run(W.SetAt{1n,W.Flag{b},ls}),m) == V.flag(b,W.SetAt{1n,W.Flag{b},ls}) : W.Flow}:
  +out : W.Locals = W.SetAt{1n,W.Flag{b},ls}
  +code : W.Code = W.Step{W.WriteSP{},W.Step{W.Get{1n},W.End{}}}
  %Equal.sym(W.Slot,W.get(ls,5n),W.Saved{},ok) :
    {W.exec(code,W.push(_,out,W.EmptyStack{},W.Plain{W.Saved{}}),m) == V.flag(b,out) : W.Flow}
  {==}

def done(+x: C.Args, +images: W.Locals, +answer: Bool, +m: Nat, +f: W.Flow,
         proof: V.Suffix(C.Vertex{},x,images,answer,final(),m,f)) ->
  {W.observe(W.exec(restore(),W.leave(f),m)) == S.bit(answer) : S.Value}:
  (+ls,eq,_,_,sp) = proof
  +out : W.Locals = W.SetAt{1n,W.Flag{answer},ls}
  +exit : W.Flow = W.Jump{0n,out,W.Plain{W.Saved{}}}
  P.result(W.exec(restore(),W.leave(f),m),V.flag(answer,out),
    %saved(ls,m,answer,sp) : {P.path(W.exec(restore(),W.leave(f),m)) == P.path(_) : W.Flow}
    P.exec(restore(),W.leave(f),m,C.run(out),P.leave(f,exit,eq)))

def program() -> W.Code:
  last = V.branch(C.Compute{},V.At{43n,21n,2n,4n},W.End{})
  mid = V.branch(C.Fragment{},V.At{39n,21n,2n,4n},W.End{})
  V.branch(C.Vertex{},V.At{35n,21n,2n,4n},either(mid,either(last,final())))

def checked(+xs: List<&2,Nat>, +ptr: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(xs,ptr,a,b,c),m) == S.bit(L.allowed(xs)) : S.Value}:
  +args = Target.inputs(xs,ptr,a,b,c)
  +images = W.shared(args)
  +ls : W.Locals = W.SetAt{5n,W.Saved{},args}
  +first : C.Args = C.Inputs{xs,L.vert(),ptr,a}
  +second : C.Args = C.Inputs{xs,L.frag(),ptr,b}
  +third : C.Args = C.Inputs{xs,L.comp(),ptr,c}
  +f = W.exec(program(),C.run(ls),m)
  +middle = V.branch(C.Fragment{},V.At{39n,21n,2n,4n},W.End{})
  +last = V.branch(C.Compute{},V.At{43n,21n,2n,4n},W.End{})
  +tail = either(last,final())
  +vert = Q.equal(xs,L.vert())
  +frag = Q.equal(xs,L.frag())
  +comp = Q.equal(xs,L.comp())
  done(first,images,L.allowed(xs),m,f,
    append(first,images,Bool.or(vert,frag),comp,last,final(),m,f,
      append(first,images,vert,frag,middle,tail,m,f,
        V.execute(C.Vertex{},first,images,ls,V.At{35n,21n,2n,4n},either(middle,tail),m,{==},({==},{==},{==})),
        +base => frame => V.execute(C.Fragment{},second,images,base,V.At{39n,21n,2n,4n},W.End{},m,{==},frame)),
      +base => frame => V.execute(C.Compute{},third,images,base,V.At{43n,21n,2n,4n},W.End{},m,{==},frame)))

def Target.execution(xs,ptr,a,b,c,m):
  +xs = xs
  +ptr = ptr
  +a = a
  +b = b
  +c = c
  +m = m
  +actual = G.eval(Capture.tree(),Capture.inputs(xs),S.Modulo{m})
  %Equal.sym(S.Value,actual,S.bit(L.allowed(xs)),User.exact(S.Modulo{m},xs)) :
    {W.run(Target.code(),Target.inputs(xs,ptr,a,b,c),m) == _ : S.Value}
  checked(xs,ptr,a,b,c,m)
