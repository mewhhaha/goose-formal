import Base
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Capture.bend as Capture
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./StaticViews.bend as F
import ./Target.bend as Target
import ./TokenBranch.bend as B
import ./TokenCall.bend as C
import ./TokenLoop.bend as R
import ./Wasm.bend as W
import ./WindowMachine.bend as M

def gfx() -> W.Code:
  B.direct(R.SourceNext{},F.At{44n,23n,2n,3n},W.End{})

def audio() -> W.Code:
  B.direct(R.SourceThird{},F.At{47n,23n,2n,5n},W.End{})

def ui() -> W.Code:
  B.direct(R.SourceLast{},F.At{52n,23n,2n,2n},W.End{})

def program() -> W.Code:
  B.direct(R.Source{},F.At{37n,23n,2n,7n},B.either(gfx(),B.either(audio(),B.either(ui(),B.final()))))

def body() ->
  {Target.code() == W.Step{W.ReadSP{},W.Step{W.Set{15n},W.Block{program(),B.restore(15n)}}} : W.Code}:
  {==}

def checks(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +record: Nat, +p: Nat, +h: Nat,
            +token: Nat, +header: Nat, +a: Nat, +b: Nat, +d: Nat, +e: Nat, +m: Nat, +ls: W.Locals, old: C.Held(15n,Target.inputs(data,rows,id,record,p,h,token,header,a,b,d,e),ls)) ->
  {W.observe(W.exec(B.restore(15n),W.leave(W.exec(program(),R.run(ls),m)),m)) == L.answer(data,rows,id) : S.Value}:
  +base = Target.inputs(data,rows,id,record,p,h,token,header,a,b,d,e)
  +x : C.Input = C.At{data,rows,id,record,h,token,header}
  +f = W.exec(program(),R.run(ls),m)
  +physics = B.hit(x,L.physics())
  +graphics = B.hit(x,L.gfx())
  +sound = B.hit(x,L.audio())
  +user = B.hit(x,L.ui())
  +last = B.either(ui(),B.final())
  +middle = B.either(audio(),last)
  +tail = B.either(gfx(),middle)
  +ok = B.valid(x)
  +two = Bool.or(physics,graphics)
  +three = Bool.or(two,sound)
  B.end(12n,base,ok,Bool.or(three,user),m,f,
    B.append(15n,base,ok,three,user,ui(),B.final(),m,f,
      B.append(15n,base,ok,two,sound,audio(),last,m,f,
        B.append(15n,base,ok,physics,graphics,gfx(),middle,m,f,
          B.apply(R.Source{},x,p,a,m,base,112n,[104n,121n,115n,105n,99n,115n],
            F.At{37n,23n,2n,7n},tail,ls,{==},{==},{==},old),
          +q => held => B.apply(R.SourceNext{},x,p,b,m,base,103n,[102n,120n],
            F.At{44n,23n,2n,3n},W.End{},q,{==},{==},{==},held)),
        +q => held => B.apply(R.SourceThird{},x,p,d,m,base,97n,[117n,100n,105n,111n],
          F.At{47n,23n,2n,5n},W.End{},q,{==},{==},{==},held)),
      +q => held => B.apply(R.SourceLast{},x,p,e,m,base,117n,[105n],
        F.At{52n,23n,2n,2n},W.End{},q,{==},{==},{==},held)))

def entry(+core: W.Code, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +record: Nat, +p: Nat, +h: Nat,
            +token: Nat, +header: Nat, +a: Nat, +b: Nat, +d: Nat, +e: Nat, +m: Nat) ->
  {W.run(W.Step{W.ReadSP{},W.Step{W.Set{15n},W.Block{core,B.restore(15n)}}},Target.inputs(data,rows,id,record,p,h,token,header,a,b,d,e),m) ==
   W.observe(W.exec(B.restore(15n),W.leave(W.exec(core,R.run(W.SetAt{15n,W.Saved{},
     Target.inputs(data,rows,id,record,p,h,token,header,a,b,d,e)}),m)),m)) : S.Value}:
  {==}


def checked(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +record: Nat, +p: Nat, +h: Nat,
            +token: Nat, +header: Nat, +a: Nat, +b: Nat, +d: Nat, +e: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(data,rows,id,record,p,h,token,header,a,b,d,e),m) ==
   L.answer(data,rows,id) : S.Value}:
  +base = Target.inputs(data,rows,id,record,p,h,token,header,a,b,d,e)
  +goal = L.answer(data,rows,id)
  +main : W.Code = W.Step{W.ReadSP{},W.Step{W.Set{15n},W.Block{program(),B.restore(15n)}}}
  +ls : W.Locals = W.SetAt{15n,W.Saved{},base}
  +result = W.observe(W.exec(B.restore(15n),W.leave(W.exec(program(),R.run(ls),m)),m))
  %Equal.sym(W.Code,Target.code(),main,body()) : {W.run(_,base,m) == goal : S.Value}
  %Equal.sym(S.Value,W.run(main,base,m),result,entry(program(),data,rows,id,record,p,h,token,header,a,b,d,e,m)) :
    {_ == goal : S.Value}
  checks(data,rows,id,record,p,h,token,header,a,b,d,e,m,W.SetAt{15n,W.Saved{},base},{==})

def Target.execution(data,rows,id,record,p,h,token,header,a,b,d,e,m):
  +data = data
  +rows = rows
  +id = id
  +record = record
  +p = p
  +h = h
  +token = token
  +header = header
  +a = a
  +b = b
  +d = d
  +e = e
  +m = m
  +base = Target.inputs(data,rows,id,record,p,h,token,header,a,b,d,e)
  %Equal.sym(S.Value,G.eval(Capture.tree(),Capture.inputs(data,rows,id),S.Modulo{m}),L.answer(data,rows,id),
    User.source(S.Modulo{m},data,rows,id)) : {W.run(Target.code(),base,m) == _ : S.Value}
  checked(data,rows,id,record,p,h,token,header,a,b,d,e,m)
