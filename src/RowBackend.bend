import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowState.bend as St
import ./PROOF.bend as User
import ./Wasm.bend as W
import ./Target.bend as T
import ./LAWS.bend as L
import ./RowMatch.bend as F
import ./RowChoice.bend as Ch
import ./RowSearch.bend as Q
import ./RowBranch.bend as J
import ./RowLoop.bend as Loop
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow

def base(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +args: W.Locals) -> W.Locals:
  +len = L.end(xs,limit)
  St.initial(User.style(),St.program(xs,len,ptrs),len,i,args)

def body(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +args: W.Locals, +m: Nat) -> W.Flow:
  +n = L.end(xs,limit)
  ls = St.ready(User.style(),St.program(xs,n,ptrs),x,n,i,base(xs,limit,x,i,ptrs,args))
  Flow.flow(Loop.saved(User.style()),24n,S.rows(xs),ls,W.Unknown{},m)

def guard(prefix: Bool, +x: Nat, result: S.Value) -> S.Value:
  match prefix:
    case True{}: S.choose(S.bit(Cmp.is_ge(Z.compare(x,0n))),result,S.Good{F.fallback(L.find(x))})
    case False{}: result

def guard_ok(prefix: Bool, +x: Nat, +result: S.Value, +b: Bool,
            ok: {b == Bool.and(prefix,Cmp.is_lt(Z.compare(x,0n))) : Bool}) ->
  {guard(prefix,x,result) == Ch.reject(b,L.find(x),result) : S.Value}:
  match prefix:
    case True{}:
      %Equal.sym(Bool,b,Cmp.is_lt(Z.compare(x,0n)),ok) :
        {guard(True{},x,result) == Ch.reject(_,L.find(x),result) : S.Value}
      J.sign(Z.compare(x,0n),result,S.Good{F.fallback(L.find(x))})
    case False{}:
      %Equal.sym(Bool,b,False{},ok) :
        {guard(False{},x,result) == Ch.reject(_,L.find(x),result) : S.Value}
      {==}

def checked(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +args: W.Locals, +m: Nat, +v: S.Value,
            ok: {v == guard(User.prefix(),x,Loop.finish(1n+S.rows(xs),
              Flow.execute(Loop.saved(User.style()),W.End{},body(xs,limit,x,i,ptrs,args,m),m,1n+S.rows(xs)),m)) : S.Value}) ->
  {v == guard(User.prefix(),x,Loop.finish(1n+S.rows(xs),body(xs,limit,x,i,ptrs,args,m),m)) : S.Value}:
  %Flow.ended(Loop.saved(User.style()),body(xs,limit,x,i,ptrs,args,m),m,1n+S.rows(xs)) :
    {v == guard(User.prefix(),x,Loop.finish(1n+S.rows(xs),_,m)) : S.Value}
  ok

def proof(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +args: W.Locals, +m: Nat,
          init: {W.walk(T.code(),args,m,xs) ==
           guard(User.prefix(),x,Loop.finish(1n+S.rows(xs),body(xs,limit,x,i,ptrs,args,m),m)) : S.Value}) ->
  {W.walk(T.code(),args,m,xs) == Q.machine(xs,limit,x,i,S.Modulo{m}) : S.Value}:
  +result = Loop.attempt(S.rows(xs),xs,limit,x,i,ptrs,base(xs,limit,x,i,ptrs,args),W.Unknown{},m)
  %Loop.walk(S.rows(xs),xs,limit,x,i,ptrs,base(xs,limit,x,i,ptrs,args),W.Unknown{},m) :
    {W.walk(T.code(),args,m,xs) == Ch.reject(L.skip(x),L.find(x),_) : S.Value}
  %guard_ok(User.prefix(),x,result,L.skip(x),{==}) :
    {W.walk(T.code(),args,m,xs) == _ : S.Value}
  init
