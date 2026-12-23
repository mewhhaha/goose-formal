import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./NestSpec.bend as Q
import ./NestFrame.bend as H
import ./NestModel.bend as N
import ./NestWasm.bend as X
import ./FreshSource.bend as Source
import ./FreshMachine.bend as M

def finished(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +i: Nat, +o: Nat,
             +r: Nat, +d0: Nat, +h0: Nat, +at: M.Rows, +m: Nat) -> Type:
  +n = S.paced(S.rows(xs),130n)
  +child = X.code(n,1n+S.rows(xs))
  +a = M.receiver(r,d0,h0,at,ts,ss)
  +row = S.row_at(xs,i)
  +s = D.wide(S.cell(row,11n))
  +symbol = S.row_at(ss,s)
  +t = S.cell(symbol,1n)
  {H.finish(W.nested_exec(M.linked(child),M.start(H.owner(a,xs),i,o),m)) ==
   H.end(L.decide(Nat.is_lt(i,S.rows(xs)),L.unnamed(row),Nat.is_lt(s,S.rows(ss)),Cmp.is_lt(Z.compare(t,0n)),
     Nat.is_lt(t,S.rows(ts)),L.reference(S.row_at(ts,t)),L.outside(symbol),Q.search(S.Modulo{m},xs,o,s,0n))) : W.Flow}

def finishes(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +i: Nat, +o: Nat,
             +r: Nat, +d0: Nat, +h0: Nat, +at: M.Rows, +m: Nat) -> finished(xs,ts,ss,i,o,r,d0,h0,at,m):
  +n = S.paced(S.rows(xs),130n)
  +child = X.code(n,1n+S.rows(xs))
  +a = M.receiver(r,d0,h0,at,ts,ss)
  +p = H.owner(a,xs)
  +row = S.row_at(xs,i)
  +s = D.wide(S.cell(row,11n))
  +symbol = S.row_at(ss,s)
  +t = S.cell(symbol,1n)
  +l1 = M.first(p,i,o,row,Nat.add(d0,Nat.mul(i,64n)))
  +l2 = M.second(at,ss,s,l1)
  +l3 = M.third(at,ts,t,l2)
  +f = M.query(child,p,o,s,m)
  +answer = Q.search(S.Modulo{m},xs,o,s,0n)
  %M.decided(Nat.cmp(i,S.rows(xs)),Bool.not(Q.is_kind(row,17n)),Z.compare32(S.cell(row,11n),0n),Nat.cmp(s,S.rows(ss)),
     Cmp.is_lt(Z.compare(t,0n)),Nat.cmp(t,S.rows(ts)),L.reference(S.row_at(ts,t)),L.outside(symbol),l1,l2,l3,M.after(W.resume(f,l3),m),answer,
     M.called(f,l3,m,answer,X.calls(n,1n+S.rows(xs),a,xs,o,s,0n,False{},W.BaseLocals{},m),
       M.ends(at,ts,ss,t,s,p,i,o,row,Nat.add(d0,Nat.mul(i,64n)),m,answer))) :
    {H.finish(W.nested_exec(M.linked(child),M.start(p,i,o),m)) == _ : W.Flow}
  %M.enter(xs,ts,ss,i,o,r,d0,h0,at,m,child) : {H.finish(W.nested_exec(M.linked(child),M.start(p,i,o),m)) == H.project(_) : W.Flow}
  {==}

def T.execution(xs,ts,ss,e,o,r,d0,h0,d1,h1,d2,h2,m):
  +xs = xs
  +ts = ts
  +ss = ss
  +e = e
  +o = o
  +r = r
  +d0 = d0
  +h0 = h0
  +d1 = d1
  +h1 = h1
  +d2 = d2
  +h2 = h2
  +m = m
  +at : M.Rows = M.Tables{d1,h1,d2,h2}
  +ls : W.Locals = T.inputs(xs,ts,ss,e,o,r,d0,h0,d1,h1,d2,h2)
  +answer = L.result(S.Modulo{m},xs,ts,ss,e,o)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ts,ss,e,o),S.Modulo{m}),N.value(answer),Source.source(xs,ts,ss,e,o,S.Modulo{m})) :
    {W.nested_entry(T.code(),ls,m,T.nest_index(),T.nest_body(),4n,130n,xs) == _ : S.Value}
  X.observed(W.nested_exec(M.linked(X.code(S.paced(S.rows(xs),130n),1n+S.rows(xs))),H.run(ls),m),answer,
    finishes(xs,ts,ss,S.bits64(e),S.bits64(o),r,d0,h0,at,m))
