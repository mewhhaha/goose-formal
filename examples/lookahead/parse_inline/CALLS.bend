import Base
import ./Token.bend as T
import ./Safety.bend as Safety
import ./PROOF.bend as U
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z

def guarded(+a: S.Value, +b: S.Value, +c: S.Value, +i: Nat, +pos: S.Value, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  +look = S.choose(b,L.read(pos,end,kinds),S.Fault{})
  +here = U.bound(data,rows,id,L.keyword(),U.frame(look,data,rows,id,end,kinds,kind,half))
  +raw = G.eval(C.body4(),here,S.Exact{})
  +env : G.Env = G.Bind{4n,look,C.inputs(data,rows,id,end,kinds,kind,half)}
  +budget = U.bound(data,rows,i,L.coro(),env)
  +actual : G.Env = G.Bind{11n,S.view(L.coro()),G.Bind{10n,pos,G.Bind{9n,U.program(data,rows),env}}}
  +then = G.execute(G.prepare(C.body4(),budget),actual,S.Exact{})
  L.ready(S.choose(a,L.check(kind,half,S.choose(a,raw,S.Fault{})),S.Fault{}),look,
    S.seq(pos,S.choose(c,then,S.Fault{})))

def agrees(+ok: Bool,+i: Nat,+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool,
           rest: {U.guards(ok,i,data,rows,end,S.rows(kinds)) == S.bit(True{}) : S.Value}) ->
  {guarded(S.bit(True{}),U.both(S.bit(ok),U.edge(S.checked(ok,i),end,S.rows(kinds))),
     U.valid(data,rows,S.checked(ok,i)),i,S.checked(ok,i),data,rows,id,end,kinds,kind,half) ==
   guarded(S.bit(True{}),S.bit(True{}),S.bit(True{}),i,S.checked(ok,i),data,rows,id,end,kinds,kind,half) : S.Value}:
  match ok:
    case False{}:
      Empty.absurd({guarded(S.bit(True{}),S.bit(False{}),U.valid(data,rows,S.Fault{}),i,S.Fault{},data,rows,id,end,kinds,kind,half) ==
                     guarded(S.bit(True{}),S.bit(True{}),S.bit(True{}),i,S.Fault{},data,rows,id,end,kinds,kind,half) : S.Value},
        T.yes(S.bit(False{}),rest))
    case True{}:
      +rest = rest
      +guard = U.edge(S.word(i),end,S.rows(kinds))
      +later = U.span(data,rows,i)
      +yes = U.inside(i,end,S.rows(kinds),later,rest)
      +actual = guarded(S.bit(True{}),S.bit(True{}),S.bit(True{}),i,S.word(i),data,rows,id,end,kinds,kind,half)
      %Equal.sym(S.Value,guard,S.bit(True{}),yes) :
        {guarded(S.bit(True{}),_,later,i,S.word(i),data,rows,id,end,kinds,kind,half) == actual : S.Value}
      %Equal.sym(S.Value,later,S.bit(True{}),U.right(guard,later,yes,rest)) :
        {guarded(S.bit(True{}),S.bit(True{}),_,i,S.word(i),data,rows,id,end,kinds,kind,half) == actual : S.Value}
      {==}

def Safety.calls(data,rows,id,end,kinds,kind,half,allowed):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +allowed = allowed
  +a = U.span(data,rows,id)
  +ok = S.safe(S.Plus{},63n,id,1n)
  +i = S.sum(64n,id,1n)
  +pos = S.checked(ok,i)
  +b = U.guards(ok,i,data,rows,end,S.rows(kinds))
  +yes = U.first(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data),b,allowed)
  +actual = G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{})
  %Equal.sym(S.Value,a,S.bit(True{}),yes) :
    {guarded(_,U.both(S.bit(ok),U.edge(pos,end,S.rows(kinds))),U.valid(data,rows,pos),i,pos,data,rows,id,end,kinds,kind,half) == actual : S.Value}
  agrees(ok,i,data,rows,id,end,kinds,kind,half,U.right(a,b,yes,allowed))
