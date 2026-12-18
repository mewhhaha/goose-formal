import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Iteration.bend as I
import ./Backedge.bend as B
import ./LinkFrame.bend as F
import ./Target.bend as T

def ops() -> W.Code:
  B.body(T.code())

# Code after the loop reads the initial frame again on a miss.
def miss() -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Large32{W.Groups{56n,39n}},
    W.Call{W.Groups{125n,23n},2n,T.callee3069(),W.Step{W.Large32{W.Groups{32n,20n}},
    W.Step{W.Add32{},W.Step{W.Small32{8n},W.Call{W.Groups{125n,23n},2n,T.callee3069(),
    W.Step{W.Small32{8n},W.Call{W.Groups{125n,23n},2n,T.callee3069(),W.Step{W.Load64{},
    W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}}}}}}}}}}

def frames(ys: List<&2,List<&2,Nat>>, f: Nat, island: Nat, l: Nat, b: Nat) -> W.Slot:
  W.get(T.inputs([],ys,f,island,0n,0n,l,0n,0n,b),1n)

def ready(ys: List<&2,List<&2,Nat>>, f: Nat, island: Nat, owner: Nat, i: Nat, l: Nat, b: Nat,
          +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Saved{},W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.Long{i},
    W.SetAt{4n,W.Long{owner},W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),
    W.SetAt{1n,frames(ys,f,island,l,b),W.SetAt{0n,W.get(ls,0n),ls}}}}}}}}}

def run(+limit: Nat, n: Nat, ys: List<&2,List<&2,Nat>>, f: Nat, island: Nat, owner: Nat, i: Nat,
        l: Nat, b: Nat, +m: Nat, ls: W.Locals) -> S.Value:
  F.leave(limit,I.run(n,ops(),ready(ys,f,island,owner,i,l,b,ls),m),miss(),7n,3n,m)

def entry(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +key: Nat, +p: Nat, +l: Nat, +a: Nat, +h: Nat, +b: Nat) -> W.Locals:
  +cols : W.Slot = W.Column{40n,5n,W.Word{},W.Column{56n,7n,W.Word{},W.Unknown{}}}
  +rows : W.Slot = W.Rows{a,112n,cols,xs}
  addr : W.Slot = W.Record{Nat.add(a,Nat.mul(key,112n)),0n,W.RowData{112n,W.project(cols,S.row_at(xs,key))}}
  ls : W.Locals = W.SetAt{7n,W.Saved{},T.inputs(xs,ys,f,island,key,p,l,a,h,b)}
  W.SetAt{8n,W.Flag{False{}},W.SetAt{5n,W.Long{f},W.SetAt{4n,W.Long{D.value(xs,key,7n)},
    W.SetAt{8n,addr,W.SetAt{4n,rows,W.SetAt{8n,W.Header{h,rows},ls}}}}}}

def dispatch(order: Cmp, flag: Bool, sign: Cmp, v: S.Value) -> S.Value:
  Q.load(1n,order,S.choose(S.bit(flag),S.word(0n),S.choose(S.bit(Cmp.is_ge(sign)),v,S.word(0n))))

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +key: Nat, +p: Nat, +l: Nat, +a: Nat, +h: Nat, +b: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,f,island,key,p,l,a,h,b),m,ys) ==
   dispatch(Nat.cmp(key,S.rows(xs)),L.flags(xs,key),Z.compare(D.value(xs,key,7n),0n),
     run(1n+S.rows(ys),S.rows(ys),ys,f,island,D.value(xs,key,7n),f,l,b,m,entry(xs,ys,f,island,key,p,l,a,h,b))) : S.Value}:
  +ls = ready(ys,f,island,D.value(xs,key,7n),f,l,b,entry(xs,ys,f,island,key,p,l,a,h,b))
  +limit : Nat = 1n+S.rows(ys)
  %I.ended_with(I.run(S.rows(ys),ops(),ls,m),m,limit) :
    {W.walk(T.code(),T.inputs(xs,ys,f,island,key,p,l,a,h,b),m,ys) ==
     dispatch(Nat.cmp(key,S.rows(xs)),L.flags(xs,key),Z.compare(D.value(xs,key,7n),0n),
       F.leave(limit,_,miss(),7n,3n,m)) : S.Value}
  {==}

def back(+ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +owner: Nat, +i: Nat, +l: Nat, +b: Nat, ls: W.Locals) -> W.Locals:
  +cols : W.Slot = W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}
  +rows : W.Slot = W.Rows{b,704n,cols,ys}
  addr : W.Slot = W.Record{Nat.add(b,Nat.mul(i,704n)),0n,W.RowData{704n,W.project(cols,S.row_at(ys,i))}}
  W.SetAt{5n,W.Long{D.value(ys,i,1n)},W.SetAt{9n,addr,W.SetAt{6n,rows,
    W.SetAt{9n,F.field(frames(ys,f,island,l,b),256n),ready(ys,f,island,owner,i,l,b,ls)}}}}

def one(+ys: List<&2,List<&2,Nat>>, +f: Nat, island: Nat, owner: Nat, +i: Nat, rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_le(Z.compare(i,0n))),S.word(f),Q.load(1n,Nat.cmp(i,S.rows(ys)),
    S.choose(S.bit(Nat.is_ne(D.value(ys,i,0n),owner)),
      S.choose(S.bit(Bool.not(Nat.is_eq(i,island))),rest,S.word(f)),S.word(i))))

def stop(+limit: Nat, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +owner: Nat, +i: Nat, +l: Nat, +b: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,0n,ys,f,island,owner,i,l,b,m,ls) == one(ys,f,island,owner,i,S.Fault{}) : S.Value}:
  {==}

def next(+limit: Nat, +n: Nat, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +owner: Nat, +i: Nat, +l: Nat, +b: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,ys,f,island,owner,i,l,b,m,ls) ==
   one(ys,f,island,owner,i,run(limit,n,ys,f,island,owner,D.value(ys,i,1n),l,b,m,back(ys,f,island,owner,i,l,b,ls))) : S.Value}:
  {==}

def choice(+hit: Bool, +stop: Bool, +f: Nat, +i: Nat, +v: S.Value) ->
  {S.choose(S.bit(Bool.not(hit)),S.choose(S.bit(Bool.not(stop)),v,S.word(f)),S.word(i)) ==
   L.step(True{},True{},hit,stop,f,i,v) : S.Value}:
  match hit stop:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def visit(+sign: Cmp, +order: Cmp, +hit: Bool, +stop: Bool, +f: Nat, +i: Nat,
          +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_le(sign)),S.word(f),Q.load(1n,order,
    S.choose(S.bit(Bool.not(hit)),S.choose(S.bit(Bool.not(stop)),v,S.word(f)),S.word(i)))) ==
   L.step(Cmp.is_gt(sign),Cmp.is_lt(order),hit,stop,f,i,out) : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}:
      %ok : {S.choose(S.bit(False{}),S.word(f),Q.load(1n,order,
             S.choose(S.bit(Bool.not(hit)),S.choose(S.bit(Bool.not(stop)),v,S.word(f)),S.word(i)))) ==
             L.step(True{},Cmp.is_lt(order),hit,stop,f,i,_) : S.Value}
      F.terminal(order,S.choose(S.bit(Bool.not(hit)),S.choose(S.bit(Bool.not(stop)),v,S.word(f)),S.word(i)),
        L.step(True{},True{},hit,stop,f,i,v),choice(hit,stop,f,i,v))

def step(+n: Nat, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +owner: Nat, +i: Nat, +v: S.Value,
         ok: {v == L.scan(n,ys,f,island,owner,D.value(ys,i,1n)) : S.Value}) ->
  {one(ys,f,island,owner,i,v) == L.scan(1n+n,ys,f,island,owner,i) : S.Value}:
  visit(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(D.value(ys,i,0n),owner),Nat.is_eq(i,island),f,i,
    v,L.scan(n,ys,f,island,owner,D.value(ys,i,1n)),ok)

def simulate(n: Nat, +limit: Nat, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +owner: Nat, +i: Nat, +l: Nat, +b: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,n,ys,f,island,owner,i,l,b,m,ls) == L.scan(1n+n,ys,f,island,owner,i) : S.Value}:
  match n:
    case 0n:
      %step(0n,ys,f,island,owner,i,S.Fault{},{==}) : {run(limit,0n,ys,f,island,owner,i,l,b,m,ls) == _ : S.Value}
      stop(limit,ys,f,island,owner,i,l,b,m,ls)
    case 1n+ +k:
      +tail = back(ys,f,island,owner,i,l,b,ls)
      +j = D.value(ys,i,1n)
      +v = run(limit,k,ys,f,island,owner,j,l,b,m,tail)
      %step(1n+k,ys,f,island,owner,i,v,simulate(k,limit,ys,f,island,owner,j,l,b,m,tail)) :
        {run(limit,1n+k,ys,f,island,owner,i,l,b,m,ls) == _ : S.Value}
      next(limit,k,ys,f,island,owner,i,l,b,m,ls)

def decide(+flag: Bool, +sign: Cmp, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {S.choose(S.bit(flag),S.word(0n),S.choose(S.bit(Cmp.is_ge(sign)),v,S.word(0n))) ==
   L.decide(flag,Cmp.is_lt(sign),out) : S.Value}:
  match flag sign:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: ok
    case False{} GT{}: ok

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +key: Nat, +p: Nat, +l: Nat, +a: Nat, +h: Nat, +b: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,f,island,key,p,l,a,h,b),m,ys) == L.result(xs,ys,f,island,key) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +ls = entry(xs,ys,f,island,key,p,l,a,h,b)
  +owner = D.value(xs,key,7n)
  +flag = L.flags(xs,key)
  +sign = Z.compare(owner,0n)
  +v = run(n,S.rows(ys),ys,f,island,owner,f,l,b,m,ls)
  +out = L.scan(n,ys,f,island,owner,f)
  +order = Nat.cmp(key,S.rows(xs))
  %Equal.sym(S.Value,W.walk(T.code(),T.inputs(xs,ys,f,island,key,p,l,a,h,b),m,ys),
    dispatch(order,flag,sign,v),load(xs,ys,f,island,key,p,l,a,h,b,m)) :
    {_ == L.result(xs,ys,f,island,key) : S.Value}
  F.terminal(order,S.choose(S.bit(flag),S.word(0n),S.choose(S.bit(Cmp.is_ge(sign)),v,S.word(0n))),
    L.decide(flag,Cmp.is_lt(sign),out),decide(flag,sign,v,out,simulate(S.rows(ys),n,ys,f,island,owner,f,l,b,m,ls)))
