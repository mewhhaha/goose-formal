import Base
import ./KeywordMachine.bend as KM
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Backedge.bend as Edge
import ./Iteration.bend as I
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Token.bend as T
import ./TokenCompare.bend as K
import ./Capture.bend as C
import ./PROOF.bend as User
import ./Goose.bend as G
import ./TokenWindow.bend as X
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M


# The second comparison is inlined in the identifier branch. The
# linked word predicate has its own frame and its own loop.
def ops() -> W.Code:
  KM.last(Target.code())

def ready(+i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Length{V.size(a)},W.SetAt{13n,W.Index{i,V.size(a)},W.SetAt{12n,I.packed(M.right(c),V.data(b)),
  W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,M.base(M.left(c),a),W.SetAt{6n,W.Saved{},W.SetAt{5n,W.get(ls,5n),
  W.SetAt{4n,W.Flag{False{}},W.prefix(4n,ls)}}}}}}}}}}}

def update(+i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, ls: W.Locals) -> W.Locals:
  W.SetAt{13n,W.Index{1n+i,V.size(a)},W.SetAt{11n,W.Index{i,V.size(a)},
  W.SetAt{9n,W.Small{M.load(a,i)},ready(i,a,b,c,ls)}}}

def initial(+a: V.Range, c: M.Context) -> W.Locals:
  +c = c
  +n = V.size(a)
  W.SetAt{13n,W.Index{0n,n},W.SetAt{7n,M.base(M.left(c),a),W.SetAt{14n,W.Length{n},W.SetAt{13n,W.Long{0n},
  W.SetAt{4n,W.Flag{False{}},W.SetAt{11n,M.slot(M.left(c),a),M.saved(c)}}}}}}

def finish(f: W.Flow, +m: Nat) -> S.Value:
  yes : W.Code = W.Step{W.True32{},W.Step{W.Set{5n},W.Step{W.Get{4n},
    W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}}}}}
  save : W.Code = W.Step{W.Get{5n},W.Step{W.Set{3n},W.Step{W.Get{8n},
    W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}}}}}
  get : W.Code = W.Step{W.Get{3n},W.End{}}
  set : W.Code = W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}
  done : W.Code = W.Step{W.Get{6n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  compared = W.exec(save,W.leave(W.exec(yes,W.leave(f),m)),m)
  returned = W.exec(set,W.leave(W.leave(W.leave(W.exec(get,W.leave(compared),m)))),m)
  W.observe(W.exec(done,W.leave(returned),m))

def other(b: V.Range) -> V.Range:
  V.whole(V.data(b))

def attempt(n: Nat, i: Nat, a: V.Range, b: V.Range, c: M.Context, ls: W.Locals) -> S.Value:
  +c = c
  +m = M.policy(c)
  finish(I.run(n,ops(),ready(i,a,b,c,ls),m),m)

def after(n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, ls: W.Locals) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+k:
      attempt(k,1n+i,a,b,c,update(i,a,b,c,ls))

# Relate one execution of the selected instructions to the shared
# interval invariant for the inlined comparison.
def step(+n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals) ->
  {attempt(n,i,a,b,c,ls) == M.one(False{},i,a,other(b),after(n,i,a,b,c,ls)) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      {==}

def walk(n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals,
         lhs: V.Live(n,i,a), rhs: V.Live(n,i,other(b))) ->
  {attempt(n,i,a,b,c,ls) == S.bit(V.rest(n,i,a,other(b))) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(S.Value,attempt(0n,i,a,b,c,ls),M.one(False{},i,a,other(b),S.Fault{}),step(0n,i,a,b,c,ls)) :
        {_ == S.bit(True{}) : S.Value}
      M.stop(False{},i,a,other(b),lhs)
    case 1n+ +k:
      +r = other(b)
      +regs = update(i,a,b,c,ls)
      +next = attempt(k,1n+i,a,b,c,regs)
      %Equal.sym(S.Value,attempt(1n+k,i,a,b,c,ls),M.one(False{},i,a,r,next),step(1n+k,i,a,b,c,ls)) :
        {_ == S.bit(V.rest(1n+k,i,a,r)) : S.Value}
      M.advance(False{},k,i,a,r,next,V.read(k,i,a,lhs),V.read(k,i,r,rhs),
        u => v => walk(k,1n+i,a,b,c,regs,u,v))

def compared(+a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals, fit: V.Valid(a)) ->
  {S.choose(S.bit(Nat.is_eq(V.size(a),V.size(other(b)))),attempt(V.size(a),0n,a,b,c,ls),S.bit(False{})) ==
   S.bit(V.same(a,other(b))) : S.Value}:
  +r = other(b)
  +out = attempt(V.size(a),0n,a,b,c,ls)
  Q.dispatch(Nat.is_eq(V.size(a),V.size(r)),V.same(a,r),out,p => V.aligned(a,r,p),
    p => M.start(a,r,out,fit,V.valid(V.data(b)),Q.identical(V.size(a),V.size(r),p),
      u => v => walk(V.size(a),0n,a,b,c,ls,u,v)))

def previous(q: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
             +p: Nat, h: Nat, +token: Nat, +header: Nat, +args: W.Locals) -> W.Locals:
  +r = S.row_at(rows,id)
  +cells : W.Slot = W.Cell{8n,W.Full32{S.cell(r,1n)},W.Cell{12n,W.Full32{S.cell(r,2n)},W.Unknown{}}}
  +table : W.Slot = W.Rows{token,32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}},rows}
  +entry : W.Slot = W.Record{Nat.add(token,Nat.mul(id,32n)),0n,W.RowData{32n,cells}}
  +text = I.packed(p,data)
  +view : W.Slot = W.Header{h,text}
  +fields : W.Slot = W.Header{header,table}
  +before : W.Locals = W.SetAt{12n,I.packed(q,L.coro()),W.SetAt{11n,W.Long{id},
    W.SetAt{7n,W.get(args,0n),args}}}
  W.SetAt{14n,W.Long{T.stop(r)},W.SetAt{13n,W.Long{T.start(r)},W.SetAt{11n,text,W.SetAt{7n,view,
  W.SetAt{4n,entry,W.SetAt{13n,table,W.SetAt{4n,fields,W.SetAt{9n,fields,W.SetAt{8n,W.Flag{False{}},before}}}}}}}}}

def compared_at(+a: V.Range, +b: V.Range, +c: M.Context) -> S.Value:
  S.choose(S.bit(Nat.is_eq(V.size(a),V.size(b))),attempt(V.size(a),0n,a,b,c,initial(a,c)),S.bit(False{}))

def before(+args: W.Locals) -> W.Locals:
  W.SetAt{7n,W.get(args,1n),W.SetAt{6n,W.Saved{},args}}

def hit(args: W.Locals, ptr: Nat, kinds: List<&2,List<&2,Nat>>, i: Nat, v: Nat) -> W.Locals:
  +rows : W.Slot = W.Rows{ptr,32n,W.Column{30n,7n,W.Byte{},W.Unknown{}},kinds}
  W.SetAt{11n,W.Long{v},W.SetAt{13n,W.Long{i},W.SetAt{12n,rows,before(args)}}}

def eof(args: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{0n},before(args)}

def branches(+a: Bool,+b: Bool,+c: Bool,+d: Bool, out: S.Value) -> S.Value:
  S.choose(S.bit(a),S.bit(True{}),S.choose(S.bit(b),S.bit(True{}),
    S.choose(S.bit(c),S.bit(True{}),S.choose(S.bit(d),out,S.bit(False{})))))

def test(+v: Nat, out: S.Value) -> S.Value:
  branches(Nat.is_eq(v,61n),Nat.is_eq(v,65n),Nat.is_eq(v,62n),Nat.is_eq(v,1n),out)

def tested(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+out: S.Value) ->
  {branches(a,b,c,d,out) == L.either(L.either(L.either(S.bit(a),S.bit(b)),S.bit(c)),
    S.choose(S.bit(d),out,S.bit(False{}))) : S.Value}:
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} _:
      {==}

def entry(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat, +token: Nat, +header: Nat, +ahead: Nat, +q: Nat, +r: Nat, +m: Nat, +v: Nat) ->
  {KM.post(KM.flag(True{}),hit(Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r),ahead,kinds,S.sum(64n,id,1n),v),m) ==
   test(v,K.machine(data,rows,S.sum(64n,id,1n),L.coro(),
     compared_at(K.part(data,S.row_at(rows,S.sum(64n,id,1n))),V.whole(L.coro()),M.State{p,r,m,
       previous(r,data,rows,S.sum(64n,id,1n),p,h,token,header,hit(Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r),ahead,kinds,S.sum(64n,id,1n),v))}))) : S.Value}:
  +i = S.sum(64n,id,1n)
  +args = hit(Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r),ahead,kinds,i,v)
  +c : M.Context = M.State{p,r,m,previous(r,data,rows,i,p,h,token,header,args)}
  +a = K.part(data,S.row_at(rows,i))
  +b = V.whole(L.coro())
  +ls = ready(0n,a,b,c,initial(a,c))
  +flow = I.run(V.size(a),ops(),ls,m)
  +len = Nat.is_eq(V.size(a),V.size(b))
  %I.ended(flow,m) :
    {KM.post(KM.flag(True{}),args,m) == test(v,K.machine(data,rows,i,L.coro(),
      S.choose(S.bit(len),finish(_,m),S.bit(False{})))) : S.Value}
  {==}

def follows(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat, +token: Nat, +header: Nat, +ahead: Nat, +q: Nat, +r: Nat,+m: Nat,+v: Nat) ->
  {KM.post(KM.flag(True{}),hit(Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r),ahead,kinds,S.sum(64n,id,1n),v),m) ==
   L.allowed(S.word(v),X.same(data,rows,S.sum(64n,id,1n),L.coro())) : S.Value}:
  +i = S.sum(64n,id,1n)
  +args = hit(Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r),ahead,kinds,i,v)
  +c : M.Context = M.State{p,r,m,previous(r,data,rows,i,p,h,token,header,args)}
  +a = K.part(data,S.row_at(rows,i))
  +b = V.whole(L.coro())
  +out = compared_at(a,b,c)
  +machine = K.machine(data,rows,i,L.coro(),out)
  %Equal.sym(S.Value,KM.post(KM.flag(True{}),args,m),test(v,machine),entry(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r,m,v)) :
    {_ == L.allowed(S.word(v),X.same(data,rows,i,L.coro())) : S.Value}
  %K.result(data,rows,i,L.coro(),out,fit => compared(a,b,c,initial(a,c),fit)) :
    {test(v,machine) == L.allowed(S.word(v),_) : S.Value}
  tested(Nat.is_eq(v,61n),Nat.is_eq(v,65n),Nat.is_eq(v,62n),Nat.is_eq(v,1n),machine)

def decide(+hi: Cmp, +inside: Cmp, +v: Nat, +word: S.Value, +other: S.Value, +real: S.Value, +empty: S.Value,
           ok: {real == L.test(word,L.allowed(S.word(v),other)) : S.Value},
           zero: {empty == L.test(word,S.bit(False{})) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(hi)),S.choose(S.bit(Cmp.is_ge(inside)),S.Fault{},
     S.choose(S.bit(Cmp.is_lt(inside)),real,S.Fault{})),empty) ==
   L.ready(word,S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.within(Cmp.is_lt(inside),S.word(v))),other) : S.Value}:
  match hi inside:
    case LT{} LT{}:
      ok
    case LT{} EQ{}:
      {==}
    case LT{} GT{}:
      {==}
    case EQ{} _:
      zero
    case GT{} _:
      zero

def Target.execution(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r,m):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +record = record
  +cursor = cursor
  +p = p
  +h = h
  +token = token
  +header = header
  +ahead = ahead
  +q = q
  +r = r
  +m = m
  +ys = L.keyword()
  +args = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r)
  +i = S.sum(64n,id,1n)
  +v = S.cell(S.row_at(kinds,i),7n)
  +ls = hit(args,ahead,kinds,i,v)
  +zero = eof(args)
  +base : W.Locals = W.shared(args)
  +f = KM.run(KM.frame(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base),m)
  +proof = KM.word(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base,m)
  +value = L.check(kind,half,X.same(data,rows,id,ys))
  +other = X.same(data,rows,i,L.coro())
  +next = L.look(S.Modulo{m},id,end,kinds)
  +actual = G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Modulo{m})
  %Equal.sym(S.Value,actual,User.expr(S.Modulo{m},data,rows,id,end,kinds,kind,half),User.exact(S.Modulo{m},data,rows,id,end,kinds,kind,half)) :
    {W.run(Target.code(),args,m) == _ : S.Value}
  %proof : {W.run(Target.code(),args,m) == L.ready(_,next,other) : S.Value}
  decide(Z.compare(i,end),Nat.cmp(i,S.rows(kinds)),v,KM.classify(f),other,KM.post(f,ls,m),KM.post(f,zero,m),
    KM.compose(f,ls,m,L.allowed(S.word(v),other),follows(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token,header,ahead,q,r,m,v),{==},
    %Equal.sym(S.Value,KM.classify(f),value,proof) : KM.Known(_)
    KM.known(kind,half,T.valid(data,rows,id),V.same(X.selected(data,rows,id),V.whole(ys)))),
    KM.compose(f,zero,m,S.bit(False{}),{==},{==},
    %Equal.sym(S.Value,KM.classify(f),value,proof) : KM.Known(_)
    KM.known(kind,half,T.valid(data,rows,id),V.same(X.selected(data,rows,id),V.whole(ys)))))
