import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capture.bend as T
import ./Chains.bend as C
import ./Edges.bend as E
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./ListLinks.bend as L
import ./Model.bend as Model
import ./Refine.bend as R
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def read(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{neg,skip,G.Let{t0,tail,G.Let{t1,patch,
        G.Return{G.Revise{table,G.Pair{pos,G.Pair{key,G.Cast32{G.Let{slot,initial,
          G.Walk{r,t,s,test,stop,found,G.Widen32{x},finish}}}}}}}}}}}:
      x
    case _:
      G.Abort{}

def loop(n: Nat) -> G.Expr:
  +cell = read(T.tree())
  G.walk(n,5n,G.Binary{S.SignedGe32{},cell,G.Integer{0n}},G.Boolean{False{}},G.Abort{},
    G.Widen32{cell},G.Name{5n})

def load(table: S.Value, i: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,table,S.apply(~S.pair,i,S.word(k)))

def round(+v: S.Value, +last: S.Value, rest: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe32{},S.Exact{},v,S.word(0n)),
    S.seq(S.widen32(v),rest),last)

def one(+n: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{5n,v,env},p) ==
   round(load(G.lookup(env,3n),v,6n),v,G.execute(loop(n),
    G.Bind{5n,S.widen32(load(G.lookup(env,3n),v,6n)),G.Bind{5n,v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{5n,v,env},p) == Model.walk(n,G.lookup(env,3n),v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +cell = load(G.lookup(env,3n),v,6n)
      %translate(k,G.Bind{5n,v,env},S.widen32(cell),p) :
        {G.execute(loop(1n+k),G.Bind{5n,v,env},p) == round(cell,v,_) : S.Value}
      one(k,env,v,p)

def store(tab: S.Value, pos: S.Value, key: Nat, v: S.Value) -> S.Value:
  S.apply(~S.revise,tab,S.apply(~S.pair,pos,S.apply(~S.pair,S.word(key),v)))

def old(xs: List<&2,List<&2,Nat>>, a: Nat) -> S.Value:
  load(S.table(xs),S.word(a),5n)

def patch(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: S.Policy) -> S.Value:
  +v = S.cast32(p,S.word(b))
  +tail = old(xs,a)
  S.choose(S.binary(S.SignedLt32{},p,tail,S.word(0n)),
    store(S.table(xs),S.word(a),4n,v),store(S.table(xs),S.widen32(tail),6n,v))

def done(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: S.Policy, endpoint: S.Value) -> S.Value:
  +tab = patch(xs,a,b,p)
  S.choose(S.bit(Cmp.is_lt(Z.compare(b,0n))),S.table(xs),S.seq(old(xs,a),
    S.seq(tab,store(tab,S.word(a),5n,S.cast32(p,endpoint)))))

def program(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: S.Policy) -> S.Value:
  done(xs,a,b,p,Model.walk(n,patch(xs,a,b,p),S.word(b)))

def source(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,a,b),p) == program(1n+S.rows(xs),xs,a,b,p) : S.Value}:
  env : G.Env = G.Bind{3n,patch(xs,a,b,p),G.Bind{4n,old(xs,a),T.inputs(xs,a,b)}}
  %translate(1n+S.rows(xs),env,S.word(b),p) :
    {G.eval(T.tree(),T.inputs(xs,a,b),p) == done(xs,a,b,p,_) : S.Value}
  {==}

def translation(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) ->
  {Model.run(xs,a,b) == G.eval(T.tree(),T.inputs(xs,a,b),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a,b),S.Exact{}),Model.run(xs,a,b),
    source(xs,a,b,S.Exact{}))

def absent(k: Nat, v: Nat, c: Nat, neq: A.Truth(Bool.not(Nat.is_eq(k,c)))) ->
  {S.cell(S.set_cell(Nil{},k,v),c) == 0n : Nat}:
  match k c:
    case 0n 0n: match neq:
    case 0n 1n+n: {==}
    case 1n+n 0n: {==}
    case 1n+n 1n+m: absent(n,v,m,neq)

def other(row: List<&2,Nat>, k: Nat, v: Nat, c: Nat, neq: A.Truth(Bool.not(Nat.is_eq(k,c)))) ->
  {S.cell(S.set_cell(row,k,v),c) == S.cell(row,c) : Nat}:
  match row k c:
    case Nil{} a b: absent(a,v,b,neq)
    case h <> t 0n 0n: match neq:
    case h <> t 0n 1n+n: {==}
    case h <> t 1n+n 0n: {==}
    case h <> t 1n+n 1n+m: other(t,n,v,m,neq)

# Neither a different row nor a different column is changed.
def frame(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, v: Nat, +j: Nat, +c: Nat,
          different: A.Truth(Bool.not(Bool.and(Nat.is_eq(i,j),Nat.is_eq(k,c))))) ->
  {Laws.cell(L.replace(xs,i,k,v),j,c) == Laws.cell(xs,j,c) : Nat}:
  match xs i j:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: other(h,k,v,c,different)
    case h <> t 0n 1n+n: {==}
    case h <> t 1n+n 0n: {==}
    case h <> t 1n+n 1n+m: frame(t,n,k,v,m,c,different)

def size(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Nat) ->
  {S.rows(L.replace(xs,i,k,v)) == S.rows(xs) : Nat}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> +t 1n+n:
      %size(t,n,k,v) : {1n+S.rows(L.replace(t,n,k,v)) == 1n+_ : Nat}
      {==}

def next(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.link(True{},Laws.cell(xs,i,6n))

def follow(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  C.follow(n,xs,6n,True{},Laws.gate(),i)

def pick(b: Bool, +v: S.Value, +w: S.Value) ->
  {S.choose(S.bit(b),v,w) == Bool.pick(S.Value,b,v,w) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def guard(inrange: Bool, +x: Nat, +i: Nat, +rest: S.Value) ->
  {round(S.within(inrange,S.word(x)),S.word(i),rest) ==
   C.select(False{},inrange,Cmp.is_ge(Z.compare32(x,0n)),i,rest) : S.Value}:
  match inrange:
    case False{}: {==}
    case True{}: pick(Cmp.is_ge(Z.compare32(x,0n)),rest,S.word(i))

def connect_step(+k: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, inside: Bool, +x: Nat,
     eq: {Model.walk(k,S.table(xs),S.word(S.link(True{},x))) == follow(k,xs,S.link(True{},x)) : S.Value}) ->
  {round(S.within(inside,S.word(x)),S.word(i),
    Model.walk(k,S.table(xs),S.widen32(S.within(inside,S.word(x))))) ==
   C.select(False{},inside,Cmp.is_ge(Z.compare32(x,0n)),i,follow(k,xs,S.link(True{},x))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      %eq : {round(S.word(x),S.word(i),Model.walk(k,S.table(xs),S.word(S.link(True{},x)))) ==
        C.select(False{},True{},Cmp.is_ge(Z.compare32(x,0n)),i,_) : S.Value}
      guard(True{},x,i,Model.walk(k,S.table(xs),S.word(S.link(True{},x))))

def connect(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.walk(n,S.table(xs),S.word(i)) == follow(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +x = Laws.cell(xs,i,6n)
      +inside = Nat.is_lt(i,S.rows(xs))
      %connect_step(k,xs,i,inside,x,connect(k,xs,next(xs,i))) :
        {Model.walk(1n+k,S.table(xs),S.word(i)) == _ : S.Value}
      {==}

def positive(+x: Nat, h: {Z.high(31n,x) == False{} : Bool}) ->
  {S.fits32(S.word(x)) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(31n,x),False{},h) :
    {Bool.or(Bool.not(_),Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)) == True{} : Bool}
  {==}

def step_fit(-P: Type, +x: Nat, sign: Bool, inside: Bool, seen: Bool,
             eq: {Z.high(31n,x) == sign : Bool},
             ok: C.Step(False{},inside,seen,Cmp.is_ge(Z.order(sign,False{},x,0n))),
             use: C.Step(False{},inside,seen,Cmp.is_ge(Z.order(sign,False{},x,0n))) ->
                  {S.fits32(S.word(B.fill(sign,32n,32n,x))) == True{} : Bool} -> P) -> P:
  match sign inside seen:
    case True{} True{} False{}: match ok:
    case False{} True{} False{}: use(ok,positive(x,eq))
    case _ False{} _: match ok:
    case _ True{} True{}: match ok:

def Path(ids: List<&2,Nat>, xs: List<&2,List<&2,Nat>>, seen: List<&2,Nat>, i: Nat, j: Nat) -> Type:
  C.Path(ids,xs,6n,True{},Laws.gate(),seen,i,j)

def at_end(-P: Type, +xs: List<&2,List<&2,Nat>>, +seen: List<&2,Nat>, +i: Nat,
           use: Path(Nil{},xs,seen,i,i) -> {S.fits32(S.word(i)) == True{} : Bool} -> P,
           stop: C.Done(False{},Nat.is_lt(i,S.rows(xs)),S.seen(seen,i),S.follows(Laws.gate(),i,S.row_at(xs,i))),
           fit: {S.fits32(S.word(i)) == True{} : Bool}) -> P:
  use(({==},stop),fit)

def terminal(-P: Type, ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +seen: List<&2,Nat>, +i: Nat, +j: Nat,
             fit: {S.fits32(S.word(i)) == True{} : Bool}, path: Path(ids,xs,seen,i,j),
             use: Path(ids,xs,seen,i,j) -> {S.fits32(S.word(j)) == True{} : Bool} -> P) -> P:
  match ids:
    case Nil{}:
      (eq,stop) = path
      at_end(P,xs,seen,i,
        %Equal.sym(Nat,i,j,eq) :
          (Path(Nil{},xs,seen,i,_) -> {S.fits32(S.word(_)) == True{} : Bool} -> P)
        use,stop,fit)
    case head <> +rest:
      (eq,step,more) = path
      +x = Laws.cell(xs,i,6n)
      step_fit(P,x,Z.high(31n,x),Nat.is_lt(i,S.rows(xs)),S.seen(seen,i),{==},step,
        here => small => terminal(P,rest,xs,i <> seen,next(xs,i),j,small,more,
          tail => result => use((eq,here,tail),result)))

def Commit(ys: List<&2,List<&2,Nat>>, a: Nat, b: Nat, v: S.Value) -> Type:
  (&out:S.Atom -> {v == S.Good{out} : S.Value} & Laws.Linked(ys,a,b,out))

def finish(+rows: S.Value, +a: Nat, p: S.Policy, endpoint: S.Value) -> S.Value:
  S.seq(rows,store(rows,S.word(a),5n,S.cast32(p,endpoint)))

def commit(n: Nat, +rows: S.Value, a: Nat, b: Nat, p: S.Policy) -> S.Value:
  finish(rows,a,p,Model.walk(n,rows,S.word(b)))

def ending(+ys: List<&2,List<&2,Nat>>, +a: Nat, +j: Nat,
           valid: {Nat.is_lt(a,S.rows(ys)) == True{} : Bool}, fit: {S.fits32(S.word(j)) == True{} : Bool}) ->
  {finish(S.table(ys),a,S.Exact{},S.word(j)) == S.table(L.replace(ys,a,5n,B.low(32n,j))) : S.Value}:
  %Equal.sym(Bool,S.fits32(S.word(j)),True{},fit) :
    {store(S.table(ys),S.word(a),5n,S.within(_,S.word(B.low(32n,j)))) ==
     S.table(L.replace(ys,a,5n,B.low(32n,j))) : S.Value}
  L.allowed(ys,a,5n,B.low(32n,j),valid)

def narrow(-P: Type, ok: Bool, proof: {ok == True{} : Bool},
           use: {ok == True{} : Bool} -> {ok == True{} : Bool} -> P) -> P:
  match ok:
    case True{}: use({==},{==})
    case False{}:
      Empty.absurd(P,%Equal.sym(Bool,False{},True{},proof) : A.Truth(_) Unit{})

def complete(+ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
             valid: {Nat.is_lt(a,S.rows(ys)) == True{} : Bool},
             fit: {S.fits32(S.word(b)) == True{} : Bool},
             answer: C.Answer(1n+S.rows(ys),ys,6n,True{},Laws.gate(),Nil{},b,follow(1n+S.rows(ys),ys,b))) ->
  Commit(ys,a,b,commit(1n+S.rows(ys),S.table(ys),a,b,S.Exact{})):
  (+ids,+j,path,len,end) = answer
  +n : Nat = 1n+S.rows(ys)
  terminal(Commit(ys,a,b,commit(n,S.table(ys),a,b,S.Exact{})),ids,ys,Nil{},b,j,fit,path,
    checked => small => narrow(Commit(ys,a,b,commit(n,S.table(ys),a,b,S.Exact{})),S.fits32(S.word(j)),small,
      save => last =>
        (S.Table{L.replace(ys,a,5n,B.low(32n,j))},
         %Equal.sym(S.Value,Model.walk(n,S.table(ys),S.word(b)),S.word(j),
            Equal.trans(S.Value,Model.walk(n,S.table(ys),S.word(b)),follow(n,ys,b),S.word(j),
              connect(n,ys,b),end)) :
           {finish(S.table(ys),a,S.Exact{},_) == S.table(L.replace(ys,a,5n,B.low(32n,j))) : S.Value}
         ending(ys,a,j,valid,save),
         ids,j,checked,len,last,{==})))

def check(+xs: List<&2,List<&2,Nat>>, b: Nat, update: S.Value) -> S.Value:
  S.chain(S.update(update,S.put(4n,S.table(xs),S.blank()),4n),
    +r => S.check_path(S.word(b),S.member(r,4n),6n,True{},Laws.gate()))

def linked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
           valid: {Nat.is_lt(a,S.rows(xs)) == True{} : Bool}, fit: {S.fits32(S.word(b)) == True{} : Bool},
           len: {S.rows(ys) == S.rows(xs) : Nat},
           ok: {check(xs,b,S.table(ys)) == S.bit(True{}) : S.Value}) ->
  Commit(ys,a,b,commit(1n+S.rows(xs),S.table(ys),a,b,S.Exact{})):
  go : {Nat.is_lt(a,S.rows(xs)) == True{} : Bool} -> Commit(ys,a,b,commit(1n+S.rows(xs),S.table(ys),a,b,S.Exact{})) =
    %len : ({Nat.is_lt(a,_) == True{} : Bool} -> Commit(ys,a,b,commit(1n+_,S.table(ys),a,b,S.Exact{})))
    allowed => complete(ys,a,b,allowed,fit,C.finite(ys,6n,True{},Laws.gate(),b,ok))
  go(valid)

def impossible(-P: Type, wrong: {S.Fault{} == S.bit(True{}) : S.Value}) -> P:
  Empty.absurd(P,%Equal.sym(S.Value,S.Fault{},S.bit(True{}),wrong) : R.Defined(_) Unit{})

def accepted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, inside: Bool,
             valid: {Nat.is_lt(a,S.rows(xs)) == True{} : Bool}, fit: {S.fits32(S.word(b)) == True{} : Bool},
             len: {S.rows(ys) == S.rows(xs) : Nat},
             ok: {check(xs,b,S.within(inside,S.table(ys))) == S.bit(True{}) : S.Value}) ->
  Commit(ys,a,b,commit(1n+S.rows(xs),S.within(inside,S.table(ys)),a,b,S.Exact{})):
  match inside:
    case True{}: linked(xs,ys,a,b,valid,fit,len,ok)
    case False{}: impossible(Commit(ys,a,b,S.Fault{}),ok)

def written(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, b: Nat, fit: Bool) -> S.Value:
  store(S.table(xs),S.word(i),k,S.within(fit,S.word(B.low(32n,b))))

def amended(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +i: Nat, +k: Nat, fit: Bool,
            valid: {Nat.is_lt(a,S.rows(xs)) == True{} : Bool}, small: {S.fits32(S.word(b)) == fit : Bool}) ->
  {check(xs,b,written(xs,i,k,b,fit)) == S.bit(True{}) : S.Value} ->
  Commit(L.replace(xs,i,k,B.low(32n,b)),a,b,commit(1n+S.rows(xs),written(xs,i,k,b,fit),a,b,S.Exact{})):
  match fit:
    case False{}: ok => impossible(Commit(L.replace(xs,i,k,B.low(32n,b)),a,b,S.Fault{}),ok)
    case True{}:
      +v = B.low(32n,b)
      +ys = L.replace(xs,i,k,v)
      %Equal.sym(S.Value,S.set_row(xs,i,k,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(ys)),L.edit(xs,i,k,v)) :
        ({check(xs,b,_) == S.bit(True{}) : S.Value} -> Commit(ys,a,b,commit(1n+S.rows(xs),_,a,b,S.Exact{})))
      ok => accepted(xs,ys,a,b,Nat.is_lt(i,S.rows(xs)),valid,small,size(xs,i,k,v),ok)

def change(+xs: List<&2,List<&2,Nat>>, +b: Nat, i: Nat, k: Nat) -> S.Value:
  written(xs,i,k,b,S.fits32(S.word(b)))

def choose(empty: Bool, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, t: Nat,
           valid: {Nat.is_lt(a,S.rows(xs)) == True{} : Bool},
           ok: {S.choose(S.bit(empty),check(xs,b,change(xs,b,a,4n)),
                  check(xs,b,change(xs,b,S.link(True{},t),6n))) == S.bit(True{}) : S.Value}) ->
  (&out:S.Atom -> {commit(1n+S.rows(xs),S.choose(S.bit(empty),change(xs,b,a,4n),
     change(xs,b,S.link(True{},t),6n)),a,b,S.Exact{}) == S.Good{out} : S.Value} &
     Laws.Update(empty,xs,a,b,t,out)):
  match empty:
    case True{}: amended(xs,a,b,a,4n,S.fits32(S.word(b)),valid,{==},ok)
    case False{}: amended(xs,a,b,S.link(True{},t),6n,S.fits32(S.word(b)),valid,{==},ok)

def guard_value(v: S.Value) -> S.Value:
  S.binary(S.SignedLt32{},S.Exact{},v,S.word(0n))

def allowed(+xs: List<&2,List<&2,Nat>>, a: Nat, +b: Nat, +v: S.Value) -> S.Value:
  S.choose(guard_value(v),check(xs,b,change(xs,b,a,4n)),
    check(xs,b,store(S.table(xs),S.widen32(v),6n,S.cast32(S.Exact{},S.word(b)))))

def update(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +v: S.Value) -> S.Value:
  S.seq(v,commit(1n+S.rows(xs),S.choose(guard_value(v),change(xs,b,a,4n),
    store(S.table(xs),S.widen32(v),6n,S.cast32(S.Exact{},S.word(b)))),a,b,S.Exact{}))

def initial(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +t: Nat, inside: Bool,
            valid: {Nat.is_lt(a,S.rows(xs)) == inside : Bool},
            ok: {allowed(xs,a,b,S.within(inside,S.word(t))) == S.bit(True{}) : S.Value}) ->
  (&out:S.Atom -> {update(xs,a,b,S.within(inside,S.word(t))) == S.Good{out} : S.Value} &
     Laws.Update(Cmp.is_lt(Z.compare32(t,0n)),xs,a,b,t,out)):
  match inside:
    case True{}: choose(Cmp.is_lt(Z.compare32(t,0n)),xs,a,b,t,valid,ok)
    case False{}:
      impossible((&out:S.Atom -> {S.Fault{} == S.Good{out} : S.Value} &
        Laws.Update(Cmp.is_lt(Z.compare32(t,0n)),xs,a,b,t,out)),ok)

def dispatch(skip: Bool, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
             ok: {S.choose(S.bit(skip),S.bit(True{}),allowed(xs,a,b,old(xs,a))) == S.bit(True{}) : S.Value}) ->
  (&out:S.Atom -> {S.choose(S.bit(skip),S.table(xs),update(xs,a,b,old(xs,a))) == S.Good{out} : S.Value} &
    Laws.Post(skip,xs,a,b,out)):
  match skip:
    case True{}: (S.Table{xs},{==},{==})
    case False{}: initial(xs,a,b,Laws.cell(xs,a,5n),Nat.is_lt(a,S.rows(xs)),{==},ok)

def Laws.transition(xs,a,b,ok):
  +b = b
  dispatch(Cmp.is_lt(Z.compare(b,0n)),xs,a,b,ok)

def total(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
          answer: (&out:S.Atom -> {Model.run(xs,a,b) == S.Good{out} : S.Value} &
            Laws.Post(Cmp.is_lt(Z.compare(b,0n)),xs,a,b,out))) ->
  (&out:S.Atom -> {Model.run(xs,a,b) == S.Good{out} : S.Value}):
  (out,eq,post) = answer
  (out,eq)

def Safety.total(xs,a,b,ok):
  +xs = xs
  +a = a
  +b = b
  total(xs,a,b,Laws.transition(xs,a,b,ok))

# Existing tail 1 gains a link to 2. Child 2 leads to 3, which
# has the sign bit set in its next field.
def nonempty(+x: Nat, eq: {Z.high(31n,x) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> &a:Nat -> &b:Nat ->
    {G.eval(Req.entry(),T.inputs(xs,a,b),S.Exact{}) == S.bit(True{}) : S.Value}):
  +xs : List<&2,List<&2,Nat>> =
    [[0n,0n,0n,0n,1n,1n],[],[0n,0n,0n,0n,0n,0n,3n],[0n,0n,0n,0n,0n,0n,x]]
  ys = L.replace(xs,1n,6n,2n)
  (xs,(0n,(2n,
    %Equal.sym(Bool,Z.high(31n,x),True{},eq) :
      {S.bit(Bool.or(Bool.not(Cmp.is_ge(Z.order(_,False{},x,0n))),
        S.acyclic(3n,ys,6n,True{},Laws.gate(),[3n,2n],S.link(True{},x)))) == S.bit(True{}) : S.Value}
    {==})))

def Safety.satisfiable():
  nonempty(Z.weight(31n),E.min_sign(31n))
