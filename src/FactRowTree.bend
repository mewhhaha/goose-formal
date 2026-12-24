import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./RowSlot.bend as R
import ./ListLinks.bend as L
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./FactRow.bend as Q
import ./FactRowSource.bend as V
import ./FactRowWalk.bend as K

# The new entry number goes into the slot first.
def wrote(+t: Q.Facts, +k: Q.Sought, +p: S.Policy, v: S.Value) -> S.Value:
  S.chain(S.update(v,Q.record(t),6n),+r => K.row(r,S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p))

def slotted(b: Bool, +t: Q.Facts, +k: Q.Sought, +i: Nat, +e: Nat, +p: S.Policy) -> S.Value:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      S.within(b,S.within(Nat.is_lt(n,S.rows(ys)),Q.grown(n,Q.record(Q.Facts{xs,R.put([a,f,d],ys,n,0n),S.replaced(zs,i,0n,e),n,o}),p)))

def landed(b: Bool, +t: Q.Facts, +k: Q.Sought, +i: Nat, +e: Nat, +p: S.Policy) ->
  {wrote(t,k,p,S.within(b,S.table(S.replaced(Q.table(t),i,0n,e)))) == slotted(b,t,k,i,e,p) : S.Value}:
  match b t k:
    case False{} Q.Facts{xs,ys,zs,n,o} Q.Sought{a,f,d}: {==}
    case True{} Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      K.entered(Nat.is_lt(n,S.rows(ys)),xs,ys,S.replaced(zs,i,0n,e),n,o,a,f,d,p,{==})

def numbered(+t: Q.Facts, +k: Q.Sought, +i: Nat, +e: Nat, +p: S.Policy) ->
  {wrote(t,k,p,S.set_row(Q.table(t),i,0n,e)) == slotted(Nat.is_lt(i,S.rows(Q.table(t))),t,k,i,e,p) : S.Value}:
  %Equal.sym(S.Value,S.set_row(Q.table(t),i,0n,e),S.within(Nat.is_lt(i,S.rows(Q.table(t))),S.table(S.replaced(Q.table(t),i,0n,e))),L.edit(Q.table(t),i,0n,e)) :
    {wrote(t,k,p,_) == slotted(Nat.is_lt(i,S.rows(Q.table(t))),t,k,i,e,p) : S.Value}
  landed(Nat.is_lt(i,S.rows(Q.table(t))),t,k,i,e,p)

def numbering(+t: Q.Facts, +i: Nat, v: S.Value) -> S.Value:
  S.apply(~S.revise,S.table(Q.table(t)),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),v)))

def unnumbered(+t: Q.Facts, +k: Q.Sought, +p: S.Policy) -> {wrote(t,k,p,S.Fault{}) == S.Fault{} : S.Value}:
  match t:
    case Q.Facts{xs,ys,zs,n,o}: {==}

def narrowed(ok: Bool, +t: Q.Facts, +k: Q.Sought, +i: Nat, +e: Nat, +p: S.Policy) ->
  {wrote(t,k,p,numbering(t,i,S.within(ok,S.word(e)))) == S.seq(S.within(ok,S.word(e)),slotted(Nat.is_lt(i,S.rows(Q.table(t))),t,k,i,e,p)) : S.Value}:
  match ok:
    case True{}: numbered(t,k,i,e,p)
    case False{}: unnumbered(t,k,p)

def cast(+n: Nat, +t: Q.Facts, +k: Q.Sought, +i: Nat, p: S.Policy) ->
  {wrote(t,k,p,numbering(t,i,Q.number(n,p))) == S.seq(Q.number(n,p),slotted(Nat.is_lt(i,S.rows(Q.table(t))),t,k,i,B.low(32n,n),p)) : S.Value}:
  match p:
    case S.Exact{}: narrowed(S.fits32(S.word(n)),t,k,i,B.low(32n,n),S.Exact{})
    case S.Modulo{+m}: numbered(t,k,i,B.low(32n,n),S.Modulo{m})

def added(+t: Q.Facts, +k: Q.Sought, +i: Nat, +p: S.Policy) ->
  {K.insertion(Q.record(t),S.word(i),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p) == Q.insert(t,k,i,p) : S.Value}:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      +tt : Q.Facts = Q.Facts{xs,ys,zs,n,o}
      +kk : Q.Sought = Q.Sought{a,f,d}
      %cast(n,tt,kk,i,p) : {K.insertion(Q.record(tt),S.word(i),S.word(a),S.word(f),S.word(d),p) ==
        S.choose(S.bit(Nat.is_eq(n,S.rows(ys))),Q.record(Q.Facts{xs,ys,zs,n,True{}}),_) : S.Value}
      {==}

# The policy decides only whether a sum outside the range is a fault.
def bounded(ok: Bool, +s: Nat, +m: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.binary(S.BitAnd{64n},S.Exact{},S.checked(ok,s),S.word(m)),f) ==
   S.seq(S.binary(S.BitAnd{64n},S.Exact{},S.checked(ok,s),S.word(m)),f(S.word(B.masked(64n,s,m)))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def stepped(p: S.Policy, +i: Nat, +m: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(Q.step(i,m,p),f) == S.seq(Q.step(i,m,p),f(S.word(Q.next(i,m)))) : S.Value}:
  match p:
    case S.Exact{}: bounded(S.safe(S.Plus{},63n,i,1n),S.sum(64n,i,1n),m,f)
    case S.Modulo{q}: {==}

def going(+t: Q.Facts, +k: Q.Sought, +m: Nat, +i: Nat, +p: S.Policy, -more: S.Value, -next: S.Value, same: {next == more : S.Value}) ->
  {K.look(Q.record(t),S.word(Q.entry(Q.table(t),i)),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p,next,
      K.insertion(Q.record(t),S.word(i),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p)) ==
   S.choose(S.bit(Q.used(Q.entry(Q.table(t),i))),Q.checked(t,k,i,p,more),Q.insert(t,k,i,p)) : S.Value}:
  +end = K.insertion(Q.record(t),S.word(i),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p)
  +u = S.bit(Q.used(Q.entry(Q.table(t),i)))
  %same : {K.look(Q.record(t),S.word(Q.entry(Q.table(t),i)),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p,next,end) == S.choose(u,Q.checked(t,k,i,p,_),Q.insert(t,k,i,p)) : S.Value}
  %added(t,k,i,p) : {K.look(Q.record(t),S.word(Q.entry(Q.table(t),i)),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p,next,end) == S.choose(u,Q.checked(t,k,i,p,next),_) : S.Value}
  K.live(t,k,i,p,next,end)

# The slot read by a visit, and what follows when the visit goes on.
def visited(b: Bool, +t: Q.Facts, +k: Q.Sought, +m: Nat, +i: Nat, +p: S.Policy, f: @+v:S.Value -> S.Value) ->
  {K.look(Q.record(t),S.within(b,S.word(Q.entry(Q.table(t),i))),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p,
      S.bind(K.advance(S.within(b,S.word(Q.entry(Q.table(t),i))),S.word(i),S.word(m),p),f),
      K.insertion(Q.record(t),S.word(i),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p)) ==
   S.within(b,S.choose(S.bit(Q.used(Q.entry(Q.table(t),i))),Q.checked(t,k,i,p,S.seq(Q.step(i,m,p),f(S.word(Q.next(i,m))))),Q.insert(t,k,i,p))) : S.Value}:
  match b:
    case False{}: {==}
    case True{}: going(t,k,m,i,p,S.seq(Q.step(i,m,p),f(S.word(Q.next(i,m)))),S.bind(Q.step(i,m,p),f),stepped(p,i,m,f))

# The source keeps the slot number in variable 5. Every visit binds it
# again, and nothing else changes.
def walk(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{_,_,G.Let{_,_,G.Let{_,_,w}}}}: w
    case _: G.Abort{}

def part(t: G.Expr, n: Nat) -> G.Expr:
  match t n:
    case G.Walk{r,f,s,test,stop,found,step,finish} 0n: test
    case G.Walk{r,f,s,test,stop,found,step,finish} 1n: stop
    case G.Walk{r,f,s,test,stop,found,step,finish} 2n: found
    case G.Walk{r,f,s,test,stop,found,step,finish} 3n: step
    case G.Walk{r,f,s,test,stop,found,step,finish} _: finish
    case _ _: G.Abort{}

def eval(n: Nat, +e: G.Env, +v: S.Value, p: S.Policy) -> S.Value:
  +w = walk(C.tree())
  G.execute(G.walk(n,5n,part(w,0n),part(w,1n),part(w,2n),part(w,3n),part(w,4n)),G.Bind{5n,v,e},p)

def round(+r: S.Value, +a: S.Value, +f: S.Value, +d: S.Value, +m: S.Value, +v: S.Value, +p: S.Policy, go: @+v:S.Value -> S.Value) -> S.Value:
  +s = V.cell(r,6n,v,0n)
  K.look(r,s,a,f,d,p,S.bind(K.advance(s,v,m,p),go),K.insertion(r,v,a,f,d,p))

def unfolded(+n: Nat, +e: G.Env, +v: S.Value, p: S.Policy) ->
  {eval(1n+n,e,v,p) == round(G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,2n),G.lookup(e,3n),G.lookup(e,4n),v,p,+u => eval(n,G.Bind{5n,v,e},u,p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

# The checked model binds the slot value once for the whole visit.
def once(+r: S.Value, +s: S.Value, +a: S.Value, +f: S.Value, +d: S.Value, +m: S.Value, +v: S.Value, go: @+v:S.Value -> S.Value, finish: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe32{},S.Exact{},s,S.word(0n)),
    S.bind(s,+w => S.choose(S.binary(S.Eq{},S.Exact{},V.cell(r,5n,S.widen32(w),0n),a),V.two(r,5n,S.widen32(w),1n,f,d,S.Exact{}),
      S.bind(S.binary(S.BitAnd{64n},S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),m),go))),finish)

def shared(s: S.Value, +r: S.Value, +a: S.Value, +f: S.Value, +d: S.Value, +m: S.Value, +v: S.Value, -go: @+v:S.Value -> S.Value, -finish: S.Value) ->
  {once(r,s,a,f,d,m,v,go,finish) == K.look(r,s,a,f,d,S.Exact{},S.bind(K.advance(s,v,m,S.Exact{}),go),finish) : S.Value}:
  match s:
    case S.Fault{}: {==}
    case S.Good{x}: {==}

def circled(+n: Nat, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +e: S.Value, +v: S.Value) ->
  {M.probe(1n+n,a,b,c,d,e,v) == round(a,b,c,d,e,v,S.Exact{},+u => M.probe(n,a,b,c,d,e,u)) : S.Value}:
  shared(V.cell(a,6n,v,0n),a,b,c,d,e,v,+u => M.probe(n,a,b,c,d,e,u),K.insertion(a,v,b,c,d,S.Exact{}))

def located(+t: Q.Facts, +k: Q.Sought, +m: Nat, +i: Nat, +p: S.Policy, f: @+v:S.Value -> S.Value) ->
  {round(Q.record(t),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),S.word(m),S.word(i),p,f) ==
   Q.visit(t,k,k,i,p,S.seq(Q.step(i,m,p),f(S.word(Q.next(i,m))))) : S.Value}:
  match t:
    case Q.Facts{+xs,+ys,+zs,+n,+o}: visited(Nat.is_lt(i,S.rows(zs)),Q.Facts{xs,ys,zs,n,o},k,m,i,p,f)

def models(n: Nat, +t: Q.Facts, +k: Q.Sought, +m: Nat, +i: Nat) ->
  {M.probe(n,Q.record(t),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),S.word(m),S.word(i)) == Q.find(n,t,k,k,m,i,S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +r = Q.record(t)
      +now = M.probe(1n+j,r,S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),S.word(m),S.word(i))
      %models(j,t,k,m,Q.next(i,m)) : {now == Q.visit(t,k,k,i,S.Exact{},S.seq(Q.step(i,m,S.Exact{}),_)) : S.Value}
      %located(t,k,m,i,S.Exact{},+u => M.probe(j,r,S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),S.word(m),u)) : {now == _ : S.Value}
      circled(j,r,S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),S.word(m),S.word(i))

def sources(n: Nat, +t: Q.Facts, +k: Q.Sought, +m: Nat, +i: Nat, +e: G.Env, +p: S.Policy,
            +e0: {G.lookup(e,0n) == Q.record(t) : S.Value}, +e1: {G.lookup(e,1n) == S.word(Q.key(k)) : S.Value},
            +e2: {G.lookup(e,2n) == S.word(Q.flags(k)) : S.Value}, +e3: {G.lookup(e,3n) == S.word(Q.calls(k)) : S.Value},
            +e4: {G.lookup(e,4n) == S.word(m) : S.Value}) ->
  {eval(n,e,S.word(i),p) == Q.find(n,t,k,k,m,i,p) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +env : G.Env = G.Bind{5n,S.word(i),e}
      +now = eval(1n+j,e,S.word(i),p)
      %sources(j,t,k,m,Q.next(i,m),env,p,e0,e1,e2,e3,e4) : {now == Q.visit(t,k,k,i,p,S.seq(Q.step(i,m,p),_)) : S.Value}
      %located(t,k,m,i,p,+u => eval(j,env,u,p)) : {now == _ : S.Value}
      %e4 : {now == round(Q.record(t),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),_,S.word(i),p,+u => eval(j,env,u,p)) : S.Value}
      %e3 : {now == round(Q.record(t),S.word(Q.key(k)),S.word(Q.flags(k)),_,G.lookup(e,4n),S.word(i),p,+u => eval(j,env,u,p)) : S.Value}
      %e2 : {now == round(Q.record(t),S.word(Q.key(k)),_,G.lookup(e,3n),G.lookup(e,4n),S.word(i),p,+u => eval(j,env,u,p)) : S.Value}
      %e1 : {now == round(Q.record(t),_,G.lookup(e,2n),G.lookup(e,3n),G.lookup(e,4n),S.word(i),p,+u => eval(j,env,u,p)) : S.Value}
      %e0 : {now == round(_,G.lookup(e,1n),G.lookup(e,2n),G.lookup(e,3n),G.lookup(e,4n),S.word(i),p,+u => eval(j,env,u,p)) : S.Value}
      unfolded(j,e,S.word(i),p)

def counted(ok: Bool, +s: Nat, -f: @+v:S.Value -> S.Value) -> {S.bind(S.checked(ok,s),f) == S.seq(S.checked(ok,s),f(S.word(s))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def last(+n: Nat, +p: S.Policy) -> S.Value:
  S.calculate(S.Minus{},False{},p,S.word(n),S.word(1n))

def masked(p: S.Policy, +n: Nat, -f: @+v:S.Value -> S.Value) -> {S.bind(last(n,p),f) == S.seq(last(n,p),f(S.word(Q.last(n)))) : S.Value}:
  match p:
    case S.Exact{}: counted(S.safe(S.Minus{},63n,n,1n),Q.last(n),f)
    case S.Modulo{m}: {==}

def hashed(+a: S.Value, +m: S.Value) -> S.Value:
  S.binary(S.BitAnd{64n},S.Exact{},S.binary(S.BitXor{64n},S.Exact{},a,S.apply(~S.shr_signed,a,S.word(11n))),m)

def words(+a: Nat, +f: Nat, +d: Nat) -> Q.Sought:
  Q.Sought{S.bits64(a),S.bits32(f),S.bits32(d)}

def small(+t: Q.Facts, +k: Q.Sought, +p: S.Policy) ->
  {V.two(Q.record(t),3n,S.word(Q.key(k)),0n,S.word(Q.flags(k)),S.word(Q.calls(k)),p) == Q.direct(t,k,p) : S.Value}:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}: V.merged(Q.Facts{xs,ys,zs,n,o},V.Symbols{},a,0n,f,d,p)

def begun(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,zs,n,o,a,f,d),p) == S.choose(S.bit(Nat.is_eq(S.rows(zs),0n)),
     V.two(Q.record(Q.Facts{xs,ys,zs,n,o}),3n,S.word(S.bits64(a)),0n,S.word(S.bits32(f)),S.word(S.bits32(d)),p),
     S.bind(last(S.rows(zs),p),+m => S.bind(hashed(S.word(S.bits64(a)),m),+v => eval(1n+S.rows(zs),G.Bind{4n,m,C.inputs(xs,ys,zs,n,o,a,f,d)},v,p)))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,zs,n,o,a,f,d),p) == Q.result(Q.Facts{xs,ys,zs,n,o},words(a,f,d),p) : S.Value}:
  +t : Q.Facts = Q.Facts{xs,ys,zs,n,o}
  +k = words(a,f,d)
  +env = C.inputs(xs,ys,zs,n,o,a,f,d)
  +m = Q.last(S.rows(zs))
  +now = G.eval(C.tree(),env,p)
  +none = S.bit(Nat.is_eq(S.rows(zs),0n))
  %small(t,k,p) : {now == S.choose(none,_,Q.probed(t,k,k,p)) : S.Value}
  +low = V.two(Q.record(t),3n,S.word(S.bits64(a)),0n,S.word(S.bits32(f)),S.word(S.bits32(d)),p)
  %sources(1n+S.rows(zs),t,k,m,Q.home(S.bits64(a),m),G.Bind{4n,S.word(m),env},p,{==},{==},{==},{==},{==}) :
    {now == S.choose(none,low,S.seq(last(S.rows(zs),p),_)) : S.Value}
  %masked(p,S.rows(zs),+m => S.bind(hashed(S.word(S.bits64(a)),m),+v => eval(1n+S.rows(zs),G.Bind{4n,m,env},v,p))) : {now == S.choose(none,low,_) : S.Value}
  begun(xs,ys,zs,n,o,a,f,d,p)

def ran(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat) ->
  {M.run(xs,ys,zs,n,o,a,f,d) == S.choose(S.bit(Nat.is_eq(S.rows(zs),0n)),
     V.two(Q.record(Q.Facts{xs,ys,zs,n,o}),3n,S.word(S.bits64(a)),0n,S.word(S.bits32(f)),S.word(S.bits32(d)),S.Exact{}),
     S.bind(last(S.rows(zs),S.Exact{}),+m => M.probe(1n+S.rows(zs),Q.record(Q.Facts{xs,ys,zs,n,o}),S.word(S.bits64(a)),S.word(S.bits32(f)),S.word(S.bits32(d)),m,
       hashed(S.word(S.bits64(a)),m)))) : S.Value}:
  {==}

def model(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat) ->
  {M.run(xs,ys,zs,n,o,a,f,d) == Q.result(Q.Facts{xs,ys,zs,n,o},words(a,f,d),S.Exact{}) : S.Value}:
  +t : Q.Facts = Q.Facts{xs,ys,zs,n,o}
  +k = words(a,f,d)
  +m = Q.last(S.rows(zs))
  +now = M.run(xs,ys,zs,n,o,a,f,d)
  +none = S.bit(Nat.is_eq(S.rows(zs),0n))
  %small(t,k,S.Exact{}) : {now == S.choose(none,_,Q.probed(t,k,k,S.Exact{})) : S.Value}
  +low = V.two(Q.record(t),3n,S.word(S.bits64(a)),0n,S.word(S.bits32(f)),S.word(S.bits32(d)),S.Exact{})
  %models(1n+S.rows(zs),t,k,m,Q.home(S.bits64(a),m)) : {now == S.choose(none,low,S.seq(last(S.rows(zs),S.Exact{}),_)) : S.Value}
  %masked(S.Exact{},S.rows(zs),+m => M.probe(1n+S.rows(zs),Q.record(t),S.word(S.bits64(a)),S.word(S.bits32(f)),S.word(S.bits32(d)),m,hashed(S.word(S.bits64(a)),m))) :
    {now == S.choose(none,low,_) : S.Value}
  ran(xs,ys,zs,n,o,a,f,d)

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat) ->
  {M.run(xs,ys,zs,n,o,a,f,d) == G.eval(C.tree(),C.inputs(xs,ys,zs,n,o,a,f,d),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,M.run(xs,ys,zs,n,o,a,f,d),Q.result(Q.Facts{xs,ys,zs,n,o},words(a,f,d),S.Exact{}),
    G.eval(C.tree(),C.inputs(xs,ys,zs,n,o,a,f,d),S.Exact{}),model(xs,ys,zs,n,o,a,f,d),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,zs,n,o,a,f,d),S.Exact{}),Q.result(Q.Facts{xs,ys,zs,n,o},words(a,f,d),S.Exact{}),source(xs,ys,zs,n,o,a,f,d,S.Exact{})))
