import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./RowWalk.bend as Walk
import ./DownSweep.bend as DS
import ./ListLinks.bend as L
import ./SlotAppend.bend as A

# The search inlined from the called predicate. Its receiver, key and
# cursor are locals 2, 3 and 4 of this caller.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{G.Binary{_,_,G.Call{_,G.Let{_,_,G.Let{_,_,G.Block{G.Let{_,_,w}}}}}},_,_}}: w
    case _: G.Abort{}

def part(k: Nat) -> G.Expr:
  Walk.part(loop(C.tree()),k)

def eval(n: Nat, +e: G.Env, +v: S.Value, p: S.Policy) -> S.Value:
  G.execute(G.walk(n,4n,part(0n),part(1n),part(2n),part(3n),part(4n)),G.Bind{4n,v,e},p)

def table(e: G.Env) -> S.Value:
  S.member(G.lookup(e,2n),1n)

def step(+k: Nat, +e: G.Env, +v: S.Value, +p: S.Policy) ->
  {eval(1n+k,e,v,p) == DS.turn(table(e),G.lookup(e,3n),v,p,eval(k,G.Bind{4n,v,e},DS.step(v,p),p)) : S.Value}:
  {==}

def search(+n: Nat, +e: G.Env, +v: S.Value, +p: S.Policy) ->
  {eval(n,e,v,p) == DS.run(n,table(e),G.lookup(e,3n),v,p) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %search(k,G.Bind{4n,v,e},DS.step(v,p),p) :
        {eval(1n+k,e,v,p) == DS.turn(table(e),G.lookup(e,3n),v,p,_) : S.Value}
      step(k,e,v,p)

def model(+n: Nat, +r: S.Value, +x: S.Value, +v: S.Value) ->
  {M.walk1(n,r,x,v) == DS.run(n,S.member(r,1n),x,v,S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %model(k,r,x,DS.step(v,S.Exact{})) :
        {M.walk1(1n+k,r,x,v) == DS.turn(S.member(r,1n),x,v,S.Exact{},_) : S.Value}
      {==}

def raw(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,n,key),p) == A.body(xs,n,S.bits64(key),DS.start(xs,n,S.bits64(key),p),p) : S.Value}:
  +x = S.bits64(key)
  +r = A.record(S.table(xs),n)
  +e : G.Env = G.Bind{3n,S.word(x),G.Bind{2n,r,C.inputs(xs,n,key)}}
  +i = DS.step(S.word(n),p)
  %search(1n+S.rows(xs),e,i,p) : {G.eval(C.tree(),C.inputs(xs,n,key),p) == A.body(xs,n,x,S.seq(i,_),p) : S.Value}
  %L.edit(xs,n,0n,x) : {G.eval(C.tree(),C.inputs(xs,n,key),p) ==
    A.guarded(A.negative(x),A.full(n),S.seq(i,eval(1n+S.rows(xs),e,i,p)),p,r,
      A.edited(S.update(S.choose(S.bit(A.spare(n,S.rows(xs))),_,S.table(A.appended(xs,x))),r,1n),p)) : S.Value}
  {==}

def chained(+r: S.Value) ->
  {S.chain(r,+v => A.count(v,S.Exact{})) == A.edited(r,S.Exact{}) : S.Value}:
  match r:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def exact(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat) ->
  {M.run(xs,n,key) == A.body(xs,n,S.bits64(key),DS.start(xs,n,S.bits64(key),S.Exact{}),S.Exact{}) : S.Value}:
  +x = S.bits64(key)
  +r = A.record(S.table(xs),n)
  +i = DS.step(S.word(n),S.Exact{})
  +seen = S.seq(i,M.walk1(1n+S.rows(xs),r,S.word(x),i))
  +t = S.choose(S.bit(A.spare(n,S.rows(xs))),S.set_row(xs,n,0n,x),S.table(A.appended(xs,x)))
  %model(1n+S.rows(xs),r,S.word(x),i) : {M.run(xs,n,key) == A.body(xs,n,x,S.seq(i,_),S.Exact{}) : S.Value}
  %L.edit(xs,n,0n,x) : {M.run(xs,n,key) == A.guarded(A.negative(x),A.full(n),seen,S.Exact{},r,
      A.edited(S.update(S.choose(S.bit(A.spare(n,S.rows(xs))),_,S.table(A.appended(xs,x))),r,1n),S.Exact{})) : S.Value}
  %chained(S.update(t,r,1n)) : {M.run(xs,n,key) == A.guarded(A.negative(x),A.full(n),seen,S.Exact{},r,_) : S.Value}
  {==}

def translation(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat) ->
  {M.run(xs,n,key) == G.eval(C.tree(),C.inputs(xs,n,key),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,n,key),S.Exact{}),
      A.body(xs,n,S.bits64(key),DS.start(xs,n,S.bits64(key),S.Exact{}),S.Exact{}),raw(xs,n,key,S.Exact{})) :
    {M.run(xs,n,key) == _ : S.Value}
  exact(xs,n,key)
