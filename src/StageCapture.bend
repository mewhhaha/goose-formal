import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./GuardFrame.bend as A
import ./RunFrame.bend as R
import ./ImageTypeExpr.bend as E
import ./ImageTypeFrame.bend as F
import ./SizePlan.bend as P
import ./StageDispatch.bend as D

# The caller has three nested programs. Each is unrolled in the scope of
# its own arguments, so the size budget comes from the receiver returned
# by the self query and not from the original one.
def element(size: G.Expr) -> G.Expr:
  G.Let{N.stage_size(), G.Share{G.Call{N.size_index(), G.Let{N.size_owner(), G.Name{0n}, G.Let{N.size_id(),
    G.Column{G.Member{0n,5n}, G.Pair{G.Name{1n}, G.Integer{1n}}}, size}}}},
    G.Let{0n, G.Second{G.Name{N.stage_size()}},
      G.Pair{G.Binary{S.Ne{}, G.First{G.Name{N.stage_size()}}, G.Integer{0n}}, G.Name{0n}}}}

def rest(size: G.Expr) -> G.Expr:
  G.Let{0n, G.Second{G.Name{N.stage_run()}}, G.If{G.First{G.Name{N.stage_run()}},
    G.Pair{G.Boolean{True{}}, G.Name{0n}}, element(size)}}

def self(code: G.Expr) -> G.Expr:
  G.Share{G.Call{N.stage_self(), G.Let{N.run_owner(), G.Name{0n}, G.Let{N.run_id(), G.Name{1n}, code}}}}

def ending(+slot: Nat,yes: Nat,no: Nat) -> G.Expr:
  G.Let{0n, G.Second{G.Name{slot}}, G.If{G.First{G.Name{slot}},
    G.Block{G.Return{G.Pair{G.Integer{yes}, G.Name{0n}}}}, G.Return{G.Pair{G.Integer{no}, G.Name{0n}}}}}

def grow(code: G.Expr,size: G.Expr) -> G.Expr:
  G.Let{N.stage_pair(), G.Share{G.Let{N.stage_run(), self(code), rest(size)}}, ending(N.stage_pair(),0n,1n)}

def picture(code: G.Expr) -> G.Expr:
  G.Share{G.Call{N.stage_image(), G.Let{N.type_owner(), G.Name{0n}, G.Let{N.type_id(), G.Name{1n}, code}}}}

def other(code: G.Expr) -> G.Expr:
  G.Let{N.stage_answer(), picture(code), ending(N.stage_answer(),2n,0n)}

def kind() -> G.Expr:
  G.Call{N.stage_tag(), G.Let{N.kind_owner(), G.Name{0n}, G.Let{N.kind_id(), G.Name{1n}, N.kind()}}}

def tags() -> G.Expr:
  G.Binary{S.And{}, G.Binary{S.Eq{}, G.Name{N.stage_kind()}, G.Constant{N.ty_array(),5n}},
    G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{0n,5n}, G.Pair{G.Name{1n}, G.Integer{9n}}}, G.Constant{N.run_grow(),3n}},
      G.Binary{S.Eq{}, G.Column{G.Member{0n,5n}, G.Pair{G.Name{1n}, G.Integer{9n}}}, G.Constant{N.a_shrink(),4n}}}}

def select(yes: G.Expr,no: G.Expr) -> G.Expr:
  G.If{tags(),G.Block{yes},no}

def frame(body: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}},
    G.Block{G.Return{G.Pair{G.Integer{0n}, G.Name{0n}}}}, G.Let{N.stage_kind(), kind(), body}}}

def caller(run: G.Expr,size: G.Expr,image: G.Expr) -> G.Expr:
  frame(select(grow(run,size),other(image)))

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> G.Env:
  G.Bind{1n,S.word(i),G.Bind{0n,P.input(xs,ys),G.EmptyEnv{}}}

def base(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> G.Env:
  G.Bind{N.stage_kind(),E.kind(ys,i),input(xs,ys,i)}

def bound(+env: G.Env,+body: G.Expr,+scope: G.Env,+w: G.Expr,
          need: {G.needs_expansion(frame(body),True{}) == True{} : Bool},
          here: {G.needs_expansion(body,False{}) == True{} : Bool},
          layout: {G.extend_scope(N.stage_kind(),kind(),env) == scope : G.Env},
          done: {G.expand(body,scope) == w : G.Expr}) ->
  {G.prepare(frame(body),env) == frame(w) : G.Expr}:
  %Equal.sym(Bool,G.needs_expansion(frame(body),True{}),True{},need) :
    {Bool.pick(G.Expr,_,G.expand(frame(body),env),frame(body)) == frame(w) : G.Expr}
  %done : {G.expand(frame(body),env) == frame(_) : G.Expr}
  %layout : {G.expand(frame(body),env) == frame(G.expand(body,_)) : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(body,False{}),True{},here) :
    {frame(Bool.pick(G.Expr,_,G.expand(body,G.extend_scope(N.stage_kind(),kind(),env)),G.expand(body,env))) ==
     frame(G.expand(body,G.extend_scope(N.stage_kind(),kind(),env))) : G.Expr}
  {==}

def chosen(+env: G.Env,+a: G.Expr,+b: G.Expr,+c: G.Expr,+d: G.Expr,
           one: {G.expand(a,env) == c : G.Expr},two: {G.expand(b,env) == d : G.Expr}) ->
  {G.expand(select(a,b),env) == select(c,d) : G.Expr}:
  %one : {G.expand(select(a,b),env) == select(_,d) : G.Expr}
  %two : {G.expand(select(a,b),env) == select(G.expand(a,env),_) : G.Expr}
  {==}

# Unroll the size body only after the sizing value has become a name.
def grown(+env: G.Env,+a: G.Expr,+z: G.Expr,+c: G.Expr,+w: G.Expr,+v: S.Value,
          here: {G.needs_expansion(rest(z),False{}) == True{} : Bool},
          one: {G.expand(self(a),env) == self(c) : G.Expr},
          size: {G.sizing(self(c),env) == v : S.Value},
          two: {G.expand(rest(z),G.Bind{N.stage_run(),v,env}) == rest(w) : G.Expr}) ->
  {G.expand(grow(a,z),env) == grow(c,w) : G.Expr}:
  %two : {G.expand(grow(a,z),env) ==
    G.Let{N.stage_pair(),G.Share{G.Let{N.stage_run(),self(c),_}},ending(N.stage_pair(),0n,1n)} : G.Expr}
  %size : {G.expand(grow(a,z),env) == G.Let{N.stage_pair(),G.Share{G.Let{N.stage_run(),self(c),
    G.expand(rest(z),G.Bind{N.stage_run(),_,env})}},ending(N.stage_pair(),0n,1n)} : G.Expr}
  %one : {G.expand(grow(a,z),env) == G.Let{N.stage_pair(),G.Share{G.Let{N.stage_run(),_,
    G.expand(rest(z),G.extend_scope(N.stage_run(),_,env))}},ending(N.stage_pair(),0n,1n)} : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(rest(z),False{}),True{},here) :
    {G.Let{N.stage_pair(),G.Share{G.Let{N.stage_run(),G.expand(self(a),env),Bool.pick(G.Expr,_,
       G.expand(rest(z),G.extend_scope(N.stage_run(),G.expand(self(a),env),env)),G.expand(rest(z),env))}},ending(N.stage_pair(),0n,1n)} ==
     G.Let{N.stage_pair(),G.Share{G.Let{N.stage_run(),G.expand(self(a),env),
       G.expand(rest(z),G.extend_scope(N.stage_run(),G.expand(self(a),env),env))}},ending(N.stage_pair(),0n,1n)} : G.Expr}
  {==}

def key(+code: G.Expr,+env: G.Env,+scope: G.Env,
        first: {G.needs_expansion(G.Let{N.type_id(),G.Name{1n},code},False{}) == True{} : Bool},
        last: {G.needs_expansion(code,False{}) == True{} : Bool},
        whole: {G.needs_expansion(code,True{}) == True{} : Bool},
        layout: {G.extend_scope(N.type_id(),G.Name{1n},G.extend_scope(N.type_owner(),G.Name{0n},env)) == scope : G.Env}) ->
  {G.expand(other(code),env) == other(G.prepare(code,scope)) : G.Expr}:
  +e = G.extend_scope(N.type_owner(),G.Name{0n},env)
  +f = G.extend_scope(N.type_id(),G.Name{1n},e)
  %layout : {G.expand(other(code),env) == other(G.prepare(code,_)) : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(code,True{}),True{},whole) :
    {G.expand(other(code),env) == other(Bool.pick(G.Expr,_,G.expand(code,f),code)) : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(G.Let{N.type_id(),G.Name{1n},code},False{}),True{},first) :
    {G.Let{N.stage_answer(),G.Share{G.Call{N.stage_image(),G.Let{N.type_owner(),G.Name{0n},Bool.pick(G.Expr,_,
       G.expand(G.Let{N.type_id(),G.Name{1n},code},e),G.expand(G.Let{N.type_id(),G.Name{1n},code},env))}}},ending(N.stage_answer(),2n,0n)} ==
     other(G.expand(code,f)) : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(code,False{}),True{},last) :
    {G.Let{N.stage_answer(),G.Share{G.Call{N.stage_image(),G.Let{N.type_owner(),G.Name{0n},G.Let{N.type_id(),G.Name{1n},
       Bool.pick(G.Expr,_,G.expand(code,f),G.expand(code,e))}}}},ending(N.stage_answer(),2n,0n)} ==
     other(G.expand(code,f)) : G.Expr}
  {==}

# Execution splits into the same three calls under any policy.
def run(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,code: G.Expr) -> S.Value:
  G.execute(code,R.input(xs,ys,i,base(xs,ys,i)),p)

def size(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,code: G.Expr) -> D.Size():
  +pair => +r => S.seq(r,S.bind(S.apply(~S.column,S.member(r,5n),S.apply(~S.pair,S.word(i),S.word(1n))),
    +j => G.execute(code,G.Bind{N.size_id(),j,G.Bind{N.size_owner(),r,G.Bind{0n,r,
      G.Bind{N.stage_run(),pair,base(xs,ys,i)}}}},p)))

def image(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,code: G.Expr) -> S.Value:
  G.execute(code,F.input(xs,ys,i,base(xs,ys,i)),p)

def execute(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: G.Expr,+z: G.Expr,+c: G.Expr) ->
  {G.execute(caller(a,z,c),input(xs,ys,i),p) ==
   D.run(xs,ys,i,run(p,xs,ys,i,a),size(p,xs,ys,i,z),image(p,xs,ys,i,c)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}
