import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Model.bend as Model
import ./DecimalScan.bend as D
import ./DecimalSource.bend as Source
import ./LAWS.bend as Laws
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Refine.bend as Refine
import ./Signed.bend as Z
import ./SuffixLaw.bend as Law
import ./SuffixScan.bend as Scan
import ./SuffixText.bend as T
import ./ByteCursor.bend as B

def end(+xs: List<&2,Nat>, +p: S.Policy) -> S.Value:
  Scan.trimmed(p,S.view(xs),S.length(S.view(xs)))

def byte(+xs: List<&2,Nat>, +p: S.Policy) -> S.Value:
  Scan.last(p,S.view(xs),end(xs,p))

def shift(+xs: List<&2,Nat>, +p: S.Policy) -> S.Value:
  Scan.unit(p,byte(xs,p))

def short(+xs: List<&2,Nat>, +p: S.Policy) -> S.Value:
  Scan.shorter(p,end(xs,p),shift(xs,p))

def text(+xs: List<&2,Nat>, +p: S.Policy) -> S.Value:
  Scan.front(S.view(xs),short(xs,p))

# The reader's result around the number that it reads.
def around(+xs: List<&2,Nat>, +p: S.Policy, +number: S.Value) -> S.Value:
  +e = end(xs,p)
  +n = short(xs,p)
  S.seq(e,S.choose(S.binary(S.Eq{},p,e,S.word(0n)),Scan.none(),S.seq(byte(xs,p),S.seq(shift(xs,p),S.seq(n,
    S.choose(S.binary(S.Or{},p,S.binary(S.Eq{},p,n,S.word(0n)),S.binary(S.SignedGt{},p,n,S.word(18n))),Scan.none(),
      Scan.judge(p,shift(xs,p),number)))))))

# The tree fixes the number of trips from the wrapped text.
def fuel(+xs: List<&2,Nat>) -> Nat:
  S.visits(text(xs,S.Modulo{0n}))

# The reader checks the letters first. Everything from the call of the
# number reader on is its last part. The proof takes these two apart, so
# that neither one repeats the other's terms.
def late(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{body}:
      late(body)
    case G.If{test,yes,no}:
      late(no)
    case G.Let{+slot,+x,+rest}:
      Bool.pick(G.Expr,Nat.is_eq(slot,14n),G.Let{slot,x,rest},late(rest))
    case _:
      G.Abort{}

# The same tree with another last part.
def graft(e: G.Expr, +last: G.Expr) -> G.Expr:
  match e:
    case G.Block{body}:
      G.Block{graft(body,last)}
    case G.If{test,yes,no}:
      G.If{test,yes,graft(no,last)}
    case G.Let{+slot,+x,+rest}:
      Bool.pick(G.Expr,Nat.is_eq(slot,14n),last,G.Let{slot,x,graft(rest,last)})
    case _:
      G.Abort{}

# The bindings in front of the last part.
def outer(+xs: List<&2,Nat>, +p: S.Policy) -> G.Env:
  G.Bind{1n,short(xs,p),G.Bind{2n,shift(xs,p),G.Bind{3n,byte(xs,p),G.Bind{2n,S.word(0n),
    G.Bind{1n,end(xs,p),G.Bind{1n,S.length(S.view(xs)),C.inputs(xs)}}}}}}

def expanded(+sizes: G.Env) -> G.Expr:
  G.unfold(16n,False{},late(C.tree()),sizes)

def letters(+xs: List<&2,Nat>, +p: S.Policy, +last: S.Value) -> S.Value:
  +e = end(xs,p)
  +n = short(xs,p)
  S.seq(e,S.choose(S.binary(S.Eq{},p,e,S.word(0n)),Scan.none(),S.seq(byte(xs,p),S.seq(shift(xs,p),S.seq(n,
    S.choose(S.binary(S.Or{},p,S.binary(S.Eq{},p,n,S.word(0n)),S.binary(S.SignedGt{},p,n,S.word(18n))),Scan.none(),last))))))

def head(+xs: List<&2,Nat>, +p: S.Policy, +last: G.Expr) ->
  {G.execute(graft(C.tree(),last),C.inputs(xs),p) == letters(xs,p,G.execute(last,outer(xs,p),p)) : S.Value}:
  {==}

def split(+xs: List<&2,Nat>) ->
  {G.prepare(C.tree(),C.inputs(xs)) == graft(C.tree(),expanded(outer(xs,S.Modulo{0n}))) : G.Expr}:
  {==}

def slice(+e: G.Env) -> S.Value:
  Scan.front(G.lookup(e,0n),G.lookup(e,1n))

def frame(+e: G.Env) -> G.Env:
  +z = S.word(0n)
  +t = slice(e)
  G.Bind{9n,z,G.Bind{8n,z,G.Bind{7n,z,G.Bind{6n,t,G.Bind{5n,z,G.Bind{4n,t,e}}}}}}

def closed(+p: S.Policy, +x: S.Value, t: S.Value) -> S.Value:
  S.seq(x,D.close(p,S.length(x),S.seq(x,t)))

def number(+sizes: G.Env, +e: G.Env, +p: S.Policy) ->
  {G.execute(expanded(sizes),e,p) ==
    Scan.judge(p,G.lookup(e,2n),Scan.trial(S.visits(slice(sizes)),p,slice(e))) : S.Value}:
  %Source.raw(S.visits(slice(sizes)),Source.Size{},frame(e),p) :
    {G.execute(expanded(sizes),e,p) == Scan.judge(p,G.lookup(e,2n),closed(p,slice(e),_)) : S.Value}
  {==}

def evaluated(+xs: List<&2,Nat>, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs),p) == around(xs,p,Scan.trial(fuel(xs),p,text(xs,p))) : S.Value}:
  +sizes : G.Env = outer(xs,S.Modulo{0n})
  +e : G.Env = outer(xs,p)
  %Equal.sym(G.Expr,G.prepare(C.tree(),C.inputs(xs)),graft(C.tree(),expanded(sizes)),split(xs)) :
    {G.execute(_,C.inputs(xs),p) == around(xs,p,Scan.trial(fuel(xs),p,text(xs,p))) : S.Value}
  %number(sizes,e,p) : {G.execute(graft(C.tree(),expanded(sizes)),C.inputs(xs),p) == letters(xs,p,_) : S.Value}
  head(xs,p,expanded(sizes))

# The text of the number as one expression. Each binding is written out.
def less(+e: G.Expr) -> G.Expr:
  G.Compute{S.Minus{},False{},e,G.Integer{1n}}

def at(+e: G.Expr) -> G.Expr:
  G.Index{G.Name{0n},less(e)}

def either(+e: G.Expr, +a: Nat, +b: Nat) -> G.Expr:
  G.Binary{S.Or{},G.Binary{S.Eq{},e,G.Integer{a}},G.Binary{S.Eq{},e,G.Integer{b}}}

def end_term() -> G.Expr:
  +n : G.Expr = G.Length{G.Name{0n}}
  G.If{G.Binary{S.And{},G.Binary{S.SignedGt{},n,G.Integer{0n}},either(at(n),66n,98n)},less(n),n}

def unit_term(+x: G.Expr) -> G.Expr:
  G.If{either(x,75n,107n),G.Integer{10n},G.If{either(x,77n,109n),G.Integer{20n},
    G.If{either(x,71n,103n),G.Integer{30n},G.If{either(x,84n,116n),G.Integer{40n},G.Integer{0n}}}}}

def text_term() -> G.Expr:
  +e = end_term()
  G.Slice{G.Name{0n},G.Pair{G.Integer{0n},G.If{G.Binary{S.Ne{},unit_term(at(e)),G.Integer{0n}},less(e),e}}}

def refined(+xs: List<&2,Nat>) -> Refine.Refines(text(xs,S.Exact{}),text(xs,S.Modulo{0n})):
  Refine.execute_simulation(text_term(),C.inputs(xs),0n)

# A text that has a value has the wrapped value, so both give the same trips.
def trips(+exact: S.Value, +wrapped: S.Value, same: Refine.Refines(exact,wrapped)) ->
  {Scan.number(S.Exact{},exact) == Scan.trial(S.visits(wrapped),S.Exact{},exact) : S.Value}:
  match exact:
    case S.Fault{}: {==}
    case S.Good{v}:
      %same : {Scan.number(S.Exact{},S.Good{v}) == Scan.trial(S.visits(_),S.Exact{},S.Good{v}) : S.Value}
      {==}

def model(+n: Nat, +xs: S.Value, +v: S.Value, +start: S.Value, +t: S.Value) ->
  {Model.trip2(n,xs,v,start,t) == D.trip(n,S.Exact{},xs,start,v,t) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      %model(k,xs,D.moved(p,v),start,D.grown(p,t,D.digit(p,xs,v))) :
        {Model.trip2(1n+k,xs,v,start,t) == D.step(p,xs,start,v,t,_) : S.Value}
      {==}

def modeled(+xs: List<&2,Nat>) -> {Model.run(xs) == Scan.size(S.Exact{},S.view(xs)) : S.Value}:
  +z = S.word(0n)
  +x = text(xs,S.Exact{})
  %model(S.visits(x),x,z,z,z) : {Model.run(xs) == around(xs,S.Exact{},closed(S.Exact{},x,_)) : S.Value}
  {==}

def translation(+xs: List<&2,Nat>) -> {Model.run(xs) == G.eval(C.tree(),C.inputs(xs),S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  +x = text(xs,p)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),p),around(xs,p,Scan.trial(fuel(xs),p,x)),evaluated(xs,p)) :
    {Model.run(xs) == _ : S.Value}
  %trips(x,text(xs,S.Modulo{0n}),refined(xs)) : {Model.run(xs) == around(xs,p,_) : S.Value}
  modeled(xs)

def operand(x: Maybe<&2,S.Operand>, +m: Nat) ->
  {S.operands(63n,S.Minus{},False{},S.Modulo{0n},x,Some{1n}) == S.operands(63n,S.Minus{},False{},S.Modulo{m},x,Some{1n}) : S.Value}:
  match x:
    case None{}: {==}
    case Some{S.Plain{a}}: {==}
    case Some{S.Edge{s,k}}: {==}
    case Some{S.Packed{bits}}: {==}

# Wrapping values do not depend on the modulus of the policy.
def before(+v: S.Value, +m: Nat) -> {Scan.less(S.Modulo{0n},v) == Scan.less(S.Modulo{m},v) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: operand(S.literal(a),m)

def left(+xs: List<&2,Nat>, +m: Nat, +v: S.Value) -> S.Value:
  +p : S.Policy = S.Modulo{m}
  +e = end(xs,p)
  Scan.front(S.view(xs),S.choose(S.binary(S.Ne{},p,Scan.unit(p,S.apply(~S.index,S.view(xs),v)),S.word(0n)),v,e))

def same_text(+xs: List<&2,Nat>, +m: Nat) -> {text(xs,S.Modulo{0n}) == text(xs,S.Modulo{m}) : S.Value}:
  +e = end(xs,S.Modulo{m})
  %before(e,m) : {text(xs,S.Modulo{0n}) == left(xs,m,_) : S.Value}
  {==}

# The compiled reader's trips come from its own text. The tree's trips come
# from the text under a fixed modulus.
def wrapped(+xs: List<&2,Nat>, +m: Nat) ->
  {Scan.size(S.Modulo{m},S.view(xs)) == around(xs,S.Modulo{m},Scan.trial(fuel(xs),S.Modulo{m},text(xs,S.Modulo{m}))) : S.Value}:
  %Equal.sym(S.Value,text(xs,S.Modulo{0n}),text(xs,S.Modulo{m}),same_text(xs,m)) :
    {Scan.size(S.Modulo{m},S.view(xs)) == around(xs,S.Modulo{m},Scan.trial(S.visits(_),S.Modulo{m},text(xs,S.Modulo{m}))) : S.Value}
  {==}

def Laws.read_size(xs,allowed):
  %Equal.sym(S.Value,Model.run(xs),Scan.size(S.Exact{},S.view(xs)),modeled(xs)) : {_ == S.Good{T.size(xs)} : S.Value}
  Law.size(xs,B.sign(Z.high(63n,S.count(xs)),S.count(xs),allowed))

def Safety.total(xs,allowed):
  (T.size(xs),Laws.read_size(xs,allowed))

def Safety.satisfiable():
  (Nil{},{==})

# The reader starts at zero, which its condition admits. Its body stays
# open, so that only the call around it is evaluated.
def reader(e: G.Expr, +body: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.Let{a,x,G.Let{b,G.Call{f,G.Let{c,y,G.Let{d,z,inner}}},rest}}}:
      G.Block{G.Let{a,x,G.Let{b,G.Call{f,G.Let{c,y,G.Let{d,z,body}}},rest}}}
    case _: G.Abort{}

def around_call(n: Nat, e: G.Expr, +body: G.Expr) -> G.Expr:
  match n e:
    case 0n G.Let{a,G.Call{f,G.Let{b,x,inner}},rest}: G.Let{a,G.Call{f,G.Let{b,x,reader(inner,body)}},rest}
    case 1n+k G.Block{x}: G.Block{around_call(k,x,body)}
    case 1n+k G.Let{a,x,y}: G.Let{a,x,around_call(k,y,body)}
    case 1n+k G.If{c,x,y}: G.If{c,x,around_call(k,y,body)}
    case _ _: G.Abort{}

def read_at(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.Let{a,x,G.Let{b,G.Call{f,G.Let{c,y,G.Let{d,z,inner}}},rest}}}: inner
    case _: G.Abort{}

def read_in(n: Nat, e: G.Expr) -> G.Expr:
  match n e:
    case 0n G.Let{a,G.Call{f,G.Let{b,x,inner}},rest}: read_at(inner)
    case 1n+k G.Block{x}: read_in(k,x)
    case 1n+k G.Let{a,x,y}: read_in(k,y)
    case 1n+k G.If{c,x,y}: read_in(k,y)
    case _ _: G.Abort{}

def checked(+body: G.Expr) -> G.Expr:
  G.If{G.Binary{S.SignedGe{},G.Name{7n},G.Integer{0n}},body,G.Abort{}}

def admitted(+body: G.Expr, +xs: List<&2,Nat>, +p: S.Policy) ->
  {G.execute(around_call(9n,C.tree(),checked(body)),C.inputs(xs),p) == G.execute(around_call(9n,C.tree(),body),C.inputs(xs),p) : S.Value}:
  {==}

def body(+xs: List<&2,Nat>) -> G.Expr:
  read_in(9n,G.prepare(C.tree(),C.inputs(xs)))

def plain(+xs: List<&2,Nat>) -> {around_call(9n,C.tree(),body(xs)) == G.prepare(C.tree(),C.inputs(xs)) : G.Expr}:
  {==}

def enforced(+xs: List<&2,Nat>) ->
  {around_call(9n,C.tree(),checked(body(xs))) == G.prepare(K.enforce(C.tree(),Requires.rules()),C.inputs(xs)) : G.Expr}:
  {==}

def prepared(+e: G.Expr, +env: G.Env, +p: S.Policy) -> {G.eval(e,env,p) == G.execute(G.prepare(e,env),env,p) : S.Value}:
  {==}

# Two trees agree when their prepared forms differ only in that body.
def joined(+e: G.Expr, +f: G.Expr, +env: G.Env, +p: S.Policy, +left: G.Expr, +right: G.Expr,
           one: {left == G.prepare(e,env) : G.Expr}, two: {right == G.prepare(f,env) : G.Expr},
           same: {G.execute(left,env,p) == G.execute(right,env,p) : S.Value}) ->
  {G.eval(e,env,p) == G.eval(f,env,p) : S.Value}:
  %Equal.sym(S.Value,G.eval(e,env,p),G.execute(G.prepare(e,env),env,p),prepared(e,env,p)) : {_ == G.eval(f,env,p) : S.Value}
  %Equal.sym(S.Value,G.eval(f,env,p),G.execute(G.prepare(f,env),env,p),prepared(f,env,p)) : {G.execute(G.prepare(e,env),env,p) == _ : S.Value}
  %one : {G.execute(_,env,p) == G.execute(G.prepare(f,env),env,p) : S.Value}
  %two : {G.execute(left,env,p) == G.execute(_,env,p) : S.Value}
  same

def Safety.calls(xs,allowed):
  joined(K.enforce(C.tree(),Requires.rules()),C.tree(),C.inputs(xs),S.Exact{},
    around_call(9n,C.tree(),checked(body(xs))),around_call(9n,C.tree(),body(xs)),enforced(xs),plain(xs),admitted(body(xs),xs,S.Exact{}))
