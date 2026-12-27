import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S

# Declaration 2 starts at field 1, which has a non-scalar type.
# The flat scan breaks before field 0, whose successor j can be
# arbitrary here. Both fields point at the same leaf type. The
# checked rule uses a negative j to close the chain.
def nodes(+j: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,4n,0n,0n,0n,j,0n,0n,0n,1n],
   [0n,0n,4n,0n,0n,0n,0n,0n,0n,0n,1n],
   [0n,0n,5n,0n,1n,0n,0n,0n,0n,0n,0n]]

def rows(b: Nat) -> List<&2,List<&2,Nat>>:
  [[8n,0n,0n,2n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,b,0n,0n],
   [4n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n,0n,0n,0n]]

def record(+j: Nat,b: Nat) -> S.Value:
  S.put(4n,S.table(nodes(j)),S.put(5n,S.table(rows(b)),S.blank()))

def cold(+j: Nat) -> S.Value:
  S.apply(~S.pair,S.bit(False{}),record(j,66n))

def env(+j: Nat,i: Nat) -> G.Env:
  C.inputs(nodes(j),rows(2n),i)

def body(+j: Nat,i: Nat) -> G.Expr:
  G.prepare(C.tree(),env(j,i))

# The two shared lets after the miss bind the size and scan replies.
# Select their actual RHS and the final setter from the prepared tree.
# The prepare and exact laws check the reconstruction, including slots.
def miss(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{_,_,G.Let{5n,_,G.If{_,_,G.Let{6n,_,G.Let{29n,_,r}}}}}}: r
    case _: G.Abort{}

def step(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,G.Share{a},_}: a
    case _: G.Abort{}

def next(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,_,G.Let{0n,_,r}}: r
    case _: G.Abort{}

def result(+j: Nat,b: Bool) -> S.Value:
  S.apply(~S.pair,S.bit(b),record(j,2n))

def base(+j: Nat) -> G.Env:
  G.Bind{29n,record(j,2n),G.Bind{6n,S.bit(False{}),G.Bind{5n,S.word64(0n),env(j,0n)}}}

def link(+j: Nat,i: Nat,b: Bool,env: G.Env) -> G.Env:
  G.Bind{0n,record(j,2n),G.Bind{i,result(j,b),env}}

def test(+j: Nat,i: Nat) -> G.Expr:
  miss(body(j,i))

def walk(+j: Nat,i: Nat) -> G.Expr:
  next(test(j,i))

def cond(+j: Nat) -> G.Env:
  link(j,28n,True{},base(j))

def collected(+j: Nat) -> G.Env:
  link(j,196n,False{},cond(j))

# Both early returns precede the initial flags and the borrow in 29.
def frame(rest: G.Expr) -> G.Expr:
  G.Block{G.If{
    G.Binary{S.Or{},G.Binary{S.SignedLt{},G.Name{1n},G.Integer{0n}},
      G.Binary{S.SignedGe{},G.Name{1n},G.Length{G.Member{0n,5n}}}},
    G.Block{G.Return{G.Pair{G.Boolean{False{}},G.Name{0n}}}},
    G.Let{5n,G.Call{1n,G.Let{2n,G.Name{0n},G.Let{3n,G.Name{1n},G.Let{4n,G.Integer{6n},C.body1()}}}},
    G.If{G.Binary{S.Ne{},G.Name{5n},G.Integer{0n}},
      G.Block{G.Return{G.Pair{G.Binary{S.Eq{},G.Name{5n},G.Integer{2n}},G.Name{0n}}}},
      G.Let{6n,G.Boolean{False{}},G.Let{29n,G.Name{0n},rest}}}}}}

def dispatch(+j: Nat,+p: S.Policy,+rest: G.Expr) ->
  {G.execute(frame(rest),env(j,0n),p) == G.execute(rest,base(j),p) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def prepare(+j: Nat,+i: Nat) -> {G.prepare(C.tree(),env(j,i)) == frame(test(j,i)) : G.Expr}:
  {==}

# cc_size_class has its own memo hit. Keep its unused recursion
# abstract after the second test, then reconstruct the prepared call.
def unselected(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,G.Let{27n,G.Share{G.Call{2n,G.Let{7n,_,G.Let{8n,_,
         G.Block{G.Block{G.If{_,_,G.Let{9n,_,G.If{_,_,r}}}}}}}}},_},_}: r
    case _: G.Abort{}

def cached_size(rest: G.Expr) -> G.Expr:
  G.Block{G.Block{G.If{G.Binary{S.SignedLt{},G.Name{8n},G.Integer{0n}},
    G.Block{G.Return{G.Pair{G.Integer{0n},G.Name{7n}}}},
    G.Let{9n,G.Call{1n,G.Let{2n,G.Name{7n},G.Let{3n,G.Name{8n},G.Let{4n,G.Integer{0n},C.body1()}}}},
    G.If{G.Binary{S.Ne{},G.Name{9n},G.Integer{0n}},
    G.Block{G.Return{G.Pair{G.WidenUnsigned{32n,64n,
      G.Binary{S.WrapSub{32n},G.Name{9n},G.Integer{1n}}},G.Name{7n}}}},rest}}}}}

def size_test(rest: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Eq{},G.Column{G.Member{0n,5n},G.Pair{G.Name{1n},G.Integer{0n}}},G.Constant{0n,8n}},
    G.Let{27n,G.Share{G.Call{2n,G.Let{7n,G.Name{0n},G.Let{8n,G.Name{1n},cached_size(rest)}}}},
      G.Let{0n,G.Second{G.Name{27n}},G.Pair{G.Binary{S.Eq{},G.First{G.Name{27n}},G.Integer{1n}},G.Name{0n}}}},
    G.Pair{G.Boolean{False{}},G.Name{0n}}}

def size_shape(+j: Nat,+i: Nat) ->
  {step(test(j,i)) == size_test(unselected(step(test(j,i)))) : G.Expr}:
  {==}

def size_hit(+j: Nat,+rest: G.Expr,+p: S.Policy) ->
  {G.execute(size_test(rest),base(j),p) == result(j,True{}) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def size(+j: Nat,+i: Nat,+p: S.Policy) ->
  {G.execute(step(test(j,i)),base(j),p) == result(j,True{}) : S.Value}:
  +x = unselected(step(test(j,i)))
  %Equal.sym(G.Expr,step(test(j,i)),size_test(x),size_shape(j,i)) :
    {G.execute(_,base(j),p) == result(j,True{}) : S.Value}
  size_hit(j,x,p)

# Select the field expression in the first iteration. The fold has
# four visits, even though the body breaks on the first. recover
# checks the whole region against this same expression at every visit.
def root(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,G.Block{x},_}: root(x)
    case G.Let{193n,G.Share{G.Second{G.Block{G.If{_,G.Let{195n,G.Share{x},_},_}}}},_}: x
    case G.Let{_,_,tail}: root(tail)
    case _: G.Abort{}

def site(+j: Nat,i: Nat) -> G.Expr:
  root(step(walk(j,i)))

def bounds() -> G.Expr:
  G.Binary{S.SignedGe32{},G.Name{30n},G.Integer{0n}}

def cursor() -> G.Expr:
  G.Column{G.Member{0n,4n},G.Pair{G.Column{G.Member{0n,5n},G.Pair{G.Name{1n},G.Integer{3n}}},G.Integer{4n}}}

def turn(x: G.Expr) -> G.Expr:
  G.Block{G.short_fold(4n,193n,30n,194n,195n,bounds(),G.Share{x})}

def unpack(x: G.Expr) -> G.Expr:
  G.Let{0n,G.First{G.Name{193n}},
  G.Let{30n,G.First{G.Second{G.Name{193n}}},
  G.Let{31n,G.First{G.Second{G.Second{G.Name{193n}}}},
  G.Let{32n,G.Second{G.Second{G.Second{G.Name{193n}}}},x}}}}

def output() -> G.Expr:
  unpack(G.Pair{G.Binary{S.And{},G.Name{32n},G.Name{31n}},G.Name{0n}})

def region(x: G.Expr) -> G.Expr:
  G.If{G.First{G.Name{28n}},G.Block{G.Let{30n,cursor(),
  G.Let{31n,G.Boolean{False{}},G.Let{32n,G.Boolean{True{}},
  G.Let{193n,G.Pair{G.Name{0n},G.Pair{G.Name{30n},G.Pair{G.Name{31n},G.Name{32n}}}},
  G.Let{194n,G.Boolean{False{}},
  G.Let{193n,G.Share{G.Second{turn(x)}},output()}}}}}}},G.Pair{G.Name{6n},G.Name{0n}}}

def recover(+j: Nat,+i: Nat) ->
  {step(walk(j,i)) == region(site(j,i)) : G.Expr}:
  {==}

# The owner in 193 carries receiver, next cursor, relative, and ok.
# Before the field, cursor = 1 and ok = true. A rejecting scalar must
# set the stop bit, advance to 0 and clear ok before leaving the fold.
def packed(+j: Nat,i: Nat,b: Bool) -> S.Value:
  S.apply(~S.pair,record(j,2n),S.apply(~S.pair,S.word64(i),S.apply(~S.pair,S.bit(False{}),S.bit(b))))

def at(+j: Nat) -> G.Env:
  G.Bind{194n,S.bit(False{}),G.Bind{193n,packed(j,1n,True{}),G.Bind{32n,S.bit(True{}),
    G.Bind{31n,S.bit(False{}),G.Bind{30n,S.word64(1n),cond(j)}}}}}

def stopped(+j: Nat) -> S.Value:
  S.apply(~S.pair,S.bit(True{}),packed(j,0n,False{}))

def ended(+j: Nat) -> S.Value:
  S.apply(~S.pair,stopped(j),S.word64(0n))

def unpacked(+j: Nat) -> G.Env:
  G.Bind{32n,S.bit(True{}),G.Bind{31n,S.bit(False{}),G.Bind{30n,S.word64(1n),
    G.Bind{0n,record(j,2n),at(j)}}}}

def load(x: G.Expr) -> G.Expr:
  G.Let{33n,G.Let{33n,G.Widen32{G.Name{30n}},
    G.Second{G.Pair{G.Index{G.Member{0n,4n},G.Name{33n}},G.Name{33n}}}},
    G.Let{30n,G.Column{G.Member{0n,4n},G.Pair{G.Name{33n},G.Integer{6n}}},x}}

def loaded(+j: Nat) -> G.Env:
  G.Bind{30n,S.word64(0n),G.Bind{33n,S.word64(1n),unpacked(j)}}

# Only the field loads are factored out. scalar evaluates the actual
# remaining expression, including padding, reference and kind tests.
def suffix(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,_,x}: suffix(x)
    case v: v

def shape(+j: Nat,+i: Nat) ->
  {site(j,i) == unpack(load(suffix(site(j,i)))) : G.Expr}:
  {==}

def unwind(+j: Nat,+p: S.Policy,+x: G.Expr) ->
  {G.execute(unpack(x),at(j),p) == G.execute(x,unpacked(j),p) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def advance(+j: Nat,+p: S.Policy,+x: G.Expr) ->
  {G.execute(load(x),unpacked(j),p) == G.execute(x,loaded(j),p) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

# Preparing the tree uses the table extents. Keep its input key
# arbitrary here to avoid expanding the unselected reference calls.
# The executing environment still has key 0. field specializes i to 0.
def scalar(+j: Nat,+i: Nat,+p: S.Policy) ->
  {G.execute(suffix(site(j,i)),loaded(j),p) == ended(j) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def field(+j: Nat,+p: S.Policy) ->
  {G.execute(site(j,0n),at(j),p) == ended(j) : S.Value}:
  +y = suffix(site(j,0n))
  %Equal.sym(G.Expr,site(j,0n),unpack(load(y)),shape(j,0n)) :
    {G.execute(_,at(j),p) == ended(j) : S.Value}
  %Equal.sym(S.Value,G.execute(unpack(load(y)),at(j),p),G.execute(load(y),unpacked(j),p),unwind(j,p,load(y))) :
    {_ == ended(j) : S.Value}
  %Equal.sym(S.Value,G.execute(load(y),unpacked(j),p),G.execute(y,loaded(j),p),advance(j,p,y)) :
    {_ == ended(j) : S.Value}
  scalar(j,0n,p)

# Use the continuation of the actual short fold. Selecting only the
# first reply must not silently replace a continue with a break.
def body_tail(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{_,G.Let{195n,_,tail},_}}: tail
    case _: G.Abort{}

def continue_turn(+j: Nat,+p: S.Policy,x: G.Expr,reply: S.Value) -> S.Value:
  G.execute(body_tail(turn(x)),G.Bind{195n,reply,at(j)},p)

def split_turn(+j: Nat,+p: S.Policy,+x: G.Expr) ->
  {G.execute(turn(x),at(j),p) ==
   S.chain(G.execute(x,at(j),p),+v => continue_turn(j,p,x,v)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def broke(+j: Nat,+p: S.Policy,+x: G.Expr,ok: {G.execute(x,at(j),p) == ended(j) : S.Value}) ->
  {G.execute(turn(x),at(j),p) == stopped(j) : S.Value}:
  %Equal.sym(S.Value,G.execute(turn(x),at(j),p),
    S.chain(G.execute(x,at(j),p),+v => continue_turn(j,p,x,v)),split_turn(j,p,x)) :
    {_ == stopped(j) : S.Value}
  %Equal.sym(S.Value,G.execute(x,at(j),p),ended(j),ok) :
    {S.chain(_,+v => continue_turn(j,p,x,v)) == stopped(j) : S.Value}
  {==}

def leave_turn(+j: Nat,p: S.Policy,v: S.Value) -> S.Value:
  G.execute(output(),G.Bind{193n,v,at(j)},p)

def split_region(+j: Nat,+p: S.Policy,+x: G.Expr) ->
  {G.execute(region(x),cond(j),p) ==
   S.chain(S.second(G.execute(turn(x),at(j),p)),+v => leave_turn(j,p,v)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def exit_region(+j: Nat,+p: S.Policy,+x: G.Expr,ok: {G.execute(turn(x),at(j),p) == stopped(j) : S.Value}) ->
  {G.execute(region(x),cond(j),p) == result(j,False{}) : S.Value}:
  %Equal.sym(S.Value,G.execute(region(x),cond(j),p),
    S.chain(S.second(G.execute(turn(x),at(j),p)),+v => leave_turn(j,p,v)),split_region(j,p,x)) :
    {_ == result(j,False{}) : S.Value}
  %Equal.sym(S.Value,G.execute(turn(x),at(j),p),stopped(j),ok) :
    {S.chain(S.second(_),+v => leave_turn(j,p,v)) == result(j,False{}) : S.Value}
  {==}

def visit(+j: Nat,+p: S.Policy) ->
  {G.execute(step(walk(j,0n)),cond(j),p) == result(j,False{}) : S.Value}:
  %Equal.sym(G.Expr,step(walk(j,0n)),region(site(j,0n)),recover(j,0n)) :
    {G.execute(_,cond(j),p) == result(j,False{}) : S.Value}
  exit_region(j,p,site(j,0n),broke(j,p,site(j,0n),field(j,p)))

def finish(+j: Nat,+i: Nat,+p: S.Policy) ->
  {G.execute(next(walk(j,i)),collected(j),p) == cold(j) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

# Reassemble under G.Share, threading the returned receiver into
# the next binding, and finally recover G.eval on the supplied tree.
def refreshed(+j: Nat,+p: S.Policy,+i: Nat,+x: G.Expr,+rest: G.Expr,+env: G.Env,+b: Bool,
              yes: {G.execute(x,env,p) == result(j,b) : S.Value},
              ok: {G.execute(rest,G.Bind{i,result(j,b),env},p) == cold(j) : S.Value}) ->
  {G.execute(G.Let{i,G.Share{x},rest},env,p) == cold(j) : S.Value}:
  %Equal.sym(S.Value,G.execute(x,env,p),result(j,b),yes) :
    {S.chain(_,+v => G.execute(rest,G.Bind{i,v,env},p)) == cold(j) : S.Value}
  ok

def updated(i: Nat,x: G.Expr) -> G.Expr:
  G.Let{0n,G.Second{G.Name{i}},x}

def assembled(x: G.Expr,y: G.Expr,z: G.Expr) -> G.Expr:
  G.Let{28n,G.Share{x},updated(28n,G.Let{196n,G.Share{y},updated(196n,z)})}

def exact(+j: Nat,+i: Nat) ->
  {test(j,i) == assembled(step(test(j,i)),step(walk(j,i)),next(walk(j,i))) : G.Expr}:
  {==}

def run(+j: Nat,+p: S.Policy,+x: G.Expr,+y: G.Expr,+z: G.Expr,
        a: {G.execute(x,base(j),p) == result(j,True{}) : S.Value},
        b: {G.execute(y,cond(j),p) == result(j,False{}) : S.Value},
        c: {G.execute(z,collected(j),p) == cold(j) : S.Value}) ->
  {G.execute(assembled(x,y,z),base(j),p) == cold(j) : S.Value}:
  refreshed(j,p,28n,x,updated(28n,G.Let{196n,G.Share{y},updated(196n,z)}),base(j),True{},a,
    refreshed(j,p,196n,y,updated(196n,z),cond(j),False{},b,c))

def use(+j: Nat,+p: S.Policy,+raw: G.Expr,+tail: G.Expr,+inside: G.Expr,
        a: {raw == frame(tail) : G.Expr},b: {tail == inside : G.Expr},
        ok: {G.execute(inside,base(j),p) == cold(j) : S.Value}) ->
  {G.execute(raw,env(j,0n),p) == cold(j) : S.Value}:
  %Equal.sym(G.Expr,raw,frame(tail),a) : {G.execute(_,env(j,0n),p) == cold(j) : S.Value}
  %Equal.sym(S.Value,G.execute(frame(tail),env(j,0n),p),G.execute(tail,base(j),p),dispatch(j,p,tail)) :
    {_ == cold(j) : S.Value}
  %Equal.sym(G.Expr,tail,inside,b) : {G.execute(_,base(j),p) == cold(j) : S.Value}
  ok

def enter(+j: Nat,+p: S.Policy,+e: G.Expr,
          ok: {G.execute(G.prepare(e,env(j,0n)),env(j,0n),p) == cold(j) : S.Value}) ->
  {G.eval(e,env(j,0n),p) == cold(j) : S.Value}:
  ok

def captured(+j: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),env(j,0n),p) == cold(j) : S.Value}:
  +x = step(test(j,0n))
  +y = step(walk(j,0n))
  +z = next(walk(j,0n))
  enter(j,p,C.tree(),use(j,p,G.prepare(C.tree(),env(j,0n)),test(j,0n),assembled(x,y,z),prepare(j,0n),exact(j,0n),
    run(j,p,x,y,z,size(j,0n,p),visit(j,p),finish(j,0n,p))))
