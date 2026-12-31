import Base
import ./Semantics.bend as S
import ./Arithmetic.bend as Arithmetic
import ./Bits.bend as B
import ./Bounds.bend as Bounds
import ./Countdown.bend as Count
import ./Falling.bend as F
import ./Goose.bend as G
import ./Groups.bend as Groups
import ./Leb.bend as Leb
import ./Recursion.bend as Rec
import ./Signed.bend as Z
import ./Threshold.bend as T
import ./Wasm.bend as W

# Unfold the loops of a tree one binding at a time.
#
# G.unfold keeps the value of every local for the limits of later loops. A
# kernel that compares two unfolded trees copies all earlier values with each
# binding. These laws keep the parts as variables, so that only the values
# which set a limit are ever run.

def unfold(+e: G.Expr, +env: G.Env) -> G.Expr:
  G.unfold(16n,False{},e,env)

# Start at the inputs. The tree and the inputs come with their evaluated form,
# and `tree` has a loop.
def start(+tree: G.Expr, +raw: G.Expr, +env: G.Env, +inputs: G.Env, +to: G.Expr,
          read: {raw == tree : G.Expr},
          given: {inputs == env : G.Env},
          any: {G.needs_expansion(tree,True{}) == True{} : Bool},
          body: {unfold(tree,env) == to : G.Expr}) ->
  {G.prepare(raw,inputs) == to : G.Expr}:
  %Equal.sym(G.Expr,raw,tree,read) :
    {G.prepare(_,inputs) == to : G.Expr}
  %Equal.sym(G.Env,inputs,env,given) :
    {G.prepare(tree,_) == to : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(tree,True{}),True{},any) :
    {Bool.pick(G.Expr,_,unfold(tree,env),tree) == to : G.Expr}
  body

# A later loop is sized in the scope of this local.
def let_scope(+slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, +y: G.Expr, +after: G.Expr, +value: S.Value,
              any: {G.needs_expansion(rest,False{}) == True{} : Bool},
              first: {unfold(x,env) == y : G.Expr},
              sized: {G.sizing(y,env) == value : S.Value},
              then: {unfold(rest,G.Bind{slot,value,env}) == after : G.Expr}) ->
  {unfold(G.Let{slot,x,rest},env) == G.Let{slot,y,after} : G.Expr}:
  %Equal.sym(Bool,G.needs_expansion(rest,False{}),True{},any) :
    {G.Let{slot,unfold(x,env),Bool.pick(G.Expr,_,unfold(rest,G.Bind{slot,G.sizing(unfold(x,env),env),env}),unfold(rest,env))} ==
      G.Let{slot,y,after} : G.Expr}
  %Equal.sym(G.Expr,unfold(x,env),y,first) :
    {G.Let{slot,_,unfold(rest,G.Bind{slot,G.sizing(_,env),env})} == G.Let{slot,y,after} : G.Expr}
  %Equal.sym(S.Value,G.sizing(y,env),value,sized) :
    {G.Let{slot,y,unfold(rest,G.Bind{slot,_,env})} == G.Let{slot,y,after} : G.Expr}
  %Equal.sym(G.Expr,unfold(rest,G.Bind{slot,value,env}),after,then) :
    {G.Let{slot,y,_} == G.Let{slot,y,after} : G.Expr}
  {==}

# No later loop depends on this local.
def let_last(+slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, +y: G.Expr, +after: G.Expr,
             none: {G.needs_expansion(rest,False{}) == False{} : Bool},
             first: {unfold(x,env) == y : G.Expr},
             then: {unfold(rest,env) == after : G.Expr}) ->
  {unfold(G.Let{slot,x,rest},env) == G.Let{slot,y,after} : G.Expr}:
  %Equal.sym(Bool,G.needs_expansion(rest,False{}),False{},none) :
    {G.Let{slot,unfold(x,env),Bool.pick(G.Expr,_,unfold(rest,G.Bind{slot,G.sizing(unfold(x,env),env),env}),unfold(rest,env))} ==
      G.Let{slot,y,after} : G.Expr}
  %Equal.sym(G.Expr,unfold(x,env),y,first) :
    {G.Let{slot,_,unfold(rest,env)} == G.Let{slot,y,after} : G.Expr}
  %Equal.sym(G.Expr,unfold(rest,env),after,then) :
    {G.Let{slot,y,_} == G.Let{slot,y,after} : G.Expr}
  {==}

def branch(+test: G.Expr, +yes: G.Expr, +no: G.Expr, +env: G.Env, +a: G.Expr, +b: G.Expr, +c: G.Expr,
           tested: {unfold(test,env) == a : G.Expr},
           taken: {unfold(yes,env) == b : G.Expr},
           other: {unfold(no,env) == c : G.Expr}) ->
  {unfold(G.If{test,yes,no},env) == G.If{a,b,c} : G.Expr}:
  %Equal.sym(G.Expr,unfold(test,env),a,tested) :
    {G.If{_,unfold(yes,env),unfold(no,env)} == G.If{a,b,c} : G.Expr}
  %Equal.sym(G.Expr,unfold(yes,env),b,taken) :
    {G.If{a,_,unfold(no,env)} == G.If{a,b,c} : G.Expr}
  %Equal.sym(G.Expr,unfold(no,env),c,other) :
    {G.If{a,b,_} == G.If{a,b,c} : G.Expr}
  {==}

def block(+body: G.Expr, +env: G.Env, +to: G.Expr, inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Block{body},env) == G.Block{to} : G.Expr}:
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Block{_} == G.Block{to} : G.Expr}
  {==}

def called(+index: Nat, +body: G.Expr, +env: G.Env, +to: G.Expr, inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Call{index,body},env) == G.Call{index,to} : G.Expr}:
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Call{index,_} == G.Call{index,to} : G.Expr}
  {==}

def returned(+body: G.Expr, +env: G.Env, +to: G.Expr, inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Return{body},env) == G.Return{to} : G.Expr}:
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Return{_} == G.Return{to} : G.Expr}
  {==}

def shared(+body: G.Expr, +env: G.Env, +to: G.Expr, inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Share{body},env) == G.Share{to} : G.Expr}:
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Share{_} == G.Share{to} : G.Expr}
  {==}

# A loop with one round for each row of a table.
def rows(+record: Nat, +table: Nat, +body: G.Expr, +env: G.Env, +to: G.Expr, +size: Nat,
         sized: {S.visits(S.member(G.lookup(env,record),table)) == size : Nat},
         inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.LimitedRows{record,table,body},env) == G.Expanded{G.descend(size,0n,to)} : G.Expr}:
  %Equal.sym(Nat,S.visits(S.member(G.lookup(env,record),table)),size,sized) :
    {G.Expanded{G.descend(_,0n,unfold(body,env))} == G.Expanded{G.descend(size,0n,to)} : G.Expr}
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Expanded{G.descend(size,0n,_)} == G.Expanded{G.descend(size,0n,to)} : G.Expr}
  {==}

# A loop with one round for each element of a slice.
def elements(+source: Nat, +body: G.Expr, +env: G.Env, +to: G.Expr, +size: Nat,
             sized: {S.visits(G.lookup(env,source)) == size : Nat},
             inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Across{source,body},env) == G.Expanded{G.descend(size,0n,to)} : G.Expr}:
  %Equal.sym(Nat,S.visits(G.lookup(env,source)),size,sized) :
    {G.Expanded{G.descend(_,0n,unfold(body,env))} == G.Expanded{G.descend(size,0n,to)} : G.Expr}
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Expanded{G.descend(size,0n,_)} == G.Expanded{G.descend(size,0n,to)} : G.Expr}
  {==}

# The evaluation of a tree runs what its loops unfold to.
def evaluated(+tree: G.Expr, +env: G.Env, +policy: S.Policy, +to: G.Expr, made: {G.prepare(tree,env) == to : G.Expr}) ->
  {G.eval(tree,env,policy) == G.execute(to,env,policy) : S.Value}:
  %Equal.sym(G.Expr,G.prepare(tree,env),to,made) :
    {G.execute(_,env,policy) == G.execute(to,env,policy) : S.Value}
  {==}

def combined(+op: S.Op, +x: G.Expr, +y: G.Expr, +env: G.Env, +a: G.Expr, +b: G.Expr,
             left: {unfold(x,env) == a : G.Expr},
             right: {unfold(y,env) == b : G.Expr}) ->
  {unfold(G.Binary{op,x,y},env) == G.Binary{op,a,b} : G.Expr}:
  %Equal.sym(G.Expr,unfold(x,env),a,left) :
    {G.Binary{op,_,unfold(y,env)} == G.Binary{op,a,b} : G.Expr}
  %Equal.sym(G.Expr,unfold(y,env),b,right) :
    {G.Binary{op,a,_} == G.Binary{op,a,b} : G.Expr}
  {==}

def paired(+x: G.Expr, +y: G.Expr, +env: G.Env, +a: G.Expr, +b: G.Expr,
           left: {unfold(x,env) == a : G.Expr},
           right: {unfold(y,env) == b : G.Expr}) ->
  {unfold(G.Pair{x,y},env) == G.Pair{a,b} : G.Expr}:
  %Equal.sym(G.Expr,unfold(x,env),a,left) :
    {G.Pair{_,unfold(y,env)} == G.Pair{a,b} : G.Expr}
  %Equal.sym(G.Expr,unfold(y,env),b,right) :
    {G.Pair{a,_} == G.Pair{a,b} : G.Expr}
  {==}

# Computing the address can call a function that probes another table.
def column(+x: G.Expr, +y: G.Expr, +env: G.Env, +a: G.Expr, +b: G.Expr,
           table: {unfold(x,env) == a : G.Expr},
           address: {unfold(y,env) == b : G.Expr}) ->
  {unfold(G.Column{x,y},env) == G.Column{a,b} : G.Expr}:
  %Equal.sym(G.Expr,unfold(x,env),a,table) :
    {G.Column{_,unfold(y,env)} == G.Column{a,b} : G.Expr}
  %Equal.sym(G.Expr,unfold(y,env),b,address) :
    {G.Column{a,_} == G.Column{a,b} : G.Expr}
  {==}

def inverted(+body: G.Expr, +env: G.Env, +to: G.Expr, inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Not{body},env) == G.Not{to} : G.Expr}:
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Not{_} == G.Not{to} : G.Expr}
  {==}

def updated(+slot: Nat, +field: Nat, +body: G.Expr, +env: G.Env, +to: G.Expr, inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Update{slot,field,body},env) == G.Update{slot,field,to} : G.Expr}:
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Update{slot,field,_} == G.Update{slot,field,to} : G.Expr}
  {==}

def settled(+body: G.Expr, +env: G.Env, +to: G.Expr, inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Settle{body},env) == G.Settle{to} : G.Expr}:
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Settle{_} == G.Settle{to} : G.Expr}
  {==}

# What follows a value that is there, and what follows a fault.
def passes(+value: S.Atom, +rest: S.Value) -> {S.seq(S.Good{value},rest) == rest : S.Value}:
  {==}

def stops(+rest: S.Value) -> {S.seq(S.Fault{},rest) == S.Fault{} : S.Value}:
  {==}

# Run a tree up to its first loop, one local at a time. The values of all locals
# so far stay evaluated, where a kernel would keep each as a program over the
# locals before it.
def entered(+tree: G.Expr, +inputs: G.Env, +env: G.Env, +policy: S.Policy, +to: S.Value,
            given: {inputs == env : G.Env},
            rest: {G.execute(tree,env,policy) == to : S.Value}) ->
  {G.execute(tree,inputs,policy) == to : S.Value}:
  %Equal.sym(G.Env,inputs,env,given) :
    {G.execute(tree,_,policy) == to : S.Value}
  rest

# The same run with the tree and its locals spelled in another way.
def spelled(+tree: G.Expr, +env: G.Env, +tree2: G.Expr, +env2: G.Env, +policy: S.Policy, +to: S.Value,
            first: {tree == tree2 : G.Expr}, second: {env == env2 : G.Env},
            rest: {G.execute(tree2,env2,policy) == to : S.Value}) ->
  {G.execute(tree,env,policy) == to : S.Value}:
  %Equal.sym(G.Expr,tree,tree2,first) : {G.execute(_,env,policy) == to : S.Value}
  %Equal.sym(G.Env,env,env2,second) : {G.execute(tree2,_,policy) == to : S.Value}
  rest

# Rename the remaining code and its environment without running a loop in them.
def resumed(+tree: G.Expr, +env: G.Env, +next: G.Expr, +there: G.Env, +policy: S.Policy, +to: S.Value,
            code: {tree == next : G.Expr}, given: {env == there : G.Env},
            rest: {G.execute(next,there,policy) == to : S.Value}) ->
  {G.execute(tree,env,policy) == to : S.Value}:
  %Equal.sym(G.Expr,tree,next,code) : {G.execute(_,env,policy) == to : S.Value}
  entered(next,env,there,policy,to,given,rest)

def in_block(+x: G.Expr, +env: G.Env, +policy: S.Policy, +to: S.Value, rest: {G.execute(x,env,policy) == to : S.Value}) ->
  {G.execute(G.Block{x},env,policy) == to : S.Value}:
  rest

def in_share(+x: G.Expr, +env: G.Env, +policy: S.Policy, +to: S.Value, rest: {G.execute(x,env,policy) == to : S.Value}) ->
  {G.execute(G.Share{x},env,policy) == to : S.Value}:
  rest

def in_return(+x: G.Expr, +env: G.Env, +policy: S.Policy, +to: S.Value, rest: {G.execute(x,env,policy) == to : S.Value}) ->
  {G.execute(G.Return{x},env,policy) == to : S.Value}:
  rest

def in_call(+index: Nat, +x: G.Expr, +env: G.Env, +policy: S.Policy, +to: S.Value, rest: {G.execute(x,env,policy) == to : S.Value}) ->
  {G.execute(G.Call{index,x},env,policy) == to : S.Value}:
  rest

def bound(+again: Bool, +a: S.Atom, +slot: Nat, +rest: G.Expr, +env: G.Env, +policy: S.Policy) ->
  {S.stage(again,S.Good{a},+v => G.execute(rest,G.Bind{slot,v,env},policy)) == G.execute(rest,G.Bind{slot,S.Good{a},env},policy) : S.Value}:
  match again:
    case True{}: {==}
    case False{}: {==}

# A local with a known value.
def let_good(+slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, +policy: S.Policy, +a: S.Atom, +to: S.Value,
             first: {G.execute(x,env,policy) == S.Good{a} : S.Value},
             then: {G.execute(rest,G.Bind{slot,S.Good{a},env},policy) == to : S.Value}) ->
  {G.execute(G.Let{slot,x,rest},env,policy) == to : S.Value}:
  %Equal.sym(S.Value,G.execute(x,env,policy),S.Good{a},first) :
    {S.stage(G.replaces(slot,x),_,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == to : S.Value}
  %Equal.sym(S.Value,S.stage(G.replaces(slot,x),S.Good{a},+v => G.execute(rest,G.Bind{slot,v,env},policy)),
             G.execute(rest,G.Bind{slot,S.Good{a},env},policy),bound(G.replaces(slot,x),a,slot,rest,env,policy)) :
    {_ == to : S.Value}
  then

# The value of this local contains a loop.
def let_open(+slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, +policy: S.Policy, +value: S.Value, +to: S.Value,
             first: {G.execute(x,env,policy) == value : S.Value},
             then: {S.stage(G.replaces(slot,x),value,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == to : S.Value}) ->
  {G.execute(G.Let{slot,x,rest},env,policy) == to : S.Value}:
  %Equal.sym(S.Value,G.execute(x,env,policy),value,first) :
    {S.stage(G.replaces(slot,x),_,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == to : S.Value}
  then

# Two programs that go on with the same value and agree for each.
def chained(value: S.Value, a: @+v:S.Value -> S.Value, b: @+v:S.Value -> S.Value, then: @+v:S.Value -> {a(v) == b(v) : S.Value}) ->
  {S.chain(value,a) == S.chain(value,b) : S.Value}:
  match value:
    case S.Fault{}: {==}
    case S.Good{x}: then(S.Good{x})

# The two kinds of locals with what follows them checked for any value of the local.
def let_chained(+slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, +policy: S.Policy, +value: S.Value, after: @+v:S.Value -> S.Value,
                waits: {G.replaces(slot,x) == True{} : Bool},
                first: {G.execute(x,env,policy) == value : S.Value},
                then: @+v:S.Value -> {G.execute(rest,G.Bind{slot,v,env},policy) == after(v) : S.Value}) ->
  {G.execute(G.Let{slot,x,rest},env,policy) == S.chain(value,after) : S.Value}:
  %Equal.sym(S.Value,G.execute(x,env,policy),value,first) :
    {S.stage(G.replaces(slot,x),_,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == S.chain(value,after) : S.Value}
  %Equal.sym(Bool,G.replaces(slot,x),True{},waits) :
    {S.stage(_,value,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == S.chain(value,after) : S.Value}
  chained(value,+v => G.execute(rest,G.Bind{slot,v,env},policy),after,then)

def let_bound(+slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, +policy: S.Policy, +value: S.Value, after: @+v:S.Value -> S.Value,
              strict: {G.replaces(slot,x) == False{} : Bool},
              first: {G.execute(x,env,policy) == value : S.Value},
              then: @+v:S.Value -> {G.execute(rest,G.Bind{slot,v,env},policy) == after(v) : S.Value}) ->
  {G.execute(G.Let{slot,x,rest},env,policy) == S.bind(value,after) : S.Value}:
  %Equal.sym(S.Value,G.execute(x,env,policy),value,first) :
    {S.stage(G.replaces(slot,x),_,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == S.bind(value,after) : S.Value}
  %Equal.sym(Bool,G.replaces(slot,x),False{},strict) :
    {S.stage(_,value,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == S.bind(value,after) : S.Value}
  %Equal.sym(S.Value,G.execute(rest,G.Bind{slot,value,env},policy),after(value),then(value)) :
    {S.seq(value,_) == S.bind(value,after) : S.Value}
  {==}

# The same for a local that is bound strictly. What follows it is checked for any
# value of the local.
def let_strict(+slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, +policy: S.Policy, +value: S.Value, +after: S.Value, +to: S.Value,
               strict: {G.replaces(slot,x) == False{} : Bool},
               first: {G.execute(x,env,policy) == value : S.Value},
               then: {G.execute(rest,G.Bind{slot,value,env},policy) == after : S.Value},
               joined: {S.seq(value,after) == to : S.Value}) ->
  {G.execute(G.Let{slot,x,rest},env,policy) == to : S.Value}:
  %Equal.sym(S.Value,G.execute(x,env,policy),value,first) :
    {S.stage(G.replaces(slot,x),_,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == to : S.Value}
  %Equal.sym(Bool,G.replaces(slot,x),False{},strict) :
    {S.stage(_,value,+v => G.execute(rest,G.Bind{slot,v,env},policy)) == to : S.Value}
  %Equal.sym(S.Value,G.execute(rest,G.Bind{slot,value,env},policy),after,then) :
    {S.seq(value,_) == to : S.Value}
  joined

def chosen(+test: G.Expr, +yes: G.Expr, +no: G.Expr, +env: G.Env, +policy: S.Policy,
           +a: S.Value, +b: S.Value, +c: S.Value, +to: S.Value,
           first: {G.execute(test,env,policy) == a : S.Value},
           second: {G.execute(yes,env,policy) == b : S.Value},
           third: {G.execute(no,env,policy) == c : S.Value},
           joined: {S.choose(a,b,c) == to : S.Value}) ->
  {G.execute(G.If{test,yes,no},env,policy) == to : S.Value}:
  %Equal.sym(S.Value,G.execute(test,env,policy),a,first) :
    {S.choose(_,G.execute(yes,env,policy),G.execute(no,env,policy)) == to : S.Value}
  %Equal.sym(S.Value,G.execute(yes,env,policy),b,second) :
    {S.choose(a,_,G.execute(no,env,policy)) == to : S.Value}
  %Equal.sym(S.Value,G.execute(no,env,policy),c,third) :
    {S.choose(a,b,_) == to : S.Value}
  joined

# Discard a common successful prefix and keep a fault on both sides.
def sequence(test: S.Value, x: S.Value, y: S.Value, same: {x == y : S.Value}) ->
  {S.seq(test,x) == S.seq(test,y) : S.Value}:
  match test:
    case S.Fault{}: {==}
    case S.Good{a}: same

def following(test: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value,
              same: @+x:S.Atom -> {f(S.Good{x}) == g(S.Good{x}) : S.Value}) ->
  {S.chain(test,f) == S.chain(test,g) : S.Value}:
  match test:
    case S.Fault{}: {==}
    case S.Good{+x}: same(x)

# When the update's continuation and the alternative both fail,
# evaluating the condition or the update cannot produce an answer.
def failed_update(test: S.Value, change: S.Value, other: S.Value,
                  skipped: {other == S.Fault{} : S.Value}) ->
  {S.choose(test,S.chain(change,+v => S.Fault{}),other) == S.Fault{} : S.Value}:
  match test:
    case S.Good{S.Bit{False{}}}: skipped
    case S.Good{S.Bit{True{}}}:
      match change:
        case S.Fault{}: {==}
        case S.Good{a}: {==}
    case S.Fault{}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Int{width,bits}}: {==}
    case S.Good{S.Float{width,bits}}: {==}
    case S.Good{S.Limit{sign,bits}}: {==}
    case S.Good{S.Power{bits}}: {==}
    case S.Good{S.Flags{xs}}: {==}
    case S.Good{S.Table{rows}}: {==}
    case S.Good{S.Row{cells}}: {==}
    case S.Good{S.PendingRow{cells}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{key,value,rest}}: {==}
    case S.Good{S.Buffer{start,xs}}: {==}
    case S.Good{S.View{i,j,d}}: {==}
    case S.Good{S.Pair{a,b}}: {==}

def below_zero(+sign: Bool, +x: Nat) ->
  {sign == Cmp.is_lt(Z.order(sign,False{},x,0n)) : Bool}:
  match sign:
    case True{}: {==}
    case False{}:
      match x:
        case 0n: {==}
        case 1n+n: {==}

def negative(+x: Nat) ->
  {Z.high(63n,x) == Cmp.is_lt(Z.compare(x,0n)) : Bool}:
  below_zero(Z.high(63n,x),x)

# When both paths need the same induction hypothesis, select the path
# before applying it. A non-boolean test makes both programs fault.
def by_choice(test: S.Value, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value,
              path: @+bit:Bool -> {S.choose(S.Good{S.Bit{bit}},a,b) == S.choose(S.Good{S.Bit{bit}},c,d) : S.Value}) ->
  {S.choose(test,a,b) == S.choose(test,c,d) : S.Value}:
  match test:
    case S.Good{S.Bit{bit}}: path(bit)
    case S.Fault{}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Int{width,bits}}: {==}
    case S.Good{S.Float{width,bits}}: {==}
    case S.Good{S.Limit{sign,bits}}: {==}
    case S.Good{S.Power{bits}}: {==}
    case S.Good{S.Flags{xs}}: {==}
    case S.Good{S.Table{rows}}: {==}
    case S.Good{S.Row{cells}}: {==}
    case S.Good{S.PendingRow{cells}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{key,value,rest}}: {==}
    case S.Good{S.Buffer{start,xs}}: {==}
    case S.Good{S.View{i,j,d}}: {==}
    case S.Good{S.Pair{a,b}}: {==}

# Two programs that take the same branches and agree in each of them.
def branches(+test: S.Value, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value,
             yes: {a == c : S.Value}, no: {b == d : S.Value}) ->
  {S.choose(test,a,b) == S.choose(test,c,d) : S.Value}:
  %Equal.sym(S.Value,a,c,yes) :
    {S.choose(test,_,b) == S.choose(test,c,d) : S.Value}
  %Equal.sym(S.Value,b,d,no) :
    {S.choose(test,c,_) == S.choose(test,c,d) : S.Value}
  {==}

# A pushed row makes a table one row longer.
def longer(xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>) -> {S.rows(S.extend_cells(xs,a)) == 1n+S.rows(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> t:
      %longer(t,a) : {1n+S.rows(S.extend_cells(t,a)) == 1n+_ : Nat}
      {==}

# What follows a row that is there.
def found(+again: Bool, +a: S.Atom, +slot: Nat, +rest: G.Expr, +env: G.Env, +policy: S.Policy) ->
  {S.stage(again,S.within(True{},S.Good{a}),+v => G.execute(rest,G.Bind{slot,v,env},policy)) ==
    G.execute(rest,G.Bind{slot,S.Good{a},env},policy) : S.Value}:
  match again:
    case True{}: {==}
    case False{}: {==}

# Text that fits twice also fits once.
def room(+x: Nat, +y: Nat) -> {Cmp.is_le(Nat.cmp(x,Nat.add(x,y))) == True{} : Bool}:
  match x:
    case 0n:
      match y:
        case 0n: {==}
        case 1n+n: {==}
    case 1n+i: room(i,y)

def unset(+high: Bool, ok: {Bool.not(high) == True{} : Bool}) -> {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},Rec.never(ok))

# A number up to a bound of at most k bits has at most k bits too. A test compared both.
def inside(+k: Nat, +x: Nat, +bound: Nat, +c: Cmp, clear: {Z.high(k,bound) == False{} : Bool}, upto: {Cmp.is_le(c) == True{} : Bool},
           order: {Nat.cmp(x,bound) == c : Cmp}) -> Z.Below(x,Z.weight(k)):
  most : {Cmp.is_le(Nat.cmp(x,bound)) == True{} : Bool} = %Equal.sym(Cmp,Nat.cmp(x,bound),c,order) : {Cmp.is_le(_) == True{} : Bool} upto
  T.grow(x,1n+bound,Z.weight(k),F.most(x,bound,most),F.small(k,bound,clear))

# A digit of a number with the mark that another one follows: it is below 256.
def mark(+x: Nat) -> Nat:
  B.disjoin(64n,B.masked(64n,x,127n),128n)

def marked(+x: Nat) -> {mark(x) == 128n+B.low(7n,x) : Nat}:
  %Equal.sym(Nat,mark(x),Groups.combine(64n,B.masked(64n,x,127n),128n),B.word_or_bits(64n,B.masked(64n,x,127n),128n)) :
    {_ == 128n+B.low(7n,x) : Nat}
  Groups.set(x)

def byte(+x: Nat) -> Z.Below(mark(x),Z.weight(8n)):
  %Equal.sym(Nat,mark(x),128n+B.low(7n,x),marked(x)) : Z.Below(_,Z.weight(8n))
  Groups.high8(x)

def digit(+k: Nat, +x: Nat, +v: Nat, same: {mark(x) == v : Nat}, clear: {Z.high(k,255n) == False{} : Bool}) -> Z.Below(v,Z.weight(k)):
  %same : Z.Below(_,Z.weight(k))
  T.grow(mark(x),256n,Z.weight(k),byte(x),F.small(k,255n,clear))

# A length above zero as an i64 has a clear sign bit, so it is a word too.
def positive(+x: Nat, order: {GT{} == Z.compare(x,0n) : Cmp}) -> {Z.high(63n,x) == False{} : Bool}:
  Count.sign(x,%order : {Cmp.is_ge(_) == True{} : Bool} {==})

def wider(+k: Nat, +more: Nat, +all: Nat, +x: Nat, clear: {Z.high(k,x) == False{} : Bool}, sum: {Nat.add(k,more) == all : Nat}) -> Z.Below(x,Z.weight(all)):
  %sum : Z.Below(x,Z.weight(_))
  Bounds.filled(False{},k,more,x,F.small(k,x,clear))

def word(+x: Nat, clear: {Z.high(63n,x) == False{} : Bool}) -> Z.Below(x,Z.weight(64n)):
  wider(63n,1n,64n,x,clear,{==})

def taken(+a: Nat, b: Nat, +x: Nat, same: {S.difference(64n,a,b) == x : Nat}, fit: Z.Below(a,Z.weight(64n))) -> Z.Below(x,Z.weight(64n)):
  %same : Z.Below(_,Z.weight(64n))
  Arithmetic.subtract_fits(64n,a,b,fit)

# A number below 2^64 has at most ten groups of seven bits.
def regrouped(+n: Nat, +a: Nat, +b: Nat, same: {a == b : Nat}, fit: Leb.Fits(n,a)) -> Leb.Fits(n,b):
  %same : Leb.Fits(n,_)
  fit

def groups(+x: Nat, fit: Z.Below(x,Z.weight(64n))) -> Leb.Fits(10n,x):
  regrouped(10n,B.low(64n,x),x,B.recover(64n,x,fit),Leb.word(x))

# Bytes behind a text that already grew are one more part of it.
def beyond(xs: List<&2,Nat>, +ys: List<&2,Nat>, +zs: List<&2,Nat>) ->
  {S.concat(xs,S.concat(ys,zs)) == S.concat(S.concat(xs,ys),zs) : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case x <> t:
      %beyond(t,ys,zs) : {x <> S.concat(t,S.concat(ys,zs)) == x <> _ : List<&2,Nat>}
      {==}

def nothing(xs: List<&2,Nat>) -> {xs == S.concat(xs,Nil{}) : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case x <> t:
      %nothing(t) : {x <> t == x <> _ : List<&2,Nat>}
      {==}

def joined(+xs: List<&2,Nat>, +ys: List<&2,Nat>, zs: List<&2,Nat>) ->
  {S.concat(xs,S.concat(ys,zs)) == S.joined(S.concat(xs,ys),zs) : List<&2,Nat>}:
  match zs:
    case Nil{}:
      %nothing(ys) : {S.concat(xs,_) == S.concat(xs,ys) : List<&2,Nat>}
      {==}
    case +z <> +t: beyond(xs,ys,z <> t)

# A number that a shift to the right leaves is as much smaller.
def shifted(+n: Nat, +k: Nat, +all: Nat, +x: Nat, sum: {all == Nat.add(n,k) : Nat}, fit: Z.Below(x,Z.weight(all))) -> Z.Below(B.high(n,x),Z.weight(k)):
  Leb.quotient(n,k,x,%sum : Z.Below(x,Z.weight(_)) fit)

def clear(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) -> {False{} == Z.high(k,x) : Bool}:
  Equal.sym(Bool,Z.high(k,x),False{},unset(Z.high(k,x),F.fits(x,k,fit)))

def kept(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) -> {x == B.low(k,x) : Nat}:
  Equal.sym(Nat,B.low(k,x),x,B.recover(k,x,fit))

# A shift of a number without a sign fills nothing in.
def unsigned(+width: Nat, +extra: Nat, +x: Nat) -> {x == B.fill(False{},width,extra,x) : Nat}:
  {==}

# A program in another form.
def same_code(+a: W.Code, +b: W.Code, same: {a == b : W.Code}) -> {a == b : W.Code}:
  same

def same_tree(+a: G.Expr, +b: G.Expr, same: {a == b : G.Expr}) -> {a == b : G.Expr}:
  same

# The stack that a program needs, from that of the program it equals.
def stack(+a: W.Code, +b: W.Code, +to: W.Frames, same: {a == b : W.Code}, need: {to == W.stack_use(b) : W.Frames}) -> {to == W.stack_use(a) : W.Frames}:
  %Equal.sym(W.Code,a,b,same) : {to == W.stack_use(_) : W.Frames}
  need

# Evaluate the sides of an equality one at a time. The kernel has a limit for each proof.
def predicate_sides(+a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, left: {a == c : S.Value}, right: {b == d : S.Value}, rest: {S.predicate(c) == S.predicate(d) : Maybe<&2,Bool>}) ->
  {S.predicate(a) == S.predicate(b) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,a,c,left) : {S.predicate(_) == S.predicate(b) : Maybe<&2,Bool>}
  %Equal.sym(S.Value,b,d,right) : {S.predicate(c) == S.predicate(_) : Maybe<&2,Bool>}
  rest

def evaluated_sides(+a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, left: {a == c : S.Value}, right: {b == d : S.Value}, rest: {c == d : S.Value}) ->
  {a == b : S.Value}:
  %Equal.sym(S.Value,a,c,left) : {_ == b : S.Value}
  %Equal.sym(S.Value,b,d,right) : {c == _ : S.Value}
  rest

# The first configuration of a run with loops. The program and the plan are variables here, so that nothing runs yet.
def begins(+at: Nat, +depth: Nat, +code: W.Code, +ls: W.Locals, +m: Nat, +plan: W.Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
           +width: Nat, +trips: W.Trips, +callees: W.Callees, +r: Nat, +place: Nat, +first: W.Slot, +rest: W.Slot,
           +turns: Nat, +size: Nat, +copies: W.Code, +parts: W.Plan, +held: W.Locals, +cells: W.Slot, +here: Nat, +most: Nat,
           record: {W.get(ls,at) == W.Record{r,0n,W.Cell{place,first,rest}} : W.Slot},
           enough: {Bool.and(W.without_rounds(plan),Nat.is_le(W.stack_need(code),limit)) == True{} : Bool},
           counted: {W.plan_size(plan) == turns : Nat}, sized: {Nat.add(W.code_size(code),W.plan_size(plan)) == size : Nat},
           copied: {W.with_trips(code,width,trips,callees) == copies : W.Code}, planned: {plan == parts : W.Plan}, given: {ls == held : W.Locals},
           laid: {W.Cell{place,first,rest} == cells : W.Slot}, roomy: {room == here : Nat}, limited: {limit == most : Nat}) ->
  {W.run_looped(at,depth,code,ls,m,plan,keys,room,limit,width,trips,callees) ==
   W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,at),W.Record{r,0n,W.Cell{place,first,rest}},record) :
    {W.procedure_looped(depth,code,ls,_,m,plan,keys,room,limit,W.with_trips(code,width,trips,callees)) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(Bool,Bool.and(W.without_rounds(plan),Nat.is_le(W.stack_need(code),limit)),True{},enough) :
    {S.within(_,W.looped_run(depth,W.plan_size(plan),W.End{},Nat.add(W.code_size(code),W.plan_size(plan)),W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},W.with_trips(code,width,trips,callees),plan,Nil{}},Nat.add(W.code_size(code),W.plan_size(plan)),r,W.Cell{place,first,rest},keys,m,limit)) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(Nat,Nat.add(W.code_size(code),W.plan_size(plan)),size,sized) : {W.looped_run(depth,W.plan_size(plan),W.End{},_,W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},W.with_trips(code,width,trips,callees),plan,Nil{}},_,r,W.Cell{place,first,rest},keys,m,limit) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(Nat,W.plan_size(plan),turns,counted) : {W.looped_run(depth,_,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},W.with_trips(code,width,trips,callees),plan,Nil{}},size,r,W.Cell{place,first,rest},keys,m,limit) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(W.Code,W.with_trips(code,width,trips,callees),copies,copied) : {W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},_,plan,Nil{}},size,r,W.Cell{place,first,rest},keys,m,limit) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(W.Plan,plan,parts,planned) : {W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},copies,_,Nil{}},size,r,W.Cell{place,first,rest},keys,m,limit) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(W.Locals,ls,held,given) : {W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},_,0n,room},copies,parts,Nil{}},size,r,W.Cell{place,first,rest},keys,m,limit) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(W.Slot,W.Cell{place,first,rest},cells,laid) : {W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,room},copies,parts,Nil{}},size,r,_,keys,m,limit) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(Nat,room,here,roomy) : {W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,_},copies,parts,Nil{}},size,r,cells,keys,m,limit) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  %Equal.sym(Nat,limit,most,limited) : {W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,_) == W.looped_run(depth,turns,W.End{},size,W.Walk{W.Resting{W.EmptyStack{},held,0n,here},copies,parts,Nil{}},size,r,cells,keys,m,most) : S.Value}
  {==}

def same_number(+a: Nat, +b: Nat, same: {a == b : Nat}) -> {a == b : Nat}:
  same

# A successful pair of signed tests 0 <= x < y licenses the two
# conversions to unsigned words, even if neither variable is a literal.
def not_negative(+x: Nat, ok: {False{} == Cmp.is_lt(Z.compare(x,0n)) : Bool}) ->
  {False{} == Z.high(63n,x) : Bool}:
  Equal.trans(Bool,False{},Cmp.is_lt(Z.compare(x,0n)),Z.high(63n,x),ok,
    Equal.sym(Bool,Z.high(63n,x),Cmp.is_lt(Z.compare(x,0n)),negative(x)))

def higher(+x: Nat, +y: Nat, +sign: Bool,
           ok: {False{} == Cmp.is_ge(Z.order(False{},sign,x,y)) : Bool}) ->
  {False{} == sign : Bool}:
  match sign:
    case True{}: ok
    case False{}: {==}

def above_nonnegative(+x: Nat, +y: Nat, lower: {False{} == Cmp.is_lt(Z.compare(x,0n)) : Bool},
                      upper: {False{} == Cmp.is_ge(Z.compare(x,y)) : Bool}) ->
  {False{} == Z.high(63n,y) : Bool}:
  higher(x,y,Z.high(63n,y),
    %Equal.sym(Bool,False{},Z.high(63n,x),not_negative(x,lower)) :
      {False{} == Cmp.is_ge(Z.order(_,Z.high(63n,y),x,y)) : Bool}
    upper)

# Subtraction of two nonnegative signed words cannot overflow.
def short_difference(+k: Nat, +x: Nat, +y: Nat,
                     fits: {False{} == Z.high(k,x) : Bool}, other: {Z.high(k,y) == False{} : Bool}) ->
  {True{} == S.nonzero(S.Minus{},k,x,y) : Bool}:
  %fits :
    {True{} == Bool.or(Bool.not(Bool.or(_,Z.high(k,y))), S.test(S.Minus{},k,S.rank(k,x),S.rank(k,y))) : Bool}
  %Equal.sym(Bool,Z.high(k,y),False{},other) :
    {True{} == Bool.or(Bool.not(Bool.or(False{},_)), S.test(S.Minus{},k,S.rank(k,x),S.rank(k,y))) : Bool}
  {==}

def safe_below(+k: Nat, +y: Nat, +x: Nat, fits: {False{} == Z.high(k,x) : Bool}, other: {Z.high(k,y) == False{} : Bool}) ->
  {True{} == S.safe(S.Minus{},k,x,y) : Bool}:
  match y x:
    case 0n _: {==}
    case 1n+j 0n: short_difference(k,0n,1n+j,fits,other)
    case 1n+j 1n+i: short_difference(k,1n+i,1n+j,fits,other)

def safe_difference(+k: Nat, +x: Nat, +n: Nat, +y: Nat, limit: {True{} == Nat.is_le(x,n) : Bool},
                    small: {Z.high(k,n) == False{} : Bool}, other: {Z.high(k,y) == False{} : Bool}) ->
  {True{} == S.safe(S.Minus{},k,x,y) : Bool}:
  safe_below(k,y,x,clear(k,x,T.grow(x,1n+n,Z.weight(k),
    F.most(x,n,Equal.sym(Bool,True{},Nat.is_le(x,n),limit)),F.small(k,n,small))),other)

# The same state of a run with its copies, its walk and its fields spelled in another way.
def respelled(+depth: Nat, +turns: Nat, +copies: W.Code, +fuel: Nat, +walk: W.Walk, +full: Nat, +r: Nat, +fields: W.Slot,
              +keys: List<&2,Nat>, +m: Nat, +limit: Nat, +copies2: W.Code, +walk2: W.Walk, +fields2: W.Slot, +end: S.Value,
              first: {copies == copies2 : W.Code}, second: {walk == walk2 : W.Walk}, third: {fields == fields2 : W.Slot},
              rest: {W.looped_run(depth,turns,copies2,fuel,walk2,full,r,fields2,keys,m,limit) == end : S.Value}) ->
  {W.looped_run(depth,turns,copies,fuel,walk,full,r,fields,keys,m,limit) == end : S.Value}:
  %Equal.sym(W.Code,copies,copies2,first) : {W.looped_run(depth,turns,_,fuel,walk,full,r,fields,keys,m,limit) == end : S.Value}
  %Equal.sym(W.Walk,walk,walk2,second) : {W.looped_run(depth,turns,copies2,fuel,_,full,r,fields,keys,m,limit) == end : S.Value}
  %Equal.sym(W.Slot,fields,fields2,third) : {W.looped_run(depth,turns,copies2,fuel,walk2,full,r,_,keys,m,limit) == end : S.Value}
  rest

# A run with some of its turns made, whose fuel is written in another way.
def ran(run: Nat -> S.Value, +a: Nat, +b: Nat, +now: S.Value, +end: S.Value, same: {a == b : Nat},
        +made: {run(a) == now : S.Value}, +rest: {now == end : S.Value}) -> {run(b) == end : S.Value}:
  %same : {run(_) == end : S.Value}
  %Equal.sym(S.Value,run(a),now,made) : {_ == end : S.Value}
  rest
