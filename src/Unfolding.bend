import Base
import ./Semantics.bend as S
import ./Goose.bend as G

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

def inverted(+body: G.Expr, +env: G.Env, +to: G.Expr, inside: {unfold(body,env) == to : G.Expr}) ->
  {unfold(G.Not{body},env) == G.Not{to} : G.Expr}:
  %Equal.sym(G.Expr,unfold(body,env),to,inside) :
    {G.Not{_} == G.Not{to} : G.Expr}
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
