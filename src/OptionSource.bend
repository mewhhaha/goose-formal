import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Sequence.bend as Q

# The source side of a setter which compares its text with several
# static names. Run and its proof describe one same_bytes call, either
# in the generated model or in the captured expression.
type Case is Data:
  Case{value: Nat, first: List<&2,Nat>, others: List<&2,List<&2,Nat>>}

def Run() -> Type:
  @+p: S.Policy -> @+env: G.Env -> @+text: List<&2,Nat> -> @+name: List<&2,Nat> -> S.Value

def either(~run: Run(), others: List<&2,List<&2,Nat>>, +p: S.Policy, +env: G.Env, +text: List<&2,Nat>, test: S.Value) -> S.Value:
  match others:
    case Nil{}: test
    case +y <> rest: either(~run,rest,p,env,text,S.binary(S.Or{},p,test,run(p,env,text,y)))

def member(others: List<&2,List<&2,Nat>>, +text: List<&2,Nat>, b: Bool) -> Bool:
  match others:
    case Nil{}: b
    case y <> rest: Bool.or(b,member(rest,text,Q.equal(text,y)))

def choose(cases: List<&2,Case>, +text: List<&2,Nat>) -> Maybe<&2,Nat>:
  match cases:
    case Nil{}: None{}
    case Case{v,x,others} <> rest: Bool.pick(Maybe<&2,Nat>,member(others,text,Q.equal(text,x)),Some{v},choose(rest,text))

def outcome(choice: Maybe<&2,Nat>, +key: Nat, rest: S.Atom, other: S.Atom) -> S.Atom:
  match choice:
    case Some{v}: S.Field{key,S.Word{v},rest}
    case None{}: other

def ladder(~run: Run(), cases: List<&2,Case>, +p: S.Policy, +env: G.Env, +text: List<&2,Nat>,
           +key: Nat, +rest: S.Atom, other: S.Atom) -> S.Value:
  match cases:
    case Nil{}: S.Good{other}
    case Case{v,+x,others} <> more:
      S.choose(either(~run,others,p,env,text,run(p,env,text,x)),S.Good{S.Field{key,S.Word{v},rest}},
        ladder(~run,more,p,env,text,key,rest,other))

def Known(~run: Run()) -> Type:
  @+p: S.Policy -> @+env: G.Env -> @+text: List<&2,Nat> -> @+name: List<&2,Nat> ->
    {run(p,env,text,name) == S.bit(Q.equal(text,name)) : S.Value}

def joined(+p: S.Policy, +a: Bool, +b: Bool) ->
  {S.binary(S.Or{},p,S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def associate(+others: List<&2,List<&2,Nat>>, +text: List<&2,Nat>, +a: Bool, +b: Bool) ->
  {S.bit(member(others,text,Bool.or(a,b))) == S.bit(Bool.or(a,member(others,text,b))) : S.Value}:
  match others a:
    case Nil{} x: {==}
    case y <> rest True{}: {==}
    case y <> rest False{}: {==}

def extended(+p: S.Policy, +test: S.Value, +found: S.Value, +a: Bool, +b: Bool, eq: {test == S.bit(a) : S.Value},
             same: {found == S.bit(b) : S.Value}) -> {S.binary(S.Or{},p,test,found) == S.bit(Bool.or(a,b)) : S.Value}:
  %Equal.sym(S.Value,test,S.bit(a),eq) : {S.binary(S.Or{},p,_,found) == S.bit(Bool.or(a,b)) : S.Value}
  %Equal.sym(S.Value,found,S.bit(b),same) : {S.binary(S.Or{},p,S.bit(a),_) == S.bit(Bool.or(a,b)) : S.Value}
  joined(p,a,b)

def any(~run: Run(), ~known: Known(~run), others: List<&2,List<&2,Nat>>, +p: S.Policy, +env: G.Env,
        +text: List<&2,Nat>, +test: S.Value, +b: Bool, eq: {test == S.bit(b) : S.Value}) ->
  {either(~run,others,p,env,text,test) == S.bit(member(others,text,b)) : S.Value}:
  match others:
    case Nil{}: eq
    case +y <> +rest:
      +c = Q.equal(text,y)
      +next = S.binary(S.Or{},p,test,run(p,env,text,y))
      Equal.trans(S.Value,either(~run,rest,p,env,text,next),S.bit(member(rest,text,Bool.or(b,c))),
        S.bit(Bool.or(b,member(rest,text,c))),
        any(~run,~known,rest,p,env,text,next,Bool.or(b,c),extended(p,test,run(p,env,text,y),b,c,eq,known(p,env,text,y))),
        associate(rest,text,b,c))

def picked(+b: Bool, +v: Nat, +choice: Maybe<&2,Nat>, +key: Nat, +rest: S.Atom, +other: S.Atom) ->
  {S.choose(S.bit(b),S.Good{S.Field{key,S.Word{v},rest}},S.Good{outcome(choice,key,rest,other)}) ==
   S.Good{outcome(Bool.pick(Maybe<&2,Nat>,b,Some{v},choice),key,rest,other)} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def step(+b: Bool, +v: Nat, +test: S.Value, +no: S.Value, +choice: Maybe<&2,Nat>, +key: Nat, +rest: S.Atom, +other: S.Atom,
         known: {test == S.bit(b) : S.Value}, later: {no == S.Good{outcome(choice,key,rest,other)} : S.Value}) ->
  {S.choose(test,S.Good{S.Field{key,S.Word{v},rest}},no) ==
   S.Good{outcome(Bool.pick(Maybe<&2,Nat>,b,Some{v},choice),key,rest,other)} : S.Value}:
  +yes : S.Atom = S.Field{key,S.Word{v},rest}
  %Equal.sym(S.Value,test,S.bit(b),known) :
    {S.choose(_,S.Good{yes},no) == S.Good{outcome(Bool.pick(Maybe<&2,Nat>,b,Some{v},choice),key,rest,other)} : S.Value}
  %Equal.sym(S.Value,no,S.Good{outcome(choice,key,rest,other)},later) :
    {S.choose(S.bit(b),S.Good{yes},_) == S.Good{outcome(Bool.pick(Maybe<&2,Nat>,b,Some{v},choice),key,rest,other)} : S.Value}
  picked(b,v,choice,key,rest,other)

def exact(~run: Run(), ~known: Known(~run), cases: List<&2,Case>, +p: S.Policy, +env: G.Env, +text: List<&2,Nat>,
          +key: Nat, +rest: S.Atom, +other: S.Atom) ->
  {ladder(~run,cases,p,env,text,key,rest,other) == S.Good{outcome(choose(cases,text),key,rest,other)} : S.Value}:
  match cases:
    case Nil{}: {==}
    case Case{+v,+x,+others} <> +more:
      step(member(others,text,Q.equal(text,x)),v,either(~run,others,p,env,text,run(p,env,text,x)),
        ladder(~run,more,p,env,text,key,rest,other),choose(more,text),key,rest,other,
        any(~run,~known,others,p,env,text,run(p,env,text,x),Q.equal(text,x),known(p,env,text,x)),
        exact(~run,~known,more,p,env,text,key,rest,other))
