import Base
import ./Semantics.bend as S
import ./Goose.bend as G

# Each inner list is the suffix of one call. The entry may be empty
# for a conversion that emits no instructions in one address mode.
def cat(xs: List<&2,Nat>,ys: List<&2,Nat>) -> List<&2,Nat>:
  match xs:
    case Nil{}: ys
    case b <> bs: b <> cat(bs,ys)

def flatten(parts: List<&2,List<&2,Nat>>) -> List<&2,Nat>:
  match parts:
    case Nil{}: Nil{}
    case a <> rest: cat(a,flatten(rest))

# Continue with the actual updated value for both ordinary bindings
# and reference refreshes. Neither form can continue after a fault.
def done(+flag: Bool, +v: S.Atom, after: @+v:S.Value -> S.Value, +out: S.Value,
        ok: {after(S.Good{v}) == out : S.Value}) ->
  {S.stage(flag,S.Good{v},after) == out : S.Value}:
  match flag:
    case True{}: ok
    case False{}: ok

def run(+slot: Nat,+call: G.Expr,+rest: G.Expr,+env: G.Env,+v: S.Atom,+out: S.Value,
        value: {G.execute(call,env,S.Exact{}) == S.Good{v} : S.Value},
        next: {G.execute(rest,G.Bind{slot,S.Good{v},env},S.Exact{}) == out : S.Value}) ->
  {G.execute(G.Let{slot,call,rest},env,S.Exact{}) == out : S.Value}:
  %Equal.sym(S.Value,G.execute(call,env,S.Exact{}),S.Good{v},value) :
    {S.stage(G.replaces(slot,call),_,+z => G.execute(rest,G.Bind{slot,z,env},S.Exact{})) == out : S.Value}
  done(G.replaces(slot,call),v,+z => G.execute(rest,G.Bind{slot,z,env},S.Exact{}),out,next)

# A fixed unrolling bound is independent of the sizing environment.
# Prove this once for each tail, so expansion does not repeatedly scan
# all later calls. The execution environment still records every write.
def static_part(+slot: Nat,+e: G.Expr,+call: G.Expr,+rest: G.Expr,
                form: {e == G.Let{slot,call,rest} : G.Expr},
                first: {G.needs_expansion(call,False{}) == False{} : Bool},
                tail: {G.needs_expansion(rest,False{}) == False{} : Bool}) ->
  {G.needs_expansion(e,False{}) == False{} : Bool}:
  %Equal.sym(G.Expr,e,G.Let{slot,call,rest},form) : {G.needs_expansion(_,False{}) == False{} : Bool}
  %Equal.sym(Bool,G.needs_expansion(call,False{}),False{},first) :
    {Bool.or(_,G.needs_expansion(rest,False{})) == False{} : Bool}
  tail

# Check a single expanded call or setup value and connect its result to the next
# evaluation, with the old environment under the fresh binding.
def advance(+slot: Nat,+e: G.Expr,+call: G.Expr,+rest: G.Expr,+base: G.Env,+env: G.Env,
            +v: S.Atom,+after: G.Env,+answer: S.Value,
            form: {e == G.Let{slot,call,rest} : G.Expr},
            binding: {after == G.Bind{slot,S.Good{v},env} : G.Env},
            fixed: {G.needs_expansion(rest,False{}) == False{} : Bool},
            value: {G.execute(G.expand(call,base),env,S.Exact{}) == S.Good{v} : S.Value},
            tail: {G.execute(G.expand(rest,base),after,S.Exact{}) == answer : S.Value}) ->
  {G.execute(G.expand(e,base),env,S.Exact{}) == answer : S.Value}:
  %Equal.sym(G.Expr,e,G.Let{slot,call,rest},form) :
    {G.execute(G.expand(_,base),env,S.Exact{}) == answer : S.Value}
  +head = G.expand(call,base)
  %Equal.sym(Bool,G.needs_expansion(rest,False{}),False{},fixed) :
    {G.execute(G.Let{slot,head,Bool.pick(G.Expr,_,
         G.expand(rest,G.extend_scope(slot,head,base)),G.expand(rest,base))},env,S.Exact{}) == answer : S.Value}
  run(slot,head,G.expand(rest,base),env,v,answer,value,
    %binding : {G.execute(G.expand(rest,base),_,S.Exact{}) == answer : S.Value}
    tail)

def start(+t: G.Expr,+env: G.Env,+rest: G.Expr,+answer: S.Value,
          shape: {t == G.Block{rest} : G.Expr},
          expand: {G.needs_expansion(rest,True{}) == True{} : Bool},
          result: {G.execute(G.expand(rest,env),env,S.Exact{}) == answer : S.Value}) ->
  {G.eval(t,env,S.Exact{}) == answer : S.Value}:
  %Equal.sym(G.Expr,t,G.Block{rest},shape) : {G.eval(_,env,S.Exact{}) == answer : S.Value}
  %Equal.sym(Bool,G.needs_expansion(rest,True{}),True{},expand) :
    {G.execute(Bool.pick(G.Expr,_,G.expand(G.Block{rest},env),G.Block{rest}),env,S.Exact{}) == answer : S.Value}
  result
