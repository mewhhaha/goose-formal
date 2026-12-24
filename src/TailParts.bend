import Base
import ./BINDINGS.bend as N
import ./Contracts.bend as K
import ./Goose.bend as G
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./TailSource.bend as T

# The nested calls of cc_relative_tail_struct, as its capture has them.
def get() -> G.Expr:
  G.Call{N.tail_call1(), G.Let{N.tail2(), G.Name{N.tail0()}, G.Let{N.tail3(), G.Name{N.tail1()}, G.Let{N.tail4(), G.Integer{24n}, N.tail_code1()}}}}

def root() -> G.Expr:
  G.Call{N.tail_call2(), G.Let{N.tail8(), G.Name{N.tail0()}, G.Let{N.tail9(), G.Name{N.tail1()}, N.tail_code2()}}}

def size() -> G.Expr:
  G.Call{N.tail_call3(), G.Let{N.tail11(), G.Name{N.tail0()}, G.Let{N.tail12(), G.Name{N.tail1()}, N.tail_code3()}}}

def run() -> G.Expr:
  G.Call{N.tail_call6(), G.Let{N.tail31(), G.Name{N.tail0()}, G.Let{N.tail32(), G.Name{N.tail30()}, N.tail_code6()}}}

def self() -> G.Expr:
  G.Call{N.tail_call0(), G.Let{N.tail0(), G.Name{N.tail0()}, G.Let{N.tail1(), G.Name{N.tail30()}, G.Recur{}}}}

def scan() -> G.Expr:
  G.Let{N.tail108(), G.Boolean{False{}}, G.Let{N.tail109(), G.Share{N.tail_loop()}, G.Pair{G.If{G.First{G.Name{N.tail109()}}, G.Boolean{False{}}, G.Name{N.tail52()}}, G.Second{G.Name{N.tail109()}}}}}

def first() -> G.Expr:
  G.Call{N.tail_call14(), G.Let{N.tail111(), G.Name{N.tail0()}, G.Let{N.tail112(), G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail30()}, G.Integer{1n}}}, G.Let{N.tail113(), G.Boolean{True{}}, N.tail_code14()}}}}

def second() -> G.Expr:
  G.Call{N.tail_call14(), G.Let{N.tail111(), G.Name{N.tail0()}, G.Let{N.tail112(), G.Name{N.tail1()}, G.Let{N.tail113(), G.Boolean{True{}}, N.tail_code14()}}}}

def fixed() -> G.Expr:
  G.Call{N.tail_call8(), G.Let{N.tail55(), G.Name{N.tail0()}, G.Let{N.tail56(), G.Widen32{G.Column{G.Member{N.tail0(), 4n}, G.Pair{G.Name{N.tail54()}, G.Integer{10n}}}}, N.tail_code8()}}}

def width() -> G.Expr:
  G.Call{N.tail_call10(), G.Let{N.tail74(), G.Name{N.tail0()}, G.Let{N.tail75(), G.Widen32{G.Column{G.Member{N.tail0(), 4n}, G.Pair{G.Name{N.tail54()}, G.Integer{10n}}}}, N.tail_code10()}}}

def save() -> G.Expr:
  G.Call{N.tail_call9(), G.Let{N.tail68(), G.Name{N.tail0()}, G.Let{N.tail69(), G.Name{N.tail1()}, G.Let{N.tail70(), G.Integer{24n}, G.Let{N.tail71(), G.Name{N.tail6()}, N.tail_code9()}}}}}

def enforced(check: Bool,+e: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,check,K.enforce(e,Q.rules()),e)

# One nested call inside a level of the outer recursion. Both budgets
# come from the tables that the outermost call received.
def part(+check: Bool,+depth: Nat,+links: Nat,+child: G.Expr,+e: G.Expr) -> G.Expr:
  G.plug(G.resolve(enforced(check,e),depth,links),links,child)

def level(+check: Bool,+depth: Nat,+links: Nat,+child: G.Expr) ->
  {part(check,depth,links,child,N.tail_region(N.tail_loop())) ==
   T.body(part(check,depth,links,child,get()),part(check,depth,links,child,root()),part(check,depth,links,child,size()),
     part(check,depth,links,child,run()),part(check,depth,links,child,self()),part(check,depth,links,child,scan()),
     part(check,depth,links,child,first()),part(check,depth,links,child,second()),part(check,depth,links,child,save())) : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}
