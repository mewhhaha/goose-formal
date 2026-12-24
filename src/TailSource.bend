import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailValue.bend as V

def body(+get: G.Expr, +root: G.Expr, +size: G.Expr, +run: G.Expr, +child: G.Expr, +scan: G.Expr, +first: G.Expr, +second: G.Expr, +save: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{N.tail1()}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{N.tail1()}, G.Length{G.Member{N.tail0(), 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{N.tail0()}}}},
    G.Let{N.tail5(), get,
    G.If{G.Binary{S.Ne{}, G.Name{N.tail5()}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{N.tail5()}, G.Integer{2n}}, G.Name{N.tail0()}}}},
    G.Let{N.tail6(), G.Boolean{False{}},
    G.Let{N.tail7(), G.Let{N.tail7(), G.Name{N.tail1()}, G.Second{G.Pair{G.Index{G.Member{N.tail0(), 5n}, G.Name{N.tail7()}}, G.Name{N.tail7()}}}},
    G.Let{N.tail131(), G.Share{G.Let{N.tail29(), G.Share{G.If{G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail7()}, G.Integer{0n}}}, G.Constant{N.tail_mark0(), 8n}}, G.Not{root}}, G.Binary{S.SignedGe{}, G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail7()}, G.Integer{3n}}}, G.Integer{0n}}}, G.Binary{S.SignedGe{}, G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail7()}, G.Integer{16n}}}, G.Integer{0n}}}, G.Let{N.tail28(), G.Share{size}, G.Let{N.tail0(), G.Second{G.Name{N.tail28()}}, G.Pair{G.Binary{S.Eq{}, G.First{G.Name{N.tail28()}}, G.Integer{2n}}, G.Name{N.tail0()}}}}, G.Pair{G.Boolean{False{}}, G.Name{N.tail0()}}}}, G.Let{N.tail0(), G.Second{G.Name{N.tail29()}}, G.If{G.First{G.Name{N.tail29()}}, G.Block{G.Let{N.tail30(), G.Widen32{G.Column{G.Member{N.tail0(), 4n}, G.Pair{G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail7()}, G.Integer{16n}}}, G.Integer{10n}}}},
    G.Let{N.tail48(), G.Share{G.If{G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.SignedGe{}, G.Name{N.tail30()}, G.Integer{0n}}, G.Binary{S.Eq{}, G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail30()}, G.Integer{0n}}}, G.Constant{N.tail_mark5(), 5n}}}, G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail30()}, G.Integer{9n}}}, G.Constant{N.tail_mark12(), 3n}}, G.Binary{S.Eq{}, G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail30()}, G.Integer{9n}}}, G.Constant{N.tail_mark13(), 4n}}}}, G.Let{N.tail47(), G.Share{run}, G.Let{N.tail0(), G.Second{G.Name{N.tail47()}}, G.Pair{G.Not{G.First{G.Name{N.tail47()}}}, G.Name{N.tail0()}}}}, G.Pair{G.Boolean{False{}}, G.Name{N.tail0()}}}},
    G.Let{N.tail0(), G.Second{G.Name{N.tail48()}},
    G.Let{N.tail49(), G.First{G.Name{N.tail48()}},
    G.Let{N.tail50(), G.Share{G.If{G.Not{G.Name{N.tail49()}}, child, G.Pair{G.Boolean{False{}}, G.Name{N.tail0()}}}},
    G.Let{N.tail0(), G.Second{G.Name{N.tail50()}},
    G.Let{N.tail51(), G.First{G.Name{N.tail50()}},
    G.Let{N.tail130(), G.Share{G.If{G.Binary{S.Or{}, G.Name{N.tail49()}, G.Name{N.tail51()}}, G.Block{G.Let{N.tail52(), G.Boolean{True{}},
    G.Let{N.tail53(), G.Column{G.Member{N.tail0(), 4n}, G.Pair{G.Column{G.Member{N.tail0(), 5n}, G.Pair{G.Name{N.tail7()}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{N.tail110(), G.Share{scan},
    G.Let{N.tail0(), G.Second{G.Name{N.tail110()}},
    G.Let{N.tail52(), G.First{G.Name{N.tail110()}},
    G.Let{N.tail129(), G.Share{G.If{G.Name{N.tail52()}, G.Block{G.Let{N.tail125(), G.Share{G.If{G.Name{N.tail51()}, G.Pair{G.Boolean{True{}}, G.Name{N.tail0()}}, G.If{G.Name{N.tail49()}, first, G.Pair{G.Boolean{False{}}, G.Name{N.tail0()}}}}},
    G.Let{N.tail0(), G.Second{G.Name{N.tail125()}},
    G.Let{N.tail126(), G.First{G.Name{N.tail125()}},
    G.Let{N.tail128(), G.Share{G.Let{N.tail127(), G.Share{second}, G.Let{N.tail0(), G.Second{G.Name{N.tail127()}}, G.If{G.First{G.Name{N.tail127()}}, G.Pair{G.Boolean{True{}}, G.Name{N.tail0()}}, G.Pair{G.Name{N.tail126()}, G.Name{N.tail0()}}}}}},
    G.Let{N.tail0(), G.Second{G.Name{N.tail128()}},
    G.Let{N.tail6(), G.First{G.Name{N.tail128()}},
    G.Pair{G.Name{N.tail6()}, G.Name{N.tail0()}}}}}}}}}, G.Pair{G.Name{N.tail6()}, G.Name{N.tail0()}}}},
    G.Let{N.tail0(), G.Second{G.Name{N.tail129()}},
    G.Let{N.tail6(), G.First{G.Name{N.tail129()}},
    G.Pair{G.Name{N.tail6()}, G.Name{N.tail0()}}}}}}}}}}}, G.Pair{G.Name{N.tail6()}, G.Name{N.tail0()}}}},
    G.Let{N.tail0(), G.Second{G.Name{N.tail130()}},
    G.Let{N.tail6(), G.First{G.Name{N.tail130()}},
    G.Pair{G.Name{N.tail6()}, G.Name{N.tail0()}}}}}}}}}}}}}, G.Pair{G.Name{N.tail6()}, G.Name{N.tail0()}}}}}},
    G.Let{N.tail0(), G.Second{G.Name{N.tail131()}},
    G.Let{N.tail6(), G.First{G.Name{N.tail131()}},
    G.Let{N.tail0(), save,
    G.Return{G.Pair{G.Name{N.tail6()}, G.Name{N.tail0()}}}}}}}}}}}}

def value(+p: S.Policy,+early: Bool,+late: Bool,+get: G.Expr, +root: G.Expr, +size: G.Expr, +run: G.Expr, +child: G.Expr, +scan: G.Expr, +first: G.Expr, +second: G.Expr, +save: G.Expr,
          +env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  V.staged(early,late,+e => +_ => +_ => G.execute(get,e,p),+e => +_ => +_ => G.execute(root,e,p),+e => +_ => +_ => G.execute(size,e,p),
    +e => +_ => +_ => G.execute(run,e,p),+e => +_ => +_ => G.execute(child,e,p),+e => +_ => +_ => +_ => G.execute(scan,e,p),
    +e => +_ => +_ => G.execute(first,e,p),+e => +_ => +_ => G.execute(second,e,p),+e => +_ => +_ => +_ => G.execute(save,e,p),env,r,i)

def input(+a: S.Atom,+b: S.Atom,+outer: G.Env) -> G.Env:
  G.Bind{N.tail1(),S.Good{b},G.Bind{N.tail0(),S.Good{a},outer}}

# The source text and the shared steps, with every nested query opaque.
def unfold(+p: S.Policy,+get: G.Expr, +root: G.Expr, +size: G.Expr, +run: G.Expr, +child: G.Expr, +scan: G.Expr, +first: G.Expr, +second: G.Expr, +save: G.Expr,+a: S.Atom,+b: S.Atom,+outer: G.Env) ->
  {G.execute(body(get,root,size,run,child,scan,first,second,save),input(a,b,outer),p) ==
   value(p,G.replaces(N.tail5(),get),G.replaces(N.tail0(),save),get,root,size,run,child,scan,first,second,save,input(a,b,outer),S.Good{a},S.Good{b}) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}
