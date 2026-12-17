import Base
import ./Capture.bend as Capture
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LookMachine.bend as H
import ./ParserBounds.bend as E
import ./ParserMachine.bend as A
import ./PROOF.bend as User
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./StaticViews.bend as F
import ./Target.bend as Target
import ./TokenBranch.bend as B
import ./TokenCall.bend as C
import ./TokenLoop.bend as R
import ./TokenSite.bend as D
import ./Wasm.bend as W
import ./WindowMachine.bend as M
import ./TokenWindow.bend as X
import ./KeywordMachine.bend as K
import ./Token.bend as T
import ./Window.bend as V

def checkfree() -> W.Code:
  A.code(R.ParserNext{},F.At{97n,15n,2n,9n},W.End{})

def trusted() -> W.Code:
  A.code(R.ParserThird{},F.At{116n,15n,2n,7n},W.End{})

def deprecated() -> W.Code:
  A.code(R.ParserFourth{},F.At{106n,15n,2n,10n},W.End{})

def coro() -> W.Code:
  A.code(R.ParserLast{},F.At{123n,15n,2n,4n},W.End{})

def multi() -> W.Code:
  A.code(R.Parser{},F.At{91n,15n,2n,6n},
    B.either(checkfree(),B.either(trusted(),B.either(deprecated(),B.either(coro(),W.End{})))))

def direct() -> W.Code:
  D.ops([
    W.Get{23n},W.Const64{61n},W.Eq64{},W.BrIf{0n},
    W.Get{23n},W.Const64{65n},W.Eq64{},W.BrIf{0n},
    W.Get{23n},W.Const64{62n},W.Eq64{},W.BrIf{0n},
    W.Get{23n},W.Const64{64n},W.Eq64{},W.BrIf{0n},
    W.Get{23n},W.Const64{68n},W.Eq64{},W.BrIf{0n},
    W.Get{23n},W.Const64{63n},W.Ne64{},W.BrIf{1n}],W.End{})

def continuation(cmd: W.Code) -> W.Code:
  W.Block{W.Block{direct(),D.ops([W.True32{},W.Set{2n},W.Br{1n}],W.End{})},
    D.ops([W.Get{23n},W.Const64{1n},W.Eq64{}],W.If32{cmd,W.Step{W.False32{},W.End{}},B.final()})}

def head() -> W.Code:
  D.ops([W.Get{0n},W.Get{1n},W.StaticView{116n,15n,2n,7n}],
    W.Call{W.Groups{85n,2n},3n,Target.callee341(),D.ops([W.BrIf{0n},W.False32{},W.Set{2n},W.Br{1n}],W.End{})})

def code(cmd: W.Code) -> W.Code:
  D.ops([W.ReadSP{},W.Set{18n}],W.Block{W.Block{head(),H.code(H.Trusted{},continuation(cmd))},B.restore(18n)})

def body() -> {Target.code() == code(multi()) : W.Code}:
  {==}

def finish(+f: W.Flow, +m: Nat) -> S.Value:
  W.observe(W.exec(B.restore(18n),W.leave(W.exec(B.final(),W.leave(f),m)),m))

def suffix(+base: W.Locals, +ok: Bool, +answer: Bool, +m: Nat, +f: W.Flow,
           proof: B.Suffix(18n,base,S.within(ok,S.bit(answer)),W.End{},m,f)) ->
  B.Suffix(18n,base,S.within(ok,S.bit(answer)),B.final(),m,W.exec(B.final(),W.leave(f),m)):
  match ok:
    case False{}: P.exec(B.final(),W.leave(f),m,W.Trap{},P.leave(f,W.Trap{},proof))
    case True{}:
      (+ls,eq,held) = proof
      (ls,P.exec(B.final(),W.leave(f),m,F.flag(answer,ls),P.leave(f,F.flag(answer,ls),eq)),held)

def checks(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat,
            +token_base: Nat, +header: Nat, +ahead: Nat, +q0: Nat, +q1: Nat, +q2: Nat, +q3: Nat, +q4: Nat,
           +m: Nat, +ls: W.Locals, old: C.Held(18n,Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4),ls)) ->
  {finish(W.exec(multi(),R.run(ls),m),m) == L.alternatives(S.Modulo{m},data,rows,id) : S.Value}:
  +base = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4)
  +u : A.Cursor = A.From{id,end,kinds,kind,half,cursor,ahead}
  +x : C.Input = C.At{data,rows,E.offset(id,1n),record,h,token_base,header}
  +f = W.exec(multi(),R.run(ls),m)
  +a = B.hit(x,L.inline_name())
  +b = B.hit(x,L.checkfree())
  +c = B.hit(x,L.trusted())
  +d = B.hit(x,L.deprecated())
  +e = B.hit(x,L.coro())
  +last = B.either(coro(),W.End{})
  +middle = B.either(deprecated(),last)
  +third = B.either(trusted(),middle)
  +tail = B.either(checkfree(),third)
  +ok = B.valid(x)
  +two = Bool.or(a,b)
  +three = Bool.or(two,c)
  +four = Bool.or(three,d)
  +answer = Bool.or(four,e)
  %Equal.sym(S.Value,L.alternatives(S.Modulo{m},data,rows,id),S.within(ok,S.bit(answer)),
    User.words(S.Modulo{m},data,rows,id)) : {finish(f,m) == _ : S.Value}
  B.end(15n,base,ok,answer,m,W.exec(B.final(),W.leave(f),m),
    suffix(base,ok,answer,m,f,
      B.append(18n,base,ok,four,e,coro(),W.End{},m,f,
        B.append(18n,base,ok,three,d,deprecated(),last,m,f,
          B.append(18n,base,ok,two,c,trusted(),middle,m,f,
            B.append(18n,base,ok,a,b,checkfree(),third,m,f,
              A.apply(R.Parser{},x,u,p,q0,m,base,105n,[110n,108n,105n,110n,101n],
                F.At{91n,15n,2n,6n},tail,ls,{==},{==},{==},{==},old),
              +q => held => A.apply(R.ParserNext{},x,u,p,q1,m,base,99n,[104n,101n,99n,107n,102n,114n,101n,101n],
                F.At{97n,15n,2n,9n},W.End{},q,{==},{==},{==},{==},held)),
            +q => held => A.apply(R.ParserThird{},x,u,p,q3,m,base,116n,[114n,117n,115n,116n,101n,100n],
              F.At{116n,15n,2n,7n},W.End{},q,{==},{==},{==},{==},held)),
          +q => held => A.apply(R.ParserFourth{},x,u,p,q2,m,base,100n,[101n,112n,114n,101n,99n,97n,116n,101n,100n],
            F.At{106n,15n,2n,10n},W.End{},q,{==},{==},{==},{==},held)),
        +q => held => A.apply(R.ParserLast{},x,u,p,q4,m,base,99n,[111n,114n,111n],
          F.At{123n,15n,2n,4n},W.End{},q,{==},{==},{==},{==},held))))

def accept(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, ne: Bool, name: Bool, hit: S.Value) -> S.Value:
  +yes = S.bit(True{})
  S.choose(S.bit(a),yes,S.choose(S.bit(b),yes,S.choose(S.bit(c),yes,S.choose(S.bit(d),yes,S.choose(S.bit(e),yes,
    S.choose(S.bit(ne),S.choose(S.bit(name),hit,S.bit(False{})),yes))))))

def select(+v: Nat, hit: S.Value) -> S.Value:
  accept(Nat.is_eq(v,61n),Nat.is_eq(v,65n),Nat.is_eq(v,62n),Nat.is_eq(v,64n),Nat.is_eq(v,68n),
    Nat.is_ne(v,63n),Nat.is_eq(v,1n),hit)

def look(+order: Cmp, +inside: Cmp, v: Nat, hit: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(Cmp.is_ge(inside)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(inside)),select(v,hit),S.Fault{})),S.bit(False{}))

def machine(+u: A.Cursor, hit: S.Value) -> S.Value:
  +i = H.pos(H.Trusted{},u)
  look(Z.compare(i,A.end(u)),Nat.cmp(i,S.rows(A.kinds(u))),H.hit(H.Trusted{},u),hit)

def entering(u: A.Cursor, ls: W.Locals) -> W.Locals:
  H.found(H.Trusted{},u,W.SetAt{18n,W.Saved{},ls})

def expr(+cmd: W.Code, +u: A.Cursor, +ls: W.Locals, +m: Nat) -> S.Value:
  machine(u,finish(W.exec(cmd,R.run(entering(u,ls)),m),m))

def after(cmd: W.Code, ls: W.Locals, +m: Nat) -> S.Value:
  W.observe(W.exec(B.restore(18n),W.leave(W.exec(H.code(H.Trusted{},continuation(cmd)),
    R.run(W.SetAt{18n,W.Saved{},ls}),m)),m))

def initial_path(+cmd: W.Code, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat,
            +token_base: Nat, +header: Nat, +ahead: Nat, +q0: Nat, +q1: Nat, +q2: Nat, +q3: Nat, +q4: Nat, +m: Nat) ->
  {after(cmd,Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4),m) ==
   expr(cmd,A.From{id,end,kinds,kind,half,cursor,ahead},Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4),m) : S.Value}:
  {==}

def opposite(+x: Nat, +y: Nat) -> {Nat.is_ne(x,y) == Bool.not(Nat.is_eq(x,y)) : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+y: {==}
    case 1n+x 0n: {==}
    case 1n+x 1n+y: opposite(x,y)

def targets(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +name: Bool, +hit: S.Value) ->
  {accept(a,b,c,d,e,Bool.not(f),name,hit) ==
   S.choose(S.bit(User.admitted(a,b,c,d,e,f)),S.bit(True{}),E.both(S.bit(name),hit)) : S.Value}:
  match a b c d e f:
    case True{} _ _ _ _ _: {==}
    case False{} True{} _ _ _ _: {==}
    case False{} False{} True{} _ _ _: {==}
    case False{} False{} False{} True{} _ _: {==}
    case False{} False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{} False{}: {==}

def dispatch(+v: Nat, +hit: S.Value) -> {select(v,hit) == L.dispatch(S.word(v),hit) : S.Value}:
  +name = Nat.is_eq(v,1n)
  +a = Nat.is_eq(v,61n)
  +b = Nat.is_eq(v,65n)
  +c = Nat.is_eq(v,62n)
  +d = Nat.is_eq(v,64n)
  +e = Nat.is_eq(v,68n)
  +f = Nat.is_eq(v,63n)
  %Equal.sym(S.Value,L.immediate(S.word(v)),S.bit(User.immediate(v)),User.cases(v)) :
    {select(v,hit) == S.choose(_,S.bit(True{}),E.both(S.bit(name),hit)) : S.Value}
  %Equal.sym(Bool,Nat.is_ne(v,63n),Bool.not(f),opposite(v,63n)) :
    {accept(a,b,c,d,e,_,name,hit) ==
     S.choose(S.bit(User.immediate(v)),S.bit(True{}),E.both(S.bit(name),hit)) : S.Value}
  targets(a,b,c,d,e,f,name,hit)

def branches(+hi: Cmp, +inside: Cmp, +v: Nat, +hit: S.Value) ->
  {look(hi,inside,v,hit) ==
   L.dispatch(S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.within(Cmp.is_lt(inside),S.word(v))),hit) : S.Value}:
  match hi inside:
    case LT{} LT{}: dispatch(v,hit)
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def continue(+cmd: W.Code, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat,
            +token_base: Nat, +header: Nat, +ahead: Nat, +q0: Nat, +q1: Nat, +q2: Nat, +q3: Nat, +q4: Nat, +m: Nat,
             step: {finish(W.exec(cmd,R.run(entering(A.From{id,end,kinds,kind,half,cursor,ahead},
               Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4))),m),m) ==
               L.alternatives(S.Modulo{m},data,rows,id) : S.Value}) ->
  {K.at(code(cmd),K.flag(True{}),W.SetAt{18n,W.Saved{},Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4)},m) ==
   L.dispatch(E.look(S.Modulo{m},id,end,kinds,1n),L.alternatives(S.Modulo{m},data,rows,id)) : S.Value}:
  +base = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4)
  +u : A.Cursor = A.From{id,end,kinds,kind,half,cursor,ahead}
  +ls = entering(u,base)
  +hit = L.alternatives(S.Modulo{m},data,rows,id)
  +goal = L.dispatch(E.look(S.Modulo{m},id,end,kinds,1n),hit)
  +i = H.pos(H.Trusted{},u)
  %Equal.sym(S.Value,after(cmd,base,m),expr(cmd,u,base,m),initial_path(cmd,data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4,m)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,finish(W.exec(cmd,R.run(ls),m),m),hit,step) :
    {machine(u,_) == goal : S.Value}
  branches(Z.compare(i,end),Nat.cmp(i,S.rows(kinds)),H.hit(H.Trusted{},u),hit)

# Keep the five checks abstract when composing with the result of
# parse_word. Only the instruction binding uses the concrete suffix.
def prefix(+cmd: W.Code, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat,
            +token_base: Nat, +header: Nat, +ahead: Nat, +q0: Nat, +q1: Nat, +q2: Nat, +q3: Nat, +q4: Nat, +m: Nat,
           step: {finish(W.exec(cmd,R.run(entering(A.From{id,end,kinds,kind,half,cursor,ahead},
               Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4))),m),m) ==
               L.alternatives(S.Modulo{m},data,rows,id) : S.Value}) ->
  {W.run(code(cmd),Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4),m) ==
   L.expression(S.Modulo{m},data,rows,id,end,kinds,kind,half) : S.Value}:
  +ys = L.trusted()
  +args = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4)
  +ls : W.Locals = W.SetAt{18n,W.Saved{},args}
  +base = W.shared(args)
  +f = K.run(K.frame(data,rows,id,end,kinds,kind,half,ys,q3,record,cursor,p,h,token_base,header,ahead,base),m)
  +proof = K.word(data,rows,id,end,kinds,kind,half,ys,q3,record,cursor,p,h,token_base,header,ahead,base,m)
  +value = L.check(kind,half,X.same(data,rows,id,ys))
  +next = L.dispatch(E.look(S.Modulo{m},id,end,kinds,1n),L.alternatives(S.Modulo{m},data,rows,id))
  %proof : {W.run(code(cmd),args,m) == L.test(_,next) : S.Value}
  K.apply(code(cmd),f,ls,m,next,{==},continue(cmd,data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4,m,step),{==},
    %Equal.sym(S.Value,K.classify(f),value,proof) : K.Known(_)
    K.known(kind,half,T.valid(data,rows,id),V.same(X.selected(data,rows,id),V.whole(ys))))

def Target.execution(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4,m):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +record = record
  +cursor = cursor
  +p = p
  +h = h
  +token_base = token_base
  +header = header
  +ahead = ahead
  +q0 = q0
  +q1 = q1
  +q2 = q2
  +q3 = q3
  +q4 = q4
  +m = m
  +u : A.Cursor = A.From{id,end,kinds,kind,half,cursor,ahead}
  +args = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4)
  +goal = L.expression(S.Modulo{m},data,rows,id,end,kinds,kind,half)
  +actual = G.eval(Capture.tree(),Capture.inputs(data,rows,id,end,kinds,kind,half),S.Modulo{m})
  %Equal.sym(S.Value,actual,goal,User.source(S.Modulo{m},data,rows,id,end,kinds,kind,half)) :
    {W.run(Target.code(),args,m) == _ : S.Value}
  %Equal.sym(W.Code,Target.code(),code(multi()),body()) :
    {W.run(_,args,m) == goal : S.Value}
  prefix(multi(),data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4,m,checks(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q0,q1,q2,q3,q4,m,entering(u,args),{==}))
