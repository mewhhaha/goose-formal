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

def last() -> H.Follow:
  H.Then{W.Get{13n},D.ops([W.Tee{11n},W.Const64{36n},W.Ne64{}],
    W.If32{D.line([W.Get{11n},W.Const64{13n},W.Ne64{}]),D.line([W.False32{}]),B.final()})}

def after() -> W.Code:
  H.code(H.After{},H.rest(last()))

def reject() -> W.Code:
  D.line([W.Eqz32{},W.BrIf{0n},W.False32{},W.Set{2n},W.Br{1n}])

def token() -> W.Code:
  A.code(R.Assert{},F.At{105n,67n,2n,6n},D.line([W.Eqz32{}]))

def next() -> W.Code:
  H.code(H.Next{},D.line([W.Get{12n},W.Const64{1n},W.Ne64{}]))

def byte(offset: Nat, tail: W.Code) -> W.Code:
  W.Step{W.Get{7n},D.resolve(W.Small32{86n},D.ops([W.Small32{offset},W.Add32{}],
    D.resolve(W.True32{},D.resolve(W.True32{},W.Step{W.Load8{},tail}))))}

def initial(word: W.Code) -> W.Code:
  half = byte(37n,D.line([W.Eqz32{},W.BrIf{0n},W.Const64{40n},W.Set{11n},W.Br{1n}]))
  kind = byte(32n,D.line([W.Extend32{},W.Set{11n},W.Br{0n}]))
  test = D.ops([W.Get{11n},W.Const64{69n},W.Ne64{}],B.either(next(),B.either(word,reject())))
  D.ops([W.Get{1n},W.Set{7n}],W.Block{W.Block{half,kind},test})

def code(word: W.Code) -> W.Code:
  D.ops([W.ReadSP{},W.Set{6n}],W.Block{W.Block{initial(word),after()},B.restore(6n)})

def body() -> {Target.code() == code(token()) : W.Code}:
  {==}

def observe(f: W.Flow, m: Nat) -> S.Value:
  W.observe(W.exec(B.restore(6n),W.leave(f),m))

def seen(+f: W.Flow, +g: W.Flow, +m: Nat, ok: {P.path(f) == g : W.Flow}) ->
  {observe(f,m) == observe(g,m) : S.Value}:
  +tail = B.restore(6n)
  +end = W.exec(tail,W.leave(g),m)
  %Equal.sym(S.Value,W.observe(end),W.observe(P.path(end)),P.observe(end)) : {observe(f,m) == _ : S.Value}
  P.result(W.exec(tail,W.leave(f),m),P.path(end),
    %Equal.sym(W.Flow,P.path(end),P.path(W.exec(tail,P.path(W.leave(g)),m)),P.through(tail,W.leave(g),m)) : {P.path(W.exec(tail,W.leave(f),m)) == _ : W.Flow}
    P.exec(tail,W.leave(f),m,P.path(W.leave(g)),P.leave(f,g,ok)))

def jump(ls: W.Locals, b: Bool) -> W.Flow:
  W.Jump{0n,W.SetAt{2n,W.Flag{b},ls},W.Plain{W.Saved{}}}

def return_bit(+ls: W.Locals, +b: Bool, +m: Nat, sp: {W.get(ls,6n) == W.Saved{} : W.Slot}) ->
  {observe(jump(ls,b),m) == S.bit(b) : S.Value}:
  %Equal.sym(W.Flow,W.exec(B.restore(6n),R.run(W.SetAt{2n,W.Flag{b},ls}),m),
    F.flag(b,W.SetAt{2n,W.Flag{b},ls}),B.saved(ls,m,b,3n,sp)) : {W.observe(_) == S.bit(b) : S.Value}
  {==}

def compared(+ls: W.Locals, +ne: Bool, +other: Bool, +m: Nat,
             sp: {W.get(ls,6n) == W.Saved{} : W.Slot}) ->
  {observe(Bool.pick(W.Flow,ne,jump(ls,other),jump(ls,False{})),m) ==
   E.both(S.bit(ne),S.bit(other)) : S.Value}:
  match ne:
    case True{}: return_bit(ls,other,m,sp)
    case False{}: return_bit(ls,False{},m,sp)

def final(+ls: W.Locals, +v: Nat, +m: Nat, sp: {W.get(ls,6n) == W.Saved{} : W.Slot}) ->
  {observe(P.path(W.exec(H.rest(last()),R.run(W.SetAt{13n,W.Long{v},ls}),m)),m) ==
   L.after(S.word(v)) : S.Value}:
  +regs : W.Locals = W.SetAt{11n,W.Long{v},W.SetAt{13n,W.Long{v},ls}}
  compared(regs,Nat.is_ne(v,36n),Nat.is_ne(v,13n),m,sp)

def paths(+hi: Cmp, +inside: Cmp, +v: Nat, +yes: W.Flow, +no: W.Flow, +m: Nat,
          hit: {observe(yes,m) == L.after(S.word(v)) : S.Value},
          missing: {observe(no,m) == L.after(S.word(0n)) : S.Value}) ->
  {observe(H.branch(hi,H.inside(inside,yes),no),m) ==
   L.after(S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.within(Cmp.is_lt(inside),S.word(v)))) : S.Value}:
  match hi inside:
    case LT{} LT{}: hit
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: missing
    case GT{} _: missing

def ending(+u: A.Cursor, +ls: W.Locals, +m: Nat, +sp: {W.get(ls,6n) == W.Saved{} : W.Slot}) ->
  {observe(H.result(H.After{},u,H.rest(last()),ls,m),m) ==
   L.after(E.look(S.Modulo{m},A.pos(u),A.end(u),A.kinds(u),2n)) : S.Value}:
  +r : H.Site = H.After{}
  +i = H.pos(r,u)
  +v = H.hit(r,u)
  +yes = P.path(W.exec(H.rest(last()),R.run(H.found(r,u,ls)),m))
  +no = P.path(W.exec(H.rest(last()),R.run(H.absent(r,u,ls)),m))
  paths(Z.compare(i,A.end(u)),Nat.cmp(i,S.rows(A.kinds(u))),v,yes,no,m,
    final(H.at(r,u,ls),v,m,sp),final(H.captured(r,u,ls),0n,m,sp))

def read(+u: A.Cursor, +x: C.Input, +c: M.Context, +ls: W.Locals, +m: Nat,
         program: {W.get(M.saved(c),0n) == C.program(x,c) : W.Slot},
         cursor: {W.get(M.saved(c),1n) == A.slot(u) : W.Slot}, +held: {C.preserved(6n,ls) == C.expected(M.saved(c)) : W.Locals}) ->
  {observe(W.exec(after(),R.run(ls),m),m) ==
   L.after(E.look(S.Modulo{m},A.pos(u),A.end(u),A.kinds(u),2n)) : S.Value}:
  +base = M.saved(c)
  +result = H.result(H.After{},u,H.rest(last()),ls,m)
  +out = L.after(E.look(S.Modulo{m},A.pos(u),A.end(u),A.kinds(u),2n))
  %Equal.sym(S.Value,observe(W.exec(after(),R.run(ls),m),m),observe(result,m),
    seen(W.exec(after(),R.run(ls),m),result,m,
      H.args(H.After{},u,last(),ls,m,x,c,B.parameter(6n,base,ls,0n,C.program(x,c),held,program),
        B.parameter(6n,base,ls,1n,A.slot(u),held,cursor)))) : {_ == out : S.Value}
  ending(u,ls,m,B.same(6n,base,ls,2n,held))

def continue(f: W.Flow, +m: Nat) -> W.Flow:
  W.exec(after(),W.leave(W.exec(reject(),W.leave(f),m)),m)

def known(+f: W.Flow, +g: W.Flow, +m: Nat, ok: {P.path(f) == g : W.Flow}) ->
  {observe(continue(f,m),m) == observe(continue(g,m),m) : S.Value}:
  +a = W.leave(f)
  +b = W.leave(g)
  +left = W.leave(W.exec(reject(),a,m))
  +right = W.leave(W.exec(reject(),b,m))
  +flow = W.exec(after(),right,m)
  +mid = P.path(W.leave(W.exec(reject(),P.path(b),m)))
  +eq = C.follow(R.Flat{R.Assert{}},reject(),a,m,P.path(b),P.leave(f,g,ok))
  +out = W.exec(after(),left,m)
  %Equal.sym(S.Value,observe(out,m),observe(P.path(flow),m),
    seen(out,P.path(flow),m,
      %Equal.sym(W.Flow,P.path(flow),P.path(W.exec(after(),P.path(right),m)),P.through(after(),right,m)) :
        {P.path(out) == _ : W.Flow}
      P.exec(after(),left,m,P.path(right),
        %Equal.sym(W.Flow,P.path(right),mid,C.follow(R.Flat{R.Assert{}},reject(),b,m,P.path(b),{==})) :
          {P.path(left) == _ : W.Flow}
        eq))) : {_ == observe(flow,m) : S.Value}
  Equal.sym(S.Value,observe(flow,m),observe(P.path(flow),m),seen(flow,P.path(flow),m,{==}))

def decide(+u: A.Cursor, +x: C.Input, +c: M.Context, +ls: W.Locals, +m: Nat, +same: Bool,
           program: {W.get(M.saved(c),0n) == C.program(x,c) : W.Slot},
           cursor: {W.get(M.saved(c),1n) == A.slot(u) : W.Slot}, held: C.Held(6n,M.saved(c),ls)) ->
  {observe(continue(F.flag(Bool.not(same),ls),m),m) ==
   S.choose(S.invert(S.bit(same)),S.bit(False{}),
     L.after(E.look(S.Modulo{m},A.pos(u),A.end(u),A.kinds(u),2n))) : S.Value}:
  match same:
    case True{}: read(u,x,c,ls,m,program,cursor,held)
    case False{}: return_bit(ls,False{},m,B.same(6n,M.saved(c),ls,2n,held))

def accepted(+u: A.Cursor, +x: C.Input, +c: M.Context, +m: Nat, +same: Bool, +f: W.Flow,
             program: {W.get(M.saved(c),0n) == C.program(x,c) : W.Slot},
             cursor: {W.get(M.saved(c),1n) == A.slot(u) : W.Slot},
             proof: B.Suffix(6n,M.saved(c),S.bit(same),D.line([W.Eqz32{}]),m,f)) ->
  {observe(continue(f,m),m) ==
   S.choose(S.invert(S.bit(same)),S.bit(False{}),
     L.after(E.look(S.Modulo{m},A.pos(u),A.end(u),A.kinds(u),2n))) : S.Value}:
  (+ls,eq,held) = proof
  +g = F.flag(Bool.not(same),ls)
  +last = E.look(S.Modulo{m},A.pos(u),A.end(u),A.kinds(u),2n)
  %Equal.sym(S.Value,observe(continue(f,m),m),observe(continue(g,m),m),known(f,g,m,eq)) :
    {_ == S.choose(S.invert(S.bit(same)),S.bit(False{}),L.after(last)) : S.Value}
  decide(u,x,c,ls,m,same,program,cursor,held)

def word(+u: A.Cursor, +x: C.Input, +c: M.Context, +m: Nat, +ok: Bool, +same: Bool, +f: W.Flow,
         program: {W.get(M.saved(c),0n) == C.program(x,c) : W.Slot},
         cursor: {W.get(M.saved(c),1n) == A.slot(u) : W.Slot},
         proof: B.Suffix(6n,M.saved(c),S.within(ok,S.bit(same)),D.line([W.Eqz32{}]),m,f)) ->
  {observe(continue(f,m),m) ==
   S.choose(S.invert(S.within(ok,S.bit(same))),S.bit(False{}),
     L.after(E.look(S.Modulo{m},A.pos(u),A.end(u),A.kinds(u),2n))) : S.Value}:
  match ok:
    case True{}: accepted(u,x,c,m,same,f,program,cursor,proof)
    case False{}: known(f,W.Trap{},m,proof)

def cursor(+u: A.Cursor, ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{A.kind(u)},W.SetAt{7n,A.slot(u),W.SetAt{6n,W.Saved{},ls}}}

def entering(+u: A.Cursor, ls: W.Locals) -> W.Locals:
  H.found(H.Next{},u,cursor(u,ls))

def look(+order: Cmp, +inside: Cmp, +v: Nat, hit: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(Cmp.is_ge(inside)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(inside)),S.choose(S.bit(Nat.is_ne(v,1n)),S.bit(False{}),hit),S.Fault{})),
    S.bit(False{}))

def machine(+u: A.Cursor, hit: S.Value) -> S.Value:
  +i = H.pos(H.Next{},u)
  S.choose(S.bit(Bool.not(A.half(u))),
    S.choose(S.bit(Nat.is_ne(A.kind(u),69n)),S.bit(False{}),
      look(Z.compare(i,A.end(u)),Nat.cmp(i,S.rows(A.kinds(u))),H.hit(H.Next{},u),hit)),S.bit(False{}))

def expr(+cmd: W.Code, +u: A.Cursor, +ls: W.Locals, +m: Nat) -> S.Value:
  machine(u,observe(continue(W.exec(cmd,R.run(entering(u,ls)),m),m),m))

def initial_path(+cmd: W.Code, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat,
            +token_base: Nat, +header: Nat, +ahead: Nat, +q: Nat, +m: Nat) ->
  {W.run(code(cmd),Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q),m) ==
   expr(cmd,A.From{id,end,kinds,kind,half,cursor,ahead},Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q),m) : S.Value}:
  {==}

def accept(text: S.Value, last: S.Value) -> S.Value:
  S.choose(S.invert(text),S.bit(False{}),L.after(last))

def suffix(b: Bool, text: S.Value, last: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},S.bit(b),S.invert(text)),S.bit(False{}),L.after(last))

def choose(+b: Bool, +text: S.Value, +last: S.Value) ->
  {S.choose(S.bit(b),S.bit(False{}),accept(text,last)) == suffix(b,text,last) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rest(+wrong: Bool, +next: S.Value, text: S.Value, last: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.bit(wrong),L.different(next,1n)),S.invert(text)),
    S.bit(False{}),L.after(last))

def branches(+wrong: Bool, +hi: Cmp, +inside: Cmp, +v: Nat, +text: S.Value, +last: S.Value) ->
  {S.choose(S.bit(wrong),S.bit(False{}),look(hi,inside,v,accept(text,last))) ==
   rest(wrong,S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.within(Cmp.is_lt(inside),S.word(v))),text,last) : S.Value}:
  match wrong hi inside:
    case True{} _ _: {==}
    case False{} LT{} LT{}: choose(Nat.is_ne(v,1n),text,last)
    case False{} LT{} EQ{}: {==}
    case False{} LT{} GT{}: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} _: {==}

def correct(+u: A.Cursor, +text: S.Value, +last: S.Value, +half: Bool) ->
  {S.choose(S.bit(Bool.not(half)),S.choose(S.bit(Nat.is_ne(A.kind(u),69n)),S.bit(False{}),
    look(Z.compare(H.pos(H.Next{},u),A.end(u)),Nat.cmp(H.pos(H.Next{},u),S.rows(A.kinds(u))),
      H.hit(H.Next{},u),accept(text,last))),S.bit(False{})) ==
   L.test(L.current(A.kind(u),half),E.look(S.Modulo{0n},A.pos(u),A.end(u),A.kinds(u),1n),text,last) : S.Value}:
  match half:
    case True{}: {==}
    case False{}:
      +i = H.pos(H.Next{},u)
      branches(Nat.is_ne(A.kind(u),69n),Z.compare(i,A.end(u)),Nat.cmp(i,S.rows(A.kinds(u))),
        H.hit(H.Next{},u),text,last)

def body_value(+u: A.Cursor, +x: C.Input, +p: Nat, +q: Nat, +m: Nat, +base: W.Locals, +ls: W.Locals,
               +program: {W.get(base,0n) == C.program(x,M.State{p,q,m,base}) : W.Slot},
               +record: {W.get(base,1n) == A.slot(u) : W.Slot}, id: {C.id(x) == E.offset(A.pos(u),1n) : Nat},
               image: {F.read(F.At{105n,67n,2n,6n},W.shared(base)) == W.Packed{q,6n,L.keyword()} : W.Slot},
               held: C.Held(6n,base,ls)) ->
  {observe(continue(W.exec(token(),R.run(ls),m),m),m) ==
   accept(S.within(B.valid(x),S.bit(B.hit(x,L.keyword()))),
     E.look(S.Modulo{m},A.pos(u),A.end(u),A.kinds(u),2n)) : S.Value}:
  +c : M.Context = M.State{p,q,m,base}
  word(u,x,c,m,B.valid(x),B.hit(x,L.keyword()),W.exec(token(),R.run(ls),m),program,record,
    A.apply(R.Assert{},x,u,p,q,m,base,97n,[115n,115n,101n,114n,116n],F.At{105n,67n,2n,6n},
      D.line([W.Eqz32{}]),ls,program,record,id,image,held))

def checked(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat,
            +token_base: Nat, +header: Nat, +ahead: Nat, +q: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q),m) ==
   L.expression(S.Modulo{m},data,rows,id,end,kinds,kind,half) : S.Value}:
  +base = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q)
  +u : A.Cursor = A.From{id,end,kinds,kind,half,cursor,ahead}
  +x : C.Input = C.At{data,rows,E.offset(id,1n),record,h,token_base,header}
  +policy : S.Policy = S.Modulo{m}
  +goal = L.expression(policy,data,rows,id,end,kinds,kind,half)
  +ls = entering(u,base)
  +text = E.query(policy,data,rows,id,L.keyword())
  +last = E.look(policy,id,end,kinds,2n)
  %Equal.sym(W.Code,Target.code(),code(token()),body()) : {W.run(_,base,m) == goal : S.Value}
  %Equal.sym(S.Value,W.run(code(token()),base,m),expr(token(),u,base,m),
    initial_path(token(),data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q,m)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,observe(continue(W.exec(token(),R.run(ls),m),m),m),accept(text,last),
    body_value(u,x,p,q,m,base,ls,{==},{==},{==},{==},{==})) : {machine(u,_) == goal : S.Value}
  correct(u,text,last,half)

def Target.execution(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q,m):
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
  +q = q
  +m = m
  +base = Target.inputs(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q)
  +policy : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,G.eval(Capture.tree(),Capture.inputs(data,rows,id,end,kinds,kind,half),policy),
    L.expression(policy,data,rows,id,end,kinds,kind,half),User.source(policy,data,rows,id,end,kinds,kind,half)) :
    {W.run(Target.code(),base,m) == _ : S.Value}
  checked(data,rows,id,end,kinds,kind,half,record,cursor,p,h,token_base,header,ahead,q,m)
