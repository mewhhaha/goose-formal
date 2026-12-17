import Base
import ./Bits.bend as Bits
import ./Iteration.bend as I
import ./LAWS.bend as L
import ./Model.bend as Model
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
import ./TokenWindow.bend as X
import ./Wasm.bend as W
import ./WindowMachine.bend as M

type Tag is Data:
  Default{}
  Same{}
  Linear{}

def number(tag: Tag) -> Nat:
  match tag:
    case Default{}: 1n
    case Same{}: 2n
    case Linear{}: 3n

def site(tag: Tag, rest: W.Slot, row: W.Slot) -> R.Allocation:
  match tag:
    case Default{}: R.FirstTag{rest,row}
    case Same{}: R.NextTag{rest,row}
    case Linear{}: R.LastTag{rest,row}

def address(tag: Tag) -> F.Address:
  match tag:
    case Default{}: F.At{65n,38n,2n,11n}
    case Same{}: F.At{76n,38n,2n,4n}
    case Linear{}: F.At{80n,38n,2n,12n}

def finish() -> W.Code:
  D.line([W.Get{19n},W.WriteSP{},W.Get{18n},W.WriteFrame{},W.Get{2n}])

def test(+tag: Tag) -> W.Code:
  out = R.out(site(tag,W.Unknown{},W.Unknown{}))
  D.line([W.Get{out},W.Eqz32{},W.BrIf{0n},W.Const64{number(tag)},W.Set{2n},W.Br{1n}])

def compare(+tag: Tag) -> W.Code:
  +r = site(tag,W.Unknown{},W.Unknown{})
  D.ops([W.Set{3n},F.literal(address(tag)),W.Set{4n},W.ReadAliases{},W.Set{R.outer(r)}],
    W.Block{D.body(r),test(tag)})

def read(tail: W.Code) -> W.Code:
  W.Step{W.Get{20n},D.resolve(W.Small32{64n},D.ops([W.Small32{20n},W.Add32{}],
    D.access(4n,D.ops([W.Load32{0n},W.ExtendS32{}],tail))))}

def arm(+tag: Tag) -> W.Code:
  reg = R.program(site(tag,W.Unknown{},W.Unknown{}))
  D.ops([W.Get{0n},W.Set{reg}],read(compare(tag)))

def no() -> W.Code:
  D.line([W.Const64{0n},W.Set{2n},W.Br{0n}])

def chain() -> W.Code:
  W.Block{arm(Default{}),W.Block{arm(Same{}),W.Block{arm(Linear{}),no()}}}

# The code before the string tests is still run instruction for instruction.
def guards(code: W.Code, tail: W.Code) -> W.Code:
  match code:
    case W.Step{op,rest}: W.Step{op,guards(rest,tail)}
    case W.Call{i,n,f,rest}: W.Call{i,n,f,guards(rest,tail)}
    case W.If64{yes,no,rest}: W.If64{yes,no,guards(rest,tail)}
    case W.IfVoid{yes,rest}: W.IfVoid{yes,guards(rest,tail)}
    case W.Block{body,rest}: W.Block{body,tail}
    case _: W.End{}

def inject(code: W.Code, tail: W.Code) -> W.Code:
  match code:
    case W.Step{op,rest}: W.Step{op,inject(rest,tail)}
    case W.IfVoid{yes,rest}: W.IfVoid{yes,inject(rest,tail)}
    case W.Block{W.Block{negative,rest},last}:
      W.Block{W.Block{negative,guards(rest,tail)},finish()}
    case _: W.End{}

def entry(tail: W.Code) -> W.Code:
  inject(Target.code_first(W.End{}),tail)

def body() -> {Target.code() == entry(chain()) : W.Code}:
  {==}

def run(code: W.Code, f: W.Flow, m: Nat) -> W.Flow:
  W.limited_in(code,f,m,10n,64n)

def columns() -> W.Slot:
  W.Column{16n,2n,W.Dword{},W.Column{20n,3n,W.Dword{},W.Column{24n,4n,W.Dword{},
    W.Column{60n,13n,W.Dword{},W.Unknown{}}}}}

def frame(row: List<&2,Nat>) -> W.State:
  W.Copying{W.Saved{},64n,W.project(columns(),row)}

def active(row: List<&2,Nat>, ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},frame(row)}

def saved(+ls: W.Locals) -> W.Locals:
  W.SetAt{20n,W.get(ls,20n),W.SetAt{18n,W.get(ls,18n),R.preserved(19n,ls)}}

def expected(+ls: W.Locals) -> W.Locals:
  W.SetAt{20n,W.get(ls,20n),W.SetAt{18n,W.get(ls,18n),R.expected(ls)}}

def Held(base: W.Locals, ls: W.Locals) -> Type:
  {saved(ls) == expected(base) : W.Locals}

def slot(+x: C.Input, c: M.Context, rest: W.Slot) -> W.Slot:
  W.Record{C.record(x),0n,W.Cell{0n,C.buffer(x,c),W.Cell{12n,C.header(x),rest}}}

def reg(tag: Tag) -> Nat:
  R.program(site(tag,W.Unknown{},W.Unknown{}))

def load(+tag: Tag, +row: List<&2,Nat>, ls: W.Locals, m: Nat, program: W.Slot) -> W.Flow:
  run(read(compare(tag)),active(row,W.SetAt{reg(tag),program,ls}),m)

def at(+tag: Tag, +row: List<&2,Nat>, ls: W.Locals, m: Nat, program: W.Slot, ptr: W.Slot) -> W.Flow:
  tail = D.resolve(W.Small32{64n},D.ops([W.Small32{20n},W.Add32{}],
    D.access(4n,D.ops([W.Load32{0n},W.ExtendS32{}],compare(tag)))))
  run(tail,W.push(ptr,W.SetAt{reg(tag),program,ls},W.EmptyStack{},frame(row)),m)

def literal(+tag: Tag, +row: List<&2,Nat>, ls: W.Locals, +m: Nat, program: W.Slot, id: Nat, text: W.Slot) -> W.Flow:
  +r = site(tag,W.Unknown{},W.Unknown{})
  regs : W.Locals = W.SetAt{3n,W.Long{id},W.SetAt{R.program(r),program,ls}}
  tail = D.ops([W.Set{4n},W.ReadAliases{},W.Set{R.outer(r)}],W.Block{D.body(r),test(tag)})
  run(tail,W.Run{regs,W.Push{text,W.EmptyStack{}},frame(row)},m)

def pointer(+tag: Tag, +row: List<&2,Nat>, +ls: W.Locals, +m: Nat, +program: W.Slot) ->
  {load(tag,row,ls,m,program) == at(tag,row,ls,m,program,W.get(ls,20n)) : W.Flow}:
  match tag:
    case Default{}: {==}
    case Same{}: {==}
    case Linear{}: {==}

def loaded(+tag: Tag, +row: List<&2,Nat>, +ls: W.Locals, +m: Nat, +program: W.Slot) ->
  {P.path(at(tag,row,ls,m,program,W.Frame{0n})) ==
   P.path(literal(tag,row,ls,m,program,L.token(row),F.read(address(tag),ls))) : W.Flow}:
  match tag:
    case Default{}: {==}
    case Same{}: {==}
    case Linear{}: {==}

def first(+tag: Tag, +row: List<&2,Nat>, +ls: W.Locals, +m: Nat, +x: C.Input, +c: M.Context, +rest: W.Slot, +text: W.Slot, +id: Nat,
          receiver: {W.get(ls,0n) == slot(x,c,rest) : W.Slot}, ptr: {W.get(ls,20n) == W.Frame{0n} : W.Slot},
          eq: {L.token(row) == id : Nat}, bytes: {F.read(address(tag),ls) == text : W.Slot}) ->
  {P.path(run(arm(tag),active(row,ls),m)) == P.path(literal(tag,row,ls,m,slot(x,c,rest),id,text)) : W.Flow}:
  %bytes : {P.path(run(arm(tag),active(row,ls),m)) == P.path(literal(tag,row,ls,m,slot(x,c,rest),id,_)) : W.Flow}
  %eq : {P.path(run(arm(tag),active(row,ls),m)) == P.path(literal(tag,row,ls,m,slot(x,c,rest),_,F.read(address(tag),ls))) : W.Flow}
  %loaded(tag,row,ls,m,slot(x,c,rest)) :
    {P.path(run(arm(tag),active(row,ls),m)) == _ : W.Flow}
  %ptr : {P.path(run(arm(tag),active(row,ls),m)) == P.path(at(tag,row,ls,m,slot(x,c,rest),_)) : W.Flow}
  %pointer(tag,row,ls,m,slot(x,c,rest)) : {P.path(run(arm(tag),active(row,ls),m)) == P.path(_) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),slot(x,c,rest),receiver) :
    {P.path(run(W.Step{W.Set{reg(tag)},read(compare(tag))},W.push(_,ls,W.EmptyStack{},frame(row)),m)) ==
     P.path(load(tag,row,ls,m,slot(x,c,rest))) : W.Flow}
  {==}

def work(tag: Tag, rest: W.Slot, row: List<&2,Nat>) -> R.Allocation:
  site(tag,rest,W.project(columns(),row))

def evaluated(+tag: Tag, +row: List<&2,Nat>, +rest: W.Slot, +x: C.Input, +c: M.Context,
              +y: Nat, +ys: List<&2,Nat>, +ls: W.Locals) ->
  {P.path(literal(tag,row,ls,M.policy(c),slot(x,c,rest),C.id(x),I.packed(M.right(c),y <> ys))) ==
   P.path(run(test(tag),C.evaluate(work(tag,rest,row),x,c,y <> ys,ls),M.policy(c))) : W.Flow}:
  match tag:
    case Default{}: {==}
    case Same{}: {==}
    case Linear{}: {==}

def jump(row: List<&2,Nat>, ls: W.Locals, d: Nat, k: Nat) -> W.Flow:
  W.Jump{d,W.SetAt{2n,W.Long{k},ls},frame(row)}

def verdict(tag: Tag, row: List<&2,Nat>, ls: W.Locals, hit: Bool) -> W.Flow:
  match hit:
    case True{}: jump(row,ls,1n,number(tag))
    case False{}: W.Jump{0n,ls,frame(row)}

def Done(row: List<&2,Nat>, base: W.Locals, value: S.Value, f: W.Flow) -> Type:
  match value:
    case S.Good{value}:
      &ls: W.Locals -> &n: Nat -> {value == S.Word{n} : S.Atom} & {f == jump(row,ls,0n,n) : W.Flow} & Held(base,ls)
    case S.Fault{}: {f == W.Trap{} : W.Flow}

def Checked(tag: Tag, row: List<&2,Nat>, base: W.Locals, value: S.Value, f: W.Flow) -> Type:
  match value:
    case S.Good{S.Bit{b}}:
      &ls: W.Locals -> {f == verdict(tag,row,ls,b) : W.Flow} & Held(base,ls)
    case S.Fault{}: {f == W.Trap{} : W.Flow}
    case _: Empty

def branch(+tag: Tag,+row: List<&2,Nat>,+rest: W.Slot,+ls: W.Locals,+hit: Bool,+m: Nat) ->
  {P.path(run(test(tag),R.active(work(tag,rest,row),C.cell(work(tag,rest,row),hit,ls)),m)) ==
   verdict(tag,row,C.cell(work(tag,rest,row),hit,ls),hit) : W.Flow}:
  match tag hit:
    case Default{} True{}: {==}
    case Default{} False{}: {==}
    case Same{} True{}: {==}
    case Same{} False{}: {==}
    case Linear{} True{}: {==}
    case Linear{} False{}: {==}

def retained(+tag: Tag,+row: List<&2,Nat>,+rest: W.Slot,+base: W.Locals,+ls: W.Locals,
             ok: Held(base,ls)) ->
  C.Retained(work(tag,rest,row),base,ls):
  match tag:
    case Default{}: ok
    case Same{}: ok
    case Linear{}: ok

def updated(+tag: Tag,+row: List<&2,Nat>,+rest: W.Slot,+base: W.Locals,+ls: W.Locals,+hit: Bool,
            ok: C.Retained(work(tag,rest,row),base,ls)) ->
  Held(base,C.cell(work(tag,rest,row),hit,ls)):
  match tag:
    case Default{}: ok
    case Same{}: ok
    case Linear{}: ok

def resolve(+tag: Tag,+row: List<&2,Nat>,+rest: W.Slot,+c: M.Context,+f: W.Flow,+ok: Bool,+hit: Bool,
            out: C.Returned(work(tag,rest,row),c,S.within(ok,S.bit(hit)),P.path(f))) ->
  Checked(tag,row,M.saved(c),S.within(ok,S.bit(hit)),P.path(run(test(tag),f,M.policy(c)))):
  match ok:
    case True{}:
      (+ls,result,live) = out
      +r = work(tag,rest,row)
      +regs = C.cell(r,hit,ls)
      +m = M.policy(c)
      (regs,
        %branch(tag,row,rest,ls,hit,m) : {P.path(run(test(tag),f,m)) == _ : W.Flow}
        P.exec_in(test(tag),f,m,R.active(r,regs),64n,result),
        updated(tag,row,rest,M.saved(c),ls,hit,live))
    case False{}: P.exec_in(test(tag),f,M.policy(c),W.Trap{},64n,out)

def keep(+base: W.Locals,+ls: W.Locals,+i: Nat,+v: W.Slot,ok: Held(base,ls),
         eq: {W.get(expected(base),i) == v : W.Slot}) ->
  {W.get(saved(ls),i) == v : W.Slot}:
  %eq : {W.get(saved(ls),i) == _ : W.Slot}
  %ok : {W.get(saved(ls),i) == W.get(_,i) : W.Slot}
  {==}

def images(+base: W.Locals, +ls: W.Locals, ok: Held(base,ls)) ->
  {W.shared(ls) == W.shared(base) : W.Locals}:
  %ok : {W.shared(ls) == C.smaller(C.smaller(C.smaller(C.smaller(C.smaller(_))))) : W.Locals}
  {==}

def repeat(+base: W.Locals, +ls: W.Locals, ok: Held(base,ls)) ->
  Held(base,ls) & Held(base,ls) & Held(base,ls) & Held(base,ls):
  %ok : {saved(ls) == _ : W.Locals} & {saved(ls) == _ : W.Locals} &
        {saved(ls) == _ : W.Locals} & {saved(ls) == _ : W.Locals}
  ({==},{==},{==},{==})

def execute(+tag: Tag, +row: List<&2,Nat>, +rest: W.Slot, +x: C.Input, +c: M.Context,
            +y: Nat, +ys: List<&2,Nat>, +ls: W.Locals,
            program: {W.get(M.saved(c),0n) == slot(x,c,rest) : W.Slot},
            ptr: {W.get(M.saved(c),20n) == W.Frame{0n} : W.Slot},
            eq: {L.token(row) == C.id(x) : Nat},
            image: {F.read(address(tag),W.shared(M.saved(c))) == I.packed(M.right(c),y <> ys) : W.Slot},
            ok: Held(M.saved(c),ls) & Held(M.saved(c),ls) & Held(M.saved(c),ls) & Held(M.saved(c),ls)) ->
  Checked(tag,row,M.saved(c),X.same(C.data(x),C.rows(x),C.id(x),y <> ys),
    P.path(run(arm(tag),active(row,ls),M.policy(c)))):
  (one,two,three,four) = ok
  +m = M.policy(c)
  +base = M.saved(c)
  +key : List<&2,Nat> = y <> ys
  +packed = I.packed(M.right(c),key)
  +owner = slot(x,c,rest)
  +value = X.same(C.data(x),C.rows(x),C.id(x),key)
  +r = work(tag,rest,row)
  +f = C.evaluate(r,x,c,key,ls)
  +a = P.path(run(arm(tag),active(row,ls),m))
  +b = P.path(literal(tag,row,ls,m,owner,C.id(x),packed))
  %Equal.sym(W.Flow,a,b,first(tag,row,ls,m,x,c,rest,packed,C.id(x),
    keep(base,ls,0n,owner,one,program),keep(base,ls,20n,W.Frame{0n},two,ptr),eq,
    F.bind(address(tag),ls,W.shared(base),packed,images(base,ls,three),image))) :
    Checked(tag,row,base,value,_)
  %Equal.sym(W.Flow,b,P.path(run(test(tag),f,m)),evaluated(tag,row,rest,x,c,y,ys,ls)) :
    Checked(tag,row,base,value,_)
  resolve(tag,row,rest,c,f,B.valid(x),B.hit(x,key),
    C.execute(r,x,c,y,ys,ls,retained(tag,row,rest,base,ls,four)))

def skipped(+code: W.Code, +row: List<&2,Nat>, +ls: W.Locals, +n: Nat, +m: Nat) ->
  {run(code,jump(row,ls,0n,n),m) == jump(row,ls,0n,n) : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{i,t}: {==}
    case W.Block{b,t}: {==}
    case W.Loop{b,t}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def trapped(+code: W.Code, +m: Nat) ->
  {run(code,W.Trap{},m) == W.Trap{} : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{i,t}: {==}
    case W.Block{b,t}: {==}
    case W.Loop{b,t}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def append(+tag: Tag,+row: List<&2,Nat>,+base: W.Locals,+tail: W.Code,+m: Nat,
           +ok: Bool,+hit: Bool,+f: W.Flow,+value: S.Value,
           out: Checked(tag,row,base,S.within(ok,S.bit(hit)),P.path(f)),
           rest: @+ls:W.Locals -> Held(base,ls) -> Done(row,base,value,P.path(run(tail,active(row,ls),m)))) ->
  Done(row,base,S.choose(S.within(ok,S.bit(hit)),S.word(number(tag)),value),P.path(run(tail,W.leave(f),m))):
  match ok hit:
    case False{} _:
      %trapped(tail,m) : {P.path(run(tail,W.leave(f),m)) == P.path(_) : W.Flow}
      P.exec_in(tail,W.leave(f),m,W.Trap{},64n,P.leave(f,W.Trap{},out))
    case True{} True{}:
      (+ls,done,alive) = out
      +k = number(tag)
      (ls,k,{==},
        %skipped(tail,row,ls,k,m) : {P.path(run(tail,W.leave(f),m)) == P.path(_) : W.Flow}
        P.exec_in(tail,W.leave(f),m,jump(row,ls,0n,k),64n,P.leave(f,jump(row,ls,1n,k),done)),
        alive)
    case True{} False{}:
      (+ls,done,alive) = out
      +g = active(row,ls)
      +a = P.path(run(tail,W.leave(f),m))
      +b = P.path(run(tail,g,m))
      %Equal.sym(W.Flow,a,b,P.exec_in(tail,W.leave(f),m,g,64n,P.leave(f,W.Jump{0n,ls,frame(row)},done))) :
        Done(row,base,value,_)
      rest(ls,alive)

def apply(+tag: Tag, +row: List<&2,Nat>, +extra: W.Slot, +x: C.Input, +c: M.Context,
          +y: Nat, +ys: List<&2,Nat>, +tail: W.Code, +ls: W.Locals, +value: S.Value,
          program: {W.get(M.saved(c),0n) == slot(x,c,extra) : W.Slot},
          ptr: {W.get(M.saved(c),20n) == W.Frame{0n} : W.Slot},
          eq: {L.token(row) == C.id(x) : Nat},
          image: {F.read(address(tag),W.shared(M.saved(c))) == I.packed(M.right(c),y <> ys) : W.Slot},
          ok: Held(M.saved(c),ls),
          rest: @+loc:W.Locals -> Held(M.saved(c),loc) ->
            Done(row,M.saved(c),value,P.path(run(tail,active(row,loc),M.policy(c))))) ->
  Done(row,M.saved(c),S.choose(X.same(C.data(x),C.rows(x),C.id(x),y <> ys),S.word(number(tag)),value),
       P.path(run(W.Block{arm(tag),tail},active(row,ls),M.policy(c)))):
  +m = M.policy(c)
  +base = M.saved(c)
  append(tag,row,base,tail,m,B.valid(x),B.hit(x,y <> ys),run(arm(tag),active(row,ls),m),value,
    execute(tag,row,extra,x,c,y,ys,ls,program,ptr,eq,image,repeat(base,ls,ok)),rest)

def shared(+q0: Nat, +q1: Nat, +q2: Nat) -> W.Locals:
  W.ImageAt{80n,38n,2n,q2,L.linear(),W.ImageAt{76n,38n,2n,q1,L.same(),
    W.ImageAt{65n,38n,2n,q0,L.defaults(),W.BaseLocals{}}}}

def base(program: W.Slot, node: Nat, images: W.Locals) -> W.Locals:
  W.SetAt{20n,W.Frame{0n},W.SetAt{18n,W.Frame{0n},W.SetAt{1n,W.Long{node},
    W.SetAt{0n,program,images}}}}

def decide(+row: List<&2,Nat>, +rest: W.Slot, +x: C.Input, +p: Nat, +node: Nat,
           +q0: Nat,+q1: Nat,+q2: Nat,+m: Nat,+ls: W.Locals,
           ids: {L.token(row) == C.id(x) : Nat} & {L.token(row) == C.id(x) : Nat} & {L.token(row) == C.id(x) : Nat},
           ok: Held(base(slot(x,M.State{p,q0,m,W.BaseLocals{}},rest),node,shared(q0,q1,q2)),ls)) ->
  Done(row,base(slot(x,M.State{p,q0,m,W.BaseLocals{}},rest),node,shared(q0,q1,q2)),
    L.query(C.data(x),C.rows(x),C.id(x)),P.path(run(chain(),active(row,ls),m))):
  (one,two_id,three) = ids
  +anchor = base(slot(x,M.State{p,q0,m,W.BaseLocals{}},rest),node,shared(q0,q1,q2))
  +finish : W.Code = W.Block{arm(Linear{}),no()}
  +end : W.Code = W.Block{arm(Same{}),finish}
  +linear = X.same(C.data(x),C.rows(x),C.id(x),L.linear())
  +same = X.same(C.data(x),C.rows(x),C.id(x),L.same())
  +last = S.choose(linear,S.word(3n),S.word(0n))
  +two = S.choose(same,S.word(2n),last)
  apply(Default{},row,rest,x,M.State{p,q0,m,anchor},104n,[97n,115n,95n,100n,101n,102n,97n,117n,108n,116n],
    end,ls,two,{==},{==},one,{==},ok,
    +mid => saved =>
      apply(Same{},row,rest,x,M.State{p,q1,m,anchor},115n,[97n,109n,101n],
        finish,mid,last,{==},{==},two_id,{==},saved,
        +tail => valid =>
          apply(Linear{},row,rest,x,M.State{p,q2,m,anchor},104n,[111n,108n,100n,115n,95n,108n,105n,110n,101n,97n,114n],
            no(),tail,S.word(0n),{==},{==},three,{==},valid,
            +done => preserved => (done,0n,{==},{==},preserved))))

def finish_at(+row: List<&2,Nat>,+ls: W.Locals,n: Nat,m: Nat,sp: W.Slot,ptr: W.Slot) -> S.Value:
  W.observe(run(D.line([W.WriteFrame{},W.Get{2n}]),
    W.push(ptr,W.SetAt{2n,W.Long{n},ls},W.EmptyStack{},W.Copying{sp,64n,W.project(columns(),row)}),m))

def final(+row: List<&2,Nat>,+ls: W.Locals,n: Nat,m: Nat,sp: W.Slot) -> S.Value:
  W.observe(run(D.line([W.WriteSP{},W.Get{18n},W.WriteFrame{},W.Get{2n}]),
    W.push(sp,W.SetAt{2n,W.Long{n},ls},W.EmptyStack{},frame(row)),m))

def end(+row: List<&2,Nat>, +program: W.Slot,+node: Nat,+images: W.Locals,
        +ls: W.Locals,+m: Nat,+n: Nat,ok: Held(base(program,node,images),ls) & Held(base(program,node,images),ls)) ->
  {W.observe(run(finish(),W.leave(jump(row,ls,0n,n)),m)) == S.word(n) : S.Value}:
  (a,b) = ok
  +initial = base(program,node,images)
  %Equal.sym(W.Slot,W.get(ls,19n),W.Saved{},keep(initial,ls,2n,W.Saved{},a,{==})) :
    {final(row,ls,n,m,_) == S.word(n) : S.Value}
  %Equal.sym(W.Slot,W.get(ls,18n),W.Frame{0n},keep(initial,ls,18n,W.Frame{0n},b,{==})) :
    {finish_at(row,ls,n,m,W.Saved{},_) == S.word(n) : S.Value}
  {==}

def twice(+base: W.Locals, +ls: W.Locals, ok: Held(base,ls)) ->
  Held(base,ls) & Held(base,ls):
  %ok : {saved(ls) == _ : W.Locals} & {saved(ls) == _ : W.Locals}
  ({==},{==})

def leave(+f: W.Flow,+g: W.Flow,+m: Nat, eq: {P.path(f) == g : W.Flow}) ->
  {W.observe(run(finish(),W.leave(f),m)) == W.observe(run(finish(),W.leave(g),m)) : S.Value}:
  +tail = W.leave(g)
  +out = run(finish(),tail,m)
  %Equal.sym(S.Value,W.observe(out),W.observe(P.path(out)),P.observe(out)) : {W.observe(run(finish(),W.leave(f),m)) == _ : S.Value}
  %Equal.sym(W.Flow,P.path(out),P.path(run(finish(),P.path(tail),m)),P.through_in(finish(),tail,m,64n)) :
    {W.observe(run(finish(),W.leave(f),m)) == W.observe(_) : S.Value}
  P.result(run(finish(),W.leave(f),m),P.path(run(finish(),P.path(tail),m)),
    P.exec_in(finish(),W.leave(f),m,P.path(tail),64n,P.leave(f,g,eq)))

def completed(+row: List<&2,Nat>, +program: W.Slot,+node: Nat,+images: W.Locals,
              +m: Nat,+f: W.Flow,+value: S.Value,
              result: Done(row,base(program,node,images),value,P.path(f))) ->
  {W.observe(run(finish(),W.leave(f),m)) == value : S.Value}:
  match value:
    case S.Good{+a}:
      (+ls,+n,word,done,alive) = result
      %Equal.sym(S.Atom,a,S.Word{n},word) : {W.observe(run(finish(),W.leave(f),m)) == S.Good{_} : S.Value}
      %end(row,program,node,images,ls,m,n,twice(base(program,node,images),ls,alive)) :
        {W.observe(run(finish(),W.leave(f),m)) == _ : S.Value}
      leave(f,jump(row,ls,0n,n),m,done)
    case S.Fault{}: leave(f,W.Trap{},m,result)

def extra(nodes: List<&2,List<&2,Nat>>, v: Nat, k: Nat) -> W.Slot:
  W.Cell{16n,W.Header{k,W.Rows{v,64n,columns(),nodes}},W.Unknown{}}

def regs(+nodes: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, k: Nat, ls: W.Locals) -> W.Locals:
  +rows : W.Slot = W.Rows{v,64n,columns(),nodes}
  fields = W.project(columns(),S.row_at(nodes,i))
  row : W.Slot = W.Record{Nat.add(v,Nat.mul(i,64n)),0n,W.RowData{64n,fields}}
  W.SetAt{22n,row,W.SetAt{3n,rows,W.SetAt{22n,W.Header{k,rows},W.SetAt{21n,W.Frame{0n},
    W.SetAt{20n,W.Frame{0n},W.SetAt{19n,W.Saved{},W.SetAt{19n,W.Frame{64n},W.SetAt{18n,W.Frame{0n},ls}}}}}}}}

def dispatch(+order: Cmp,+bound: Cmp,row: List<&2,Nat>,value: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.choose(S.bit(Cmp.is_ge(bound)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(bound)),L.select(row,value),S.Fault{})),S.word(0n))

def bounds(+order: Cmp,+bound: Cmp,+row: List<&2,Nat>,+value: S.Value) ->
  {dispatch(order,bound,row,value) == L.dispatch(Cmp.is_lt(order),Cmp.is_lt(bound),row,value) : S.Value}:
  match order bound:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def run_tests(row: List<&2,Nat>, ls: W.Locals, +m: Nat, head: W.Code, rest: W.Code) -> S.Value:
  W.observe(run(finish(),W.leave(run(W.Block{head,rest},active(row,ls),m)),m))

def start(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>,
         +i: Nat, +record: Nat, +p: Nat, +h: Nat, +t: Nat, +u: Nat, +v: Nat, +k: Nat,
         +q0: Nat, +q1: Nat, +q2: Nat, +m: Nat, +head: W.Code, +rest: W.Code) ->
  {W.run(entry(W.Block{head,rest}),Target.inputs(data,rows,nodes,i,record,p,h,t,u,v,k,q0,q1,q2),m) ==
   dispatch(Z.compare(i,0n),Nat.cmp(i,S.rows(nodes)),S.row_at(nodes,i),
    run_tests(S.row_at(nodes,i),regs(nodes,i,v,k,Target.inputs(data,rows,nodes,i,record,p,h,t,u,v,k,q0,q1,q2)),m,head,rest)) : S.Value}:
  {==}

def results(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>,
         +i: Nat, +record: Nat, +p: Nat, +h: Nat, +t: Nat, +u: Nat, +v: Nat, +k: Nat,
         +q0: Nat, +q1: Nat, +q2: Nat, +m: Nat) ->
  {run_tests(S.row_at(nodes,i),regs(nodes,i,v,k,Target.inputs(data,rows,nodes,i,record,p,h,t,u,v,k,q0,q1,q2)),m,
    arm(Default{}),W.Block{arm(Same{}),W.Block{arm(Linear{}),no()}}) ==
   L.query(data,rows,L.token(S.row_at(nodes,i))) : S.Value}:
  +r = S.row_at(nodes,i)
  +id = L.token(r)
  +x : C.Input = C.At{data,rows,id,record,h,t,u}
  +rest = extra(nodes,v,k)
  +program = slot(x,M.State{p,q0,m,W.BaseLocals{}},rest)
  +ls = regs(nodes,i,v,k,Target.inputs(data,rows,nodes,i,record,p,h,t,u,v,k,q0,q1,q2))
  +f = run(chain(),active(r,ls),m)
  completed(r,program,i,shared(q0,q1,q2),m,f,L.query(data,rows,id),
    decide(r,rest,x,p,i,q0,q1,q2,m,ls,({==},{==},{==}),{==}))

def Target.execution(data,rows,nodes,i,record,p,h,t,u,v,k,q0,q1,q2,m):
  +data = data
  +rows = rows
  +nodes = nodes
  +i = i
  +record = record
  +p = p
  +h = h
  +t = t
  +u = u
  +v = v
  +k = k
  +q0 = q0
  +q1 = q1
  +q2 = q2
  +m = m
  +r = S.row_at(nodes,i)
  +text = L.query(data,rows,L.token(r))
  +order = Z.compare(i,0n)
  +bound = Nat.cmp(i,S.rows(nodes))
  +ls = Target.inputs(data,rows,nodes,i,record,p,h,t,u,v,k,q0,q1,q2)
  +tail : W.Code = W.Block{arm(Same{}),W.Block{arm(Linear{}),no()}}
  %User.agree(S.Modulo{m},data,rows,nodes,i) : {W.run(Target.code(),ls,m) == _ : S.Value}
  %Equal.sym(S.Value,Model.run(data,rows,nodes,i),L.expansion(data,rows,nodes,i),L.classify(data,rows,nodes,i)) : {W.run(Target.code(),ls,m) == _ : S.Value}
  %bounds(order,bound,r,text) : {W.run(Target.code(),ls,m) == _ : S.Value}
  %results(data,rows,nodes,i,record,p,h,t,u,v,k,q0,q1,q2,m) :
    {W.run(Target.code(),ls,m) == dispatch(order,bound,r,_) : S.Value}
  %Equal.sym(W.Code,Target.code(),entry(chain()),body()) :
    {W.run(_,ls,m) == dispatch(order,bound,r,run_tests(r,regs(nodes,i,v,k,ls),m,arm(Default{}),tail)) : S.Value}
  start(data,rows,nodes,i,record,p,h,t,u,v,k,q0,q1,q2,m,arm(Default{}),tail)
