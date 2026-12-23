import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./MarkTail.bend as K
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# Split the emitted body around the conditional that makes the
# recursive call. The code before it does not depend on the callee.
def call_site(c: W.Code) -> Nat:
  match c:
    case W.Step{_,t}: 1n+call_site(t)
    case W.Block{_,t}: 1n+call_site(t)
    case W.Call{_,_,_,t}: 1n+call_site(t)
    case W.If64{_,_,t}: 1n+call_site(t)
    case W.IfVoid{_,t}: 1n+call_site(t)
    case _: 0n

def linked(child: W.Code, visits: Nat) -> W.Code:
  W.relink_as(T.descent_body(),T.descent_index(),2n,child,visits)

def before() -> W.Code:
  +whole = C.body(T.descent_body())
  C.take(call_site(whole),whole,W.End{})

def owner(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, r: Nat, d: Nat, h: Nat, e: Nat, a: Nat) -> W.Slot:
  +width : W.Slot = W.Column{8n,1n,W.Word{},W.Unknown{}}
  W.Record{r,0n,W.Cell{0n,W.Header{h,W.Rows{d,16n,W.ReadOnly{width},xs}},
    W.Cell{4n,W.Header{a,W.Rows{e,16n,W.Column{0n,0n,W.Word{},width},ys}},W.Unknown{}}}}

def state(ys: List<&2,List<&2,Nat>>) -> W.State:
  W.Revising{W.Saved{},ys,0n,W.Unknown{}}

# A linked call stores its arguments in the opposite order to the entry.
def args(root: Bool, +p: W.Slot, +j: Nat) -> W.Locals:
  match root:
    case True{}: W.SetAt{1n,W.Long{j},W.SetAt{0n,p,W.EmptyPages{}}}
    case False{}: W.SetAt{0n,p,W.SetAt{1n,W.Long{j},W.EmptyPages{}}}

def start(root: Bool, p: W.Slot, ys: List<&2,List<&2,Nat>>, j: Nat) -> W.Flow:
  W.Run{args(root,p,j),W.EmptyStack{},state(ys)}

# Keep the operand stack and the table. Private locals end with the call.
def project(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,s,st}: W.Run{W.BaseLocals{},W.returned(s),st}
    case other: other

def finish(f: W.Flow) -> W.Flow:
  project(F.path(f))

def end(r: K.Reply) -> W.Flow:
  match r:
    case K.Failed{}: W.Trap{}
    case K.Found{b,ys}: W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},state(ys)}

def bind(f: W.Flow, ls: W.Locals) -> W.Flow:
  match f:
    case W.Run{_,s,st}: W.Run{ls,s,st}
    case W.Exited{v,st}: W.Run{ls,W.Push{v,W.EmptyStack{}},st}
    case _: W.Trap{}

def resumed(f: W.Flow, +ls: W.Locals) -> {F.path(W.resume(f,ls)) == bind(finish(f),ls) : W.Flow}:
  match f:
    case W.Fork{True{},x,y}: resumed(x,ls)
    case W.Fork{False{},x,y}: resumed(y,ls)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

# The last block leaves its answer in one local on every path.
def read(+k: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  finish(W.exec(W.Step{W.Get{k},W.End{}},W.leave(f),m))

def reads(+k: Nat, +f: W.Flow, +m: Nat) -> {read(k,f,m) == read(k,F.path(f),m) : W.Flow}:
  +g = F.path(f)
  +tail : W.Code = W.Step{W.Get{k},W.End{}}
  %Equal.sym(W.Flow,F.path(W.exec(tail,W.leave(g),m)),F.path(W.exec(tail,F.path(W.leave(g)),m)),F.through(tail,W.leave(g),m)) : {read(k,f,m) == project(_) : W.Flow}
  %F.leaving(f) : {read(k,f,m) == project(F.path(W.exec(tail,_,m))) : W.Flow}
  %F.through(tail,W.leave(f),m) : {read(k,f,m) == project(_) : W.Flow}
  {==}

def out(f: W.Flow, +m: Nat) -> W.Flow:
  read(2n,f,m)

def answered(+f: W.Flow, +m: Nat) -> {out(f,m) == out(F.path(f),m) : W.Flow}:
  reads(2n,f,m)

def after(child: W.Code, visits: Nat) -> W.Code:
  +whole = C.body(linked(child,visits))
  C.after(call_site(whole),whole)

# Run the code before the call, keep the path it takes, then go on.
def split(+root: Bool, +child: W.Code, +visits: Nat, +p: W.Slot, +ys: List<&2,List<&2,Nat>>, +j: Nat, +m: Nat) ->
  {finish(W.exec(linked(child,visits),start(root,p,ys,j),m)) ==
   out(W.exec(after(child,visits),F.path(W.exec(before(),start(root,p,ys,j),m)),m),m) : W.Flow}:
  +entry = start(root,p,ys,j)
  +rest = after(child,visits)
  +first = W.exec(before(),entry,m)
  +whole = finish(W.exec(linked(child,visits),entry,m))
  %Equal.sym(W.Flow,out(W.exec(rest,F.path(first),m),m),out(F.path(W.exec(rest,F.path(first),m)),m),answered(W.exec(rest,F.path(first),m),m)) :
    {whole == _ : W.Flow}
  %F.through(rest,first,m) : {whole == out(_,m) : W.Flow}
  %answered(W.exec(rest,first,m),m) : {whole == _ : W.Flow}
  %J.compose(J.prefix(before()),rest,entry,m) : {whole == out(_,m) : W.Flow}
  {==}

# Registers live at the call, from the last write back.
def saved(root: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +j: Nat) -> W.Locals:
  +key : W.Slot = W.Column{8n,1n,W.Word{},W.Unknown{}}
  +nodes : W.Slot = W.Rows{d,16n,W.ReadOnly{key},xs}
  +types : W.Slot = W.Rows{e,16n,W.Column{0n,0n,W.Word{},key},o}
  +links : W.Slot = W.Header{h,nodes}
  +marks : W.Slot = W.Header{a,types}
  +p = owner(xs,o,r,d,h,e,a)
  +node = K.cell(ys,j,0n)
  W.SetAt{7n,W.Long{j},W.SetAt{3n,p,W.SetAt{6n,W.Long{K.cell(xs,node,1n)},W.SetAt{7n,nodes,W.SetAt{3n,links,
    W.SetAt{6n,W.Long{node},W.SetAt{7n,W.Long{j},W.SetAt{6n,types,W.SetAt{5n,marks,
    W.SetAt{6n,W.Long{K.cell(ys,j,1n)},W.SetAt{6n,types,W.SetAt{5n,marks,
    args(root,p,j)}}}}}}}}}}}}

def into(r: K.Reply, ls: W.Locals) -> W.Flow:
  match r:
    case K.Failed{}: W.Trap{}
    case K.Found{b,ys}: W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},state(ys)}

def choice(child: W.Code, visits: Nat) -> W.Code:
  C.take(1n,after(child,visits),W.End{})

def storing() -> W.Code:
  +whole = C.body(T.descent_body())
  C.after(1n+call_site(whole),whole)

def bound(r: K.Reply, ls: W.Locals) -> {bind(end(r),ls) == into(r,ls) : W.Flow}:
  match r:
    case K.Failed{}: {==}
    case K.Found{b,ys}: {==}

def left(r: K.Reply, +ls: W.Locals) -> {F.path(W.leave(into(r,ls))) == into(r,ls) : W.Flow}:
  match r:
    case K.Failed{}: {==}
    case K.Found{b,ys}: {==}

# What the caller sees of a call whose result is r.
def returns(+f: W.Flow, +ls: W.Locals, +r: K.Reply, +m: Nat, ok: {finish(f) == end(r) : W.Flow}) ->
  {F.path(W.leave(W.exec(W.End{},W.resume(f,ls),m))) == into(r,ls) : W.Flow}:
  +back = W.resume(f,ls)
  %left(r,ls) : {F.path(W.leave(W.exec(W.End{},back,m))) == _ : W.Flow}
  %bound(r,ls) : {F.path(W.leave(W.exec(W.End{},back,m))) == F.path(W.leave(_)) : W.Flow}
  %ok : {F.path(W.leave(W.exec(W.End{},back,m))) == F.path(W.leave(bind(_,ls))) : W.Flow}
  %resumed(f,ls) : {F.path(W.leave(W.exec(W.End{},back,m))) == F.path(W.leave(_)) : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},back,m),back,F.end_limit(back,m,W.scratch(),10n)) :
    {F.path(W.leave(_)) == F.path(W.leave(F.path(back))) : W.Flow}
  F.leaving(back)

def ready(+root: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat,
          +j: Nat, second: Bool) -> W.Flow:
  W.Run{saved(root,xs,ys,o,r,d,h,e,a,j),W.Push{W.Flag{second},W.EmptyStack{}},state(ys)}

def called(+root: Bool, +child: W.Code, +visits: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat,
           +e: Nat, +a: Nat, +j: Nat, +m: Nat, +second: Bool, +reply: K.Reply,
           ok: {finish(W.exec(child,start(False{},owner(xs,o,r,d,h,e,a),ys,K.cell(xs,K.cell(ys,j,0n),1n)),m)) == end(reply) : W.Flow}) ->
  {F.path(W.exec(choice(child,visits),ready(root,xs,ys,o,r,d,h,e,a,j,second),m)) ==
   into(Bool.pick(K.Reply,second,K.Found{True{},ys},reply),saved(root,xs,ys,o,r,d,h,e,a,j)) : W.Flow}:
  match root second:
    case True{} True{}: {==}
    case False{} True{}: {==}
    case True{} False{}: returns(W.exec(child,start(False{},owner(xs,o,r,d,h,e,a),ys,K.cell(xs,K.cell(ys,j,0n),1n)),m),
      saved(True{},xs,ys,o,r,d,h,e,a,j),reply,m,ok)
    case False{} False{}: returns(W.exec(child,start(False{},owner(xs,o,r,d,h,e,a),ys,K.cell(xs,K.cell(ys,j,0n),1n)),m),
      saved(False{},xs,ys,o,r,d,h,e,a,j),reply,m,ok)

# The answer goes into the row that the caller read at the start.
def stored(+b: Cmp, r: K.Reply, j: Nat) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(b),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(b),end(K.publish(r,j)),W.Trap{}))

def nothing(b: Cmp) ->
  {Bool.pick(W.Flow,Cmp.is_ge(b),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(b),W.Trap{},W.Trap{})) == W.Trap{} : W.Flow}:
  match b:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def guard(+b: Cmp, x: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(b),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(b),x,W.Trap{}))

def guarded(b: Cmp, x: W.Flow) -> {project(guard(b,x)) == guard(b,project(x)) : W.Flow}:
  match b:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def closing(+root: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +j: Nat, +v: Bool) -> W.Locals:
  +row : W.Slot = W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}
  +types : W.Slot = W.Rows{e,16n,row,o}
  +marks : W.Slot = W.Header{a,types}
  +first : W.Locals = W.SetAt{6n,W.Long{1n},W.SetAt{5n,W.Flag{v},saved(root,xs,ys,o,r,d,h,e,a,j)}}
  W.SetAt{2n,W.Flag{v},W.SetAt{4n,W.Flag{v},W.SetAt{3n,W.Existing{j,W.RowData{16n,row},8n},W.SetAt{8n,types,W.SetAt{3n,marks,
    Bool.pick(W.Locals,v,W.SetAt{6n,W.Long{2n},first},first)}}}}}

def store(+root: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +j: Nat, +m: Nat, +reply: K.Reply) ->
  {out(W.exec(storing(),into(reply,saved(root,xs,ys,o,r,d,h,e,a,j)),m),m) == stored(Nat.cmp(j,S.rows(o)),reply,j) : W.Flow}:
  match root reply:
    case _ K.Failed{}: Equal.sym(W.Flow,stored(Nat.cmp(j,S.rows(o)),K.Failed{},j),W.Trap{},nothing(Nat.cmp(j,S.rows(o))))
    case True{} K.Found{True{},zs}: guarded(Nat.cmp(j,S.rows(o)),W.Run{closing(True{},xs,ys,o,r,d,h,e,a,j,True{}),W.Push{W.Flag{True{}},W.EmptyStack{}},
      state(S.replaced(zs,j,1n,K.code(True{})))})
    case True{} K.Found{False{},zs}: guarded(Nat.cmp(j,S.rows(o)),W.Run{closing(True{},xs,ys,o,r,d,h,e,a,j,False{}),W.Push{W.Flag{False{}},W.EmptyStack{}},
      state(S.replaced(zs,j,1n,K.code(False{})))})
    case False{} K.Found{True{},zs}: guarded(Nat.cmp(j,S.rows(o)),W.Run{closing(False{},xs,ys,o,r,d,h,e,a,j,True{}),W.Push{W.Flag{True{}},W.EmptyStack{}},
      state(S.replaced(zs,j,1n,K.code(True{})))})
    case False{} K.Found{False{},zs}: guarded(Nat.cmp(j,S.rows(o)),W.Run{closing(False{},xs,ys,o,r,d,h,e,a,j,False{}),W.Push{W.Flag{False{}},W.EmptyStack{}},
      state(S.replaced(zs,j,1n,K.code(False{})))})

# Every path through the code before the call.
def head(+b: Cmp, fresh: Cmp, first: Cmp, a: Cmp, hit: W.Flow, none: W.Flow, go: W.Flow) -> W.Flow:
  guard(b,Bool.pick(W.Flow,Cmp.is_eq(fresh),Bool.pick(W.Flow,Cmp.is_lt(b),Bool.pick(W.Flow,Cmp.is_ge(first),
    guard(a,go),guard(b,none)),W.Trap{}),hit))

def found(+root: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +j: Nat) -> W.Flow:
  +row : W.Slot = W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}
  +types : W.Slot = W.Rows{e,16n,row,o}
  +marks : W.Slot = W.Header{a,types}
  +p = owner(xs,o,r,d,h,e,a)
  W.Jump{0n,W.SetAt{2n,W.Flag{Cmp.is_eq(Nat.cmp(K.cell(ys,j,1n),2n))},W.SetAt{6n,W.Long{K.cell(ys,j,1n)},W.SetAt{6n,types,W.SetAt{5n,marks,args(root,p,j)}}}},state(ys)}

def absent(+root: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +j: Nat) -> W.Flow:
  +row : W.Slot = W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}
  +types : W.Slot = W.Rows{e,16n,row,o}
  +marks : W.Slot = W.Header{a,types}
  +p = owner(xs,o,r,d,h,e,a)
  W.Jump{0n,W.SetAt{2n,W.Flag{True{}},W.SetAt{3n,W.Flag{True{}},W.SetAt{7n,W.Long{2n},W.SetAt{5n,W.Existing{j,W.RowData{16n,row},8n},W.SetAt{9n,types,W.SetAt{5n,marks,W.SetAt{8n,W.Long{2n},W.SetAt{8n,W.Long{1n},W.SetAt{7n,W.Long{j},W.SetAt{5n,p,W.SetAt{6n,W.Long{K.cell(ys,j,0n)},W.SetAt{7n,W.Long{j},W.SetAt{6n,types,W.SetAt{5n,marks,W.SetAt{6n,W.Long{K.cell(ys,j,1n)},W.SetAt{6n,types,W.SetAt{5n,marks,args(root,p,j)}}}}}}}}}}}}}}}}},
    state(S.replaced(ys,j,1n,2n))}

def next(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> Nat:
  K.cell(xs,K.cell(ys,j,0n),1n)

def entered(+root: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +j: Nat, +m: Nat) ->
  {F.path(W.exec(before(),start(root,owner(xs,o,r,d,h,e,a),ys,j),m)) ==
   head(Nat.cmp(j,S.rows(o)),Nat.cmp(K.cell(ys,j,1n),0n),Z.compare(K.cell(ys,j,0n),0n),Nat.cmp(K.cell(ys,j,0n),S.rows(xs)),
     found(root,xs,ys,o,r,d,h,e,a,j),absent(root,xs,ys,o,r,d,h,e,a,j),ready(root,xs,ys,o,r,d,h,e,a,j,Cmp.is_lt(Z.compare(next(xs,ys,j),0n)))) : W.Flow}:
  match root:
    case True{}: {==}
    case False{}: {==}

def continued(+child: W.Code, +visits: Nat, +m: Nat, b: Cmp, fresh: Cmp, first: Cmp, a: Cmp, hit: W.Flow, none: W.Flow, go: W.Flow) ->
  {out(W.exec(after(child,visits),head(b,fresh,first,a,hit,none,go),m),m) ==
   head(b,fresh,first,a,out(W.exec(after(child,visits),hit,m),m),out(W.exec(after(child,visits),none,m),m),
     out(W.exec(after(child,visits),go,m),m)) : W.Flow}:
  match b fresh first a:
    case EQ{} _ _ _: {==}
    case GT{} _ _ _: {==}
    case LT{} LT{} _ _: {==}
    case LT{} GT{} _ _: {==}
    case LT{} EQ{} LT{} _: {==}
    case LT{} EQ{} EQ{} LT{}: {==}
    case LT{} EQ{} EQ{} EQ{}: {==}
    case LT{} EQ{} EQ{} GT{}: {==}
    case LT{} EQ{} GT{} LT{}: {==}
    case LT{} EQ{} GT{} EQ{}: {==}
    case LT{} EQ{} GT{} GT{}: {==}

def finished(b: Cmp, fresh: Cmp, first: Cmp, a: Cmp, second: Bool, hit: K.Reply, none: K.Reply, empty: K.Reply, tail: K.Reply, +i: Nat) ->
  {head(b,fresh,first,a,end(hit),end(none),stored(b,Bool.pick(K.Reply,second,empty,tail),i)) ==
   end(K.round(Cmp.is_lt(b),Cmp.is_eq(fresh),hit,Cmp.is_lt(first),none,Cmp.is_lt(a),second,empty,tail,i)) : W.Flow}:
  match b fresh first a:
    case EQ{} _ _ _: {==}
    case GT{} _ _ _: {==}
    case LT{} LT{} _ _: {==}
    case LT{} GT{} _ _: {==}
    case LT{} EQ{} LT{} _: {==}
    case LT{} EQ{} EQ{} LT{}: {==}
    case LT{} EQ{} EQ{} EQ{}: {==}
    case LT{} EQ{} EQ{} GT{}: {==}
    case LT{} EQ{} GT{} LT{}: {==}
    case LT{} EQ{} GT{} EQ{}: {==}
    case LT{} EQ{} GT{} GT{}: {==}

# The call and the write after it, for a call whose result is already known.
def caller(+root: Bool, +child: W.Code, +visits: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat,
           +e: Nat, +a: Nat, +j: Nat, +m: Nat, +second: Bool, +reply: K.Reply,
           ok: {finish(W.exec(child,start(False{},owner(xs,o,r,d,h,e,a),ys,next(xs,ys,j)),m)) == end(reply) : W.Flow}) ->
  {out(W.exec(after(child,visits),ready(root,xs,ys,o,r,d,h,e,a,j,second),m),m) ==
   stored(Nat.cmp(j,S.rows(o)),Bool.pick(K.Reply,second,K.Found{True{},ys},reply),j) : W.Flow}:
  +entry = ready(root,xs,ys,o,r,d,h,e,a,j,second)
  +first = W.exec(choice(child,visits),entry,m)
  +rest = storing()
  +whole = out(W.exec(after(child,visits),entry,m),m)
  +answer = Bool.pick(K.Reply,second,K.Found{True{},ys},reply)
  %store(root,xs,ys,o,r,d,h,e,a,j,m,answer) : {whole == _ : W.Flow}
  %called(root,child,visits,xs,ys,o,r,d,h,e,a,j,m,second,reply,ok) : {whole == out(W.exec(rest,_,m),m) : W.Flow}
  %Equal.sym(W.Flow,out(W.exec(rest,F.path(first),m),m),out(F.path(W.exec(rest,F.path(first),m)),m),answered(W.exec(rest,F.path(first),m),m)) :
    {whole == _ : W.Flow}
  %F.through(rest,first,m) : {whole == out(_,m) : W.Flow}
  %answered(W.exec(rest,first,m),m) : {whole == _ : W.Flow}
  %J.compose(J.prefix(choice(child,visits)),rest,entry,m) : {whole == out(_,m) : W.Flow}
  {==}

def round(+root: Bool, +child: W.Code, +visits: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat,
          +e: Nat, +a: Nat, +j: Nat, +m: Nat, +reply: K.Reply, +same: {S.rows(o) == S.rows(ys) : Nat},
          ok: {finish(W.exec(child,start(False{},owner(xs,o,r,d,h,e,a),ys,next(xs,ys,j)),m)) == end(reply) : W.Flow}) ->
  {finish(W.exec(linked(child,visits),start(root,owner(xs,o,r,d,h,e,a),ys,j),m)) ==
   end(K.round(Nat.is_lt(j,S.rows(ys)),Nat.is_eq(K.cell(ys,j,1n),0n),K.Found{Nat.is_eq(K.cell(ys,j,1n),2n),ys},
     Cmp.is_lt(Z.compare(K.cell(ys,j,0n),0n)),K.cached(True{},ys,j),Nat.is_lt(K.cell(ys,j,0n),S.rows(xs)),
     Cmp.is_lt(Z.compare(next(xs,ys,j),0n)),K.Found{True{},ys},reply,j)) : W.Flow}:
  +whole = finish(W.exec(linked(child,visits),start(root,owner(xs,o,r,d,h,e,a),ys,j),m))
  +b = Nat.cmp(j,S.rows(o))
  +fresh = Nat.cmp(K.cell(ys,j,1n),0n)
  +first = Z.compare(K.cell(ys,j,0n),0n)
  +inner = Nat.cmp(K.cell(ys,j,0n),S.rows(xs))
  +second = Cmp.is_lt(Z.compare(next(xs,ys,j),0n))
  +hit : K.Reply = K.Found{Nat.is_eq(K.cell(ys,j,1n),2n),ys}
  +none = K.cached(True{},ys,j)
  %same : {whole == end(K.round(Nat.is_lt(j,_),Nat.is_eq(K.cell(ys,j,1n),0n),hit,Cmp.is_lt(first),none,Cmp.is_lt(inner),second,K.Found{True{},ys},reply,j)) : W.Flow}
  %finished(b,fresh,first,inner,second,hit,none,K.Found{True{},ys},reply,j) : {whole == _ : W.Flow}
  %caller(root,child,visits,xs,ys,o,r,d,h,e,a,j,m,second,reply,ok) : {whole == head(b,fresh,first,inner,end(hit),end(none),_) : W.Flow}
  %continued(child,visits,m,b,fresh,first,inner,found(root,xs,ys,o,r,d,h,e,a,j),absent(root,xs,ys,o,r,d,h,e,a,j),
    ready(root,xs,ys,o,r,d,h,e,a,j,second)) : {whole == _ : W.Flow}
  %entered(root,xs,ys,o,r,d,h,e,a,j,m) : {whole == out(W.exec(after(child,visits),_,m),m) : W.Flow}
  split(root,child,visits,owner(xs,o,r,d,h,e,a),ys,j,m)

# The record still names the rows of its first visit, o. A call can have
# replaced them by ys, which has as many rows.
def deep(n: Nat, +root: Bool, +visits: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: List<&2,List<&2,Nat>>, +r: Nat, +d: Nat, +h: Nat,
         +e: Nat, +a: Nat, +j: Nat, +m: Nat, +same: {S.rows(o) == S.rows(ys) : Nat}) ->
  {finish(W.exec(W.descend(n,visits,T.descent_index(),T.descent_body()),start(root,owner(xs,o,r,d,h,e,a),ys,j),m)) == end(K.search(n,xs,ys,j)) : W.Flow}:
  match n:
    case 0n: {==}
    case 1n+ +k: round(root,W.descend(k,visits,T.descent_index(),T.descent_body()),visits,xs,ys,o,r,d,h,e,a,j,m,K.search(k,xs,ys,next(xs,ys,j)),same,
      deep(k,False{},visits,xs,ys,o,r,d,h,e,a,next(xs,ys,j),m,same))

def observe(f: W.Flow, key: Nat, record: S.Value) -> S.Value:
  match f:
    case W.Run{ls,s,st}: W.revision_value(s,st,key,record)
    case _: S.Fault{}

def shown(f: W.Flow, +key: Nat, +record: S.Value) -> {W.revision_result(f,key,record) == observe(finish(f),key,record) : S.Value}:
  match f:
    case W.Fork{True{},x,y}: shown(x,key,record)
    case W.Fork{False{},x,y}: shown(y,key,record)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def outcome(r: K.Reply, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) ->
  {observe(end(r),1n,S.Good{K.owner(xs,ys)}) == K.value(xs,r) : S.Value}:
  match r:
    case K.Failed{}: {==}
    case K.Found{b,zs}: {==}
