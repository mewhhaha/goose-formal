import Base
import ./Semantics.bend as S
import ./WireGet.bend as Get
import ./WireConst.bend as Const
import ./WireOp.bend as Op
import ./WireSet.bend as Put
import ./WireTarget.bend as T
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as P

# The result of an access has two outputs. Reborrow only its code,
# materializing the appended bytes before the next independent call.
def write(events: S.Atom, value: S.Value) -> S.Value:
  match value:
    case S.Good{S.Buffer{prefix,more}}: S.Good{S.Pair{events,S.Buffer{prefix,more}}}
    case _: S.Fault{}

def constant(v: S.Value, amount: Nat, wide: Bool) -> S.Value:
  match v:
    case S.Good{S.Pair{events,S.Buffer{prefix,more}}}:
      write(events,Const.run(S.concat(prefix,more),amount,wide))
    case _: S.Fault{}

def add(v: S.Value, wide: Bool) -> S.Value:
  match v:
    case S.Good{S.Pair{events,S.Buffer{prefix,more}}}:
      write(events,Op.run(S.concat(prefix,more),106n,wide))
    case _: S.Fault{}

def store(v: S.Value, enabled: Bool, params: Nat, cursor: Nat) -> S.Value:
  match v:
    case S.Good{S.Pair{S.Table{events},S.Buffer{prefix,more}}}:
      Put.run(events,enabled,S.concat(prefix,more),params,cursor)
    case _: S.Fault{}

# Concrete composition of the four extracted models. At the two
# access sites, 2 and 8 fit i32 and the cursor is local 7.
def sample(+enabled: Bool,+wide: Bool) -> S.Value:
  v = Get.run([[0n,5n,32n]],enabled,[32n,5n],5n,7n)
  store(add(constant(v,64n,wide),wide),enabled,5n,7n)

def expected(enabled: Bool,+wide: Bool) -> S.Value:
  rows = Bool.pick(List<&2,List<&2,Nat>>,enabled,
    [[0n,5n,32n],[2n,7n,32n],[8n,7n,33n]],[[0n,5n,32n]])
  code : List<&2,Nat> = [32n,5n,32n,7n,Bool.pick(Nat,wide,66n,65n),192n,0n,Bool.pick(Nat,wide,124n,106n)]
  S.Good{S.Pair{S.Table{rows},S.Buffer{code,[33n,7n]}}}

def witness(+enabled: Bool,+wide: Bool) ->
  {sample(enabled,wide) == expected(enabled,wide) : S.Value}:
  match enabled wide:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# Select argument preparation only. The four callee bodies are opaque.
# The pointer resolver in both interior cuts is the actual linked body.
def frame(owner: W.Slot,cursor: Nat,amount: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{amount},W.SetAt{1n,W.Long{cursor},W.SetAt{0n,owner,W.BaseLocals{}}}}

def start(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def args(ls: W.Locals,dst: W.Slot,arg: Nat) -> W.Flow:
  W.Run{ls,W.Push{W.Long{arg},W.Push{dst,W.EmptyStack{}}},W.Plain{W.Saved{}}}

def cut(c: W.Code,skip: Nat,take: Nat,ls: W.Locals) -> W.Flow:
  P.path(W.exec(A.take(take,A.after(skip,A.body(c)),W.End{}),start(ls),0n))

# Bind the ordered calls independently of argument projection. The
# resolver calls are inside the two field cuts, never counted as writers.
def edge(code: W.Code,k: Nat) -> W.Code:
  A.take(1n,A.after(k,A.body(code)),W.End{})

def order(+a: W.Code,+b: W.Code,+c: W.Code,+d: W.Code) -> Type:
  +code = T.code(a,b,c,d)
  {edge(code,2n) == W.Call{W.Groups{101n,14n},2n,a,W.End{}} : W.Code} &
  {edge(code,14n) == W.Call{W.Groups{106n,14n},2n,b,W.End{}} : W.Code} &
  {edge(code,26n) == W.Call{W.Groups{107n,14n},2n,c,W.End{}} : W.Code} &
  {edge(code,29n) == W.Call{W.Groups{102n,14n},2n,d,W.End{}} : W.Code}

def sites(+a: W.Code,+b: W.Code,+c: W.Code,+d: W.Code) -> order(a,b,c,d):
  ({==},{==},{==},{==})

def same_owner(+code: W.Code,+p: W.Slot,+i: Nat,+n: Nat) -> Type:
  +ls = frame(p,i,n)
  {cut(code,0n,2n,ls) == args(ls,p,i) : W.Flow} &
  {cut(code,27n,2n,ls) == args(ls,p,i) : W.Flow}

def access(+a: W.Code,+b: W.Code,+c: W.Code,+d: W.Code,+r: Nat,+cells: W.Slot,+i: Nat,+n: Nat) ->
  same_owner(T.code(a,b,c,d),W.Record{r,0n,cells},i,n):
  ({==},{==})

def owner(r: Nat,out: W.Slot) -> W.Slot:
  W.Record{r,0n,W.Cell{5n,out,W.Unknown{}}}

def field(+a: W.Code,+b: W.Code,+c: W.Code,+d: W.Code,+r: Nat,+h: Nat,
          +xs: List<&2,Nat>,+room: Nat,+i: Nat,+n: Nat) -> Type:
  +out : W.Slot = W.Output{h,xs,room,W.Unknown{}}
  +ls = frame(owner(r,out),i,n)
  {cut(T.code(a,b,c,d),3n,11n,ls) == args(ls,out,n) : W.Flow} &
  {cut(T.code(a,b,c,d),15n,11n,ls) == args(ls,out,106n) : W.Flow}

def borrowed(+a: W.Code,+b: W.Code,+c: W.Code,+d: W.Code,+r: Nat,+h: Nat,
             +xs: List<&2,Nat>,+room: Nat,+i: Nat,+n: Nat) ->
  field(a,b,c,d,r,h,xs,room,i,n):
  ({==},{==})
