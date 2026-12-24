import Base
import ./CodeSplit.bend as A
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The five searches of the optimized body, already linked. Every proof
# about the body keeps them opaque and uses only their replies.
type Kit is Data:
  Linked{run: W.Code,size: W.Code,storage: W.Code,region: W.Code,relative: W.Code}

def same(+i: W.Immediate,j: W.Immediate,yes: W.Code,no: W.Code) -> W.Code:
  Bool.pick(W.Code,W.same_index(i,j),yes,no)

def run(k: Kit) -> W.Code:
  match k:
    case Linked{c,_,_,_,_}: c

def size(k: Kit) -> W.Code:
  match k:
    case Linked{_,c,_,_,_}: c

def storage(k: Kit) -> W.Code:
  match k:
    case Linked{_,_,c,_,_}: c

def region(k: Kit) -> W.Code:
  match k:
    case Linked{_,_,_,c,_}: c

def relative(k: Kit) -> W.Code:
  match k:
    case Linked{_,_,_,_,c}: c

def callee(+i: W.Immediate,+k: Kit,child: W.Code,other: W.Code) -> W.Code:
  same(i,T.cc_self_run_index(),run(k),same(i,T.cc_size_class_index(),size(k),
    same(i,T.cc_fixed_storage_index(),storage(k),same(i,T.cc_region_width_index(),region(k),
      same(i,T.cc_relative_fields_index(),relative(k),same(i,T.cc_relative_tail_struct_index(),child,other))))))

# Put a body below each call and leave all other instructions alone.
def fill(c: W.Code,+k: Kit,+child: W.Code) -> W.Code:
  match c:
    case W.End{}: W.End{}
    case W.Step{i,t}: W.Step{i,fill(t,k,child)}
    case W.Block{b,t}: W.Block{fill(b,k,child),fill(t,k,child)}
    case W.Loop{b,t}: W.Loop{fill(b,k,child),fill(t,k,child)}
    case W.Call{+i,n,b,t}: W.Call{i,n,callee(i,k,child,b),fill(t,k,child)}
    case W.IfVoid{b,t}: W.IfVoid{fill(b,k,child),fill(t,k,child)}
    case W.IfElse{x,y,t}: W.IfElse{fill(x,k,child),fill(y,k,child),fill(t,k,child)}
    case W.If32{x,y,t}: W.If32{fill(x,k,child),fill(y,k,child),fill(t,k,child)}
    case W.If64{x,y,t}: W.If64{fill(x,k,child),fill(y,k,child),fill(t,k,child)}

def source() -> W.Code:
  T.cc_relative_tail_struct_body()

def main() -> W.Code:
  A.body(source())

# The search of one record: tests, nested queries, the fields before the
# tail, and the two questions about links relative to a record.
def search() -> W.Code:
  A.block(46n,main())

def fields() -> W.Code:
  A.block(112n,search())

def ops() -> W.Code:
  A.body(A.block(57n,fields()))

def body(k: Kit) -> W.Code:
  fill(ops(),k,W.End{})

def step(k: Kit,next: W.Code) -> W.Code:
  W.rewind(body(k),next)

def loop(c: W.Code) -> W.Code:
  W.Block{c,W.End{}}

def rest(k: Kit,c: W.Code) -> W.Code:
  +all = fill(fields(),k,W.End{})
  A.swap(57n,all,loop(c))

def inner(+k: Kit,child: W.Code,c: W.Code) -> W.Code:
  +all = fill(search(),k,child)
  A.swap(112n,all,rest(k,c))

def whole(+k: Kit,child: W.Code,c: W.Code) -> W.Code:
  A.swap(0n,source(),A.swap(46n,main(),inner(k,child,c)))

def relink(+k: Kit,+links: Nat,+child: W.Code) ->
  {W.relink_as(fill(source(),k,W.End{}),T.cc_relative_tail_struct_index(),2n,child,links) ==
   whole(k,child,W.unroll(links,body(k))) : W.Code}:
  {==}

# The nested record takes its search from the first visit, so both
# callers of one level share a single budget.
def build(+k: Kit,s: S.Schedule,direct: Bool) -> W.Code:
  match s:
    case S.Query{+fields}: whole(k,build(k,fields,True{}),build(k,fields,False{}))
    case S.Visit{+head,rest}: Bool.pick(W.Code,direct,build(k,head,False{}),step(k,build(k,rest,False{})))
    case _: W.exhausted()

def code(+k: Kit,s: S.Schedule) -> W.Code:
  build(k,s,False{})

def visits(n: Nat,+s: S.Schedule,+k: Kit) -> {code(k,S.passes(n,s)) == W.unroll(n,body(k)) : W.Code}:
  match n:
    case 0n: {==}
    case 1n++n:
      %visits(n,s,k) : {step(k,code(k,S.passes(n,s))) == step(k,_) : W.Code}
      {==}

def linked(depth: Nat,n: Nat,k: Kit) -> W.Code:
  W.descend(depth,1n+n,T.cc_relative_tail_struct_index(),fill(source(),k,W.End{}))

def descent(depth: Nat,+n: Nat,+k: Kit) -> {code(k,S.schedule(depth,1n+n)) == linked(depth,n,k) : W.Code}:
  match depth:
    case 0n: {==}
    case 1n++depth:
      +links : Nat = 1n+n
      +s = S.schedule(depth,links)
      +child = linked(depth,n,k)
      +a = code(k,S.passes(links,s))
      +x = W.unroll(links,body(k))
      %Equal.sym(W.Code,linked(1n+depth,n,k),whole(k,child,x),relink(k,links,child)) : {whole(k,code(k,s),a) == _ : W.Code}
      %descent(depth,n,k) : {whole(k,code(k,s),a) == whole(k,_,x) : W.Code}
      %visits(links,s,k) : {whole(k,code(k,s),a) == whole(k,code(k,s),_) : W.Code}
      {==}
