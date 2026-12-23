import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./Sequence.bend as Q
import ./RowBranch.bend as J
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow
import ./NumericRange.bend as NR
import ./NumericChoice.bend as NC
import ./NumericState.bend as NS
import ./NumericLoop.bend as NL
import ./NumericMachine.bend as NA

def loop(+call: Bool,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) ->
  {NA.start(call,xs,id,first,ptrs,ls,m) == NR.scan(1n+S.rows(xs),xs,id,NR.field(xs,id),first,first,S.Modulo{m}) : S.Value}:
  +r = NS.program(xs,ptrs)
  +entry = NA.begin(first,NA.locals(r,id,ls))
  +flow = I.run(S.rows(xs),NS.ops(),NS.ready(r,id,first,first,entry),m)
  %NL.walk(call,S.rows(xs),xs,id,first,first,ptrs,entry,m) : {NA.start(call,xs,id,first,ptrs,ls,m) == _ : S.Value}
  %I.ended_with(flow,m,1n+S.rows(xs)) :
    {NA.start(call,xs,id,first,ptrs,ls,m) == NS.finish(call,1n+S.rows(xs),_,m) : S.Value}
  {==}

# The optimizer branches over the returning arm. The flag and
# integer-kind tests use equality where the source tests inequality.
def swap(+flag: Bool,+a: S.Value,+b: S.Value,+x: S.Value,+y: S.Value,
         yes: {a == x : S.Value},no: {b == y : S.Value}) ->
  {S.choose(S.bit(Bool.not(flag)),b,a) == S.choose(S.bit(flag),x,y) : S.Value}:
  match flag:
    case True{}: yes
    case False{}: no

def flip(+flag: Bool,+a: S.Value,+b: S.Value,+x: S.Value,+y: S.Value,
         yes: {a == x : S.Value},no: {b == y : S.Value}) ->
  {S.choose(S.bit(flag),b,a) == S.choose(S.bit(Bool.not(flag)),x,y) : S.Value}:
  match flag:
    case True{}: no
    case False{}: yes

def selects(+id: Nat,+r: List<&2,Nat>,+two: S.Value,+six: S.Value) ->
  {NA.select(id,r,two,six) == NC.choose(id,r,S.choose(S.bit(NC.unsigned(r)),six,two)) : S.Value}:
  +f = Nat.is_eq(S.cell(r,2n),32n)
  +k = Nat.is_eq(S.cell(r,0n),3n)
  +s = Nat.is_eq(S.cell(r,10n),1n)
  +mask = Nat.is_eq(B.masked(64n,S.cell(r,5n),1n),0n)
  +a = S.choose(S.bit(mask),two,six)
  +x = S.choose(S.bit(Bool.not(mask)),six,two)
  +b = S.choose(S.bit(Bool.not(s)),a,S.word(5n))
  +y = S.choose(S.bit(s),S.word(5n),x)
  swap(Nat.is_eq(S.cell(r,0n),4n),
    S.choose(S.bit(Bool.not(f)),S.word(11n),S.word(10n)),S.choose(S.bit(k),b,S.word(id)),
    S.choose(S.bit(f),S.word(10n),S.word(11n)),S.choose(S.bit(Bool.not(k)),S.word(id),y),
    Q.reverse(f,S.word(10n),S.word(11n)),flip(k,S.word(id),b,S.word(id),y,{==},
      swap(s,S.word(5n),a,S.word(5n),x,{==},flip(mask,six,two,six,two,{==},{==}))))

def address(+order: Cmp,+v: S.Value) ->
  {NA.index(order,v) == S.within(Cmp.is_lt(order),v) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def greater(+c: Cmp,+id: Nat,+body: S.Value) ->
  {S.choose(S.bit(Cmp.is_gt(c)),body,S.word(id)) == S.choose(S.bit(Cmp.is_le(c)),S.word(id),body) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def early(+id: Nat,+v: S.Value) -> {NA.early(id,v) == NC.early(id,v) : S.Value}:
  %greater(Z.compare(id,11n),id,v) :
    {NA.early(id,v) == S.choose(S.bit(Cmp.is_lt(Z.compare(id,0n))),S.word(id),_) : S.Value}
  J.sign(Z.compare(id,0n),S.choose(S.bit(Cmp.is_gt(Z.compare(id,11n))),v,S.word(id)),S.word(id))

def open(+call: Bool,+xs: List<&2,List<&2,Nat>>,+id: Nat,+ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) ->
  {NA.open(call,xs,id,ptrs,ls,m) == NC.run(xs,id,S.Modulo{m}) : S.Value}:
  +two = NA.start(call,xs,id,2n,ptrs,ls,m)
  +six = NA.start(call,xs,id,6n,ptrs,ls,m)
  +row = S.row_at(xs,id)
  +inner = NA.select(id,row,two,six)
  +order = Nat.cmp(id,S.rows(xs))
  +ok = Cmp.is_lt(order)
  +flag = S.bit(NC.unsigned(row))
  +scan = NR.scan(1n+S.rows(xs),xs,id,NR.field(xs,id),6n,6n,S.Modulo{m})
  %loop(call,xs,id,2n,ptrs,ls,m) :
    {NA.open(call,xs,id,ptrs,ls,m) == NC.early(id,S.within(ok,NC.choose(id,row,S.choose(flag,scan,_)))) : S.Value}
  %loop(call,xs,id,6n,ptrs,ls,m) :
    {NA.open(call,xs,id,ptrs,ls,m) == NC.early(id,S.within(ok,NC.choose(id,row,S.choose(flag,_,two)))) : S.Value}
  %selects(id,row,two,six) :
    {NA.open(call,xs,id,ptrs,ls,m) == NC.early(id,S.within(ok,_)) : S.Value}
  %address(order,inner) :
    {NA.open(call,xs,id,ptrs,ls,m) == NC.early(id,_) : S.Value}
  early(id,NA.index(order,inner))
