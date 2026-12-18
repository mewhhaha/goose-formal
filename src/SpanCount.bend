import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Positive.bend as P
import ./Residue.bend as R
import ./Threshold.bend as Th
import ./RowRange.bend as D
import ./RowBound.bend as H
import ./SpanInput.bend as F
import ./SpanRead.bend as Read

def length(+task: F.Task) ->
  {F.length(F.input(task)) == S.word(F.size(task)) : S.Value}:
  match task:
    case F.Specs{a,b}: {==}
    case F.Pattern{buf,at,pat}: {==}

def small(+k: Nat,+end: Nat,ok: {Bool.not(Z.high(k,end)) == True{} : Bool}) ->
  Z.Below(end,Z.weight(k)):
  P.below(k,end,%Equal.sym(Bool,Bool.not(Z.high(k,end)),True{},ok) :
    {S.bit(_) == S.bit(True{}) : S.Value} {==})

def before(+k: Nat, +i: Nat, +limit: Nat, packed: {Nat.add(1n+k,i) == limit : Nat}) ->
  {Nat.is_lt(i,limit) == True{} : Bool}:
  %packed : {Nat.is_lt(i,_) == True{} : Bool}
  %A.swap(i,1n+k) : {Nat.is_lt(i,_) == True{} : Bool}
  R.more(i,k)

def test(+task: F.Task,+i: Nat) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},S.word(i),F.length(F.input(task)))

def gate(+task: F.Task, +i: Nat, +ok: {Bool.not(Z.high(63n,F.size(task))) == True{} : Bool},
         current: Z.Below(i,Z.weight(63n))) ->
  {test(task,i) == S.bit(Nat.is_lt(i,F.size(task))) : S.Value}:
  +n = F.size(task)
  %Equal.sym(S.Value,F.length(F.input(task)),S.word(n),length(task)) :
    {S.binary(S.SignedLt{},S.Exact{},S.word(i),_) == S.bit(Nat.is_lt(i,n)) : S.Value}
  %D.same(True{},i,n,current,small(63n,n,ok)) :
    {S.bit(Cmp.is_lt(Z.compare(i,n))) == S.bit(Cmp.is_lt(_)) : S.Value}
  {==}

def finish(+task: F.Task,+i: Nat,+ok: {Bool.not(Z.high(63n,F.size(task))) == True{} : Bool},
           +limit: {i == F.size(task) : Nat}) -> {test(task,i) == S.bit(False{}) : S.Value}:
  +n = F.size(task)
  %Equal.sym(Nat,i,n,limit) : {test(task,_) == S.bit(False{}) : S.Value}
  %Equal.sym(S.Value,test(task,n),S.bit(Nat.is_lt(n,n)),gate(task,n,ok,small(63n,n,ok))) :
    {_ == S.bit(False{}) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(n,n),False{},R.same(n)) : {S.bit(_) == S.bit(False{}) : S.Value} {==}

def live(+task: F.Task, +i: Nat, +ok: {Bool.not(Z.high(63n,F.size(task))) == True{} : Bool},
         +inside: {Nat.is_lt(i,F.size(task)) == True{} : Bool}) -> {test(task,i) == S.bit(True{}) : S.Value}:
  +n = F.size(task)
  +w = Z.weight(63n)
  fit = Th.grow(i,n,w,H.less(i,n,inside),A.weaken(n,w,small(63n,n,ok)))
  %inside : {test(task,i) == S.bit(_) : S.Value} gate(task,i,ok,fit)

def passed(+b: Bool,+rest: Bool) ->
  {S.choose(S.bit(Bool.not(b)),S.bit(False{}),S.bit(rest)) == S.bit(Bool.and(b,rest)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def scan(n: Nat, +task: F.Task, i: S.Value) -> S.Value:
  F.run(n,F.input(task),i,S.Exact{})

def advance(+k: Nat,+i: Nat,+task: F.Task,+v: S.Value,+rest: Bool,
            +incr: {v == S.word(1n+i) : S.Value},
            ih: {scan(1n+k,task,S.word(1n+i)) == S.bit(rest) : S.Value}) ->
  {S.seq(v,scan(1n+k,task,v)) == S.bit(rest) : S.Value}:
  %Equal.sym(S.Value,v,S.word(1n+i),incr) : {S.seq(_,scan(1n+k,task,v)) == S.bit(rest) : S.Value}
  %Equal.sym(S.Value,v,S.word(1n+i),incr) : {scan(1n+k,task,_) == S.bit(rest) : S.Value} ih

def decide(+gate: S.Value,+check: S.Value,+tail: S.Value,+hit: Bool,+rest: Bool,
           open: {gate == S.bit(True{}) : S.Value},
           read: {check == S.bit(Bool.not(hit)) : S.Value},
           after: {tail == S.bit(rest) : S.Value}) ->
  {S.choose(gate,S.choose(check,S.bit(False{}),tail),S.bit(True{})) == S.bit(Bool.and(hit,rest)) : S.Value}:
  +res = S.bit(Bool.and(hit,rest))
  %Equal.sym(S.Value,gate,S.bit(True{}),open) :
    {S.choose(_,S.choose(check,S.bit(False{}),tail),S.bit(True{})) == res : S.Value}
  %Equal.sym(S.Value,check,S.bit(Bool.not(hit)),read) :
    {S.choose(_,S.bit(False{}),tail) == res : S.Value}
  %Equal.sym(S.Value,tail,S.bit(rest),after) :
    {S.choose(S.bit(Bool.not(hit)),S.bit(False{}),_) == res : S.Value}
  passed(hit,rest)

def checked(n: Nat, +i: Nat, +task: F.Task, +ok: {Read.admitted(task) == True{} : Bool},
            +clear: {Bool.not(Z.high(63n,F.size(task))) == True{} : Bool},
            +packed: {Nat.add(n,i) == F.size(task) : Nat}) ->
  {scan(1n+n,task,S.word(i)) == S.bit(F.all(n,i,task)) : S.Value}:
  match n:
    case 0n:
      +left = F.load(F.input(task),S.word(i),S.Exact{})
      +tail = S.seq(D.increment(S.Exact{},i),S.Fault{})
      %Equal.sym(S.Value,test(task,i),S.bit(False{}),finish(task,i,clear,packed)) :
        {S.choose(_,S.choose(left,S.bit(False{}),tail),S.bit(True{})) == S.bit(True{}) : S.Value}
      {==}
    case 1n+ +k:
      +limit = F.size(task)
      +inside = before(k,i,limit,packed)
      +incr = D.increment(S.Exact{},i)
      +rest = F.all(k,1n+i,task)
      fit = H.room(Z.weight(63n),i,limit,inside,small(63n,limit,clear))
      after = checked(k,1n+i,task,ok,clear,Equal.trans(Nat,Nat.add(k,1n+i),1n+Nat.add(k,i),limit,A.right_succ(k,i),packed))
      decide(test(task,i),F.load(F.input(task),S.word(i),S.Exact{}),
        S.seq(incr,scan(1n+k,task,incr)),F.equal(task,i),rest,live(task,i,clear,inside),
        Read.exact(task,i,ok,inside),advance(k,i,task,incr,rest,H.one(i,fit),after))

def all(+task: F.Task, ok: {Read.admitted(task) == True{} : Bool},
        small: {Bool.not(Z.high(63n,F.size(task))) == True{} : Bool}) ->
  {scan(1n+F.size(task),task,S.word(0n)) == S.bit(F.all(F.size(task),0n,task)) : S.Value}:
  checked(F.size(task),0n,task,ok,small,A.right_zero(F.size(task)))
