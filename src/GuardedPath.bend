import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A

# A scan either returns the cursor of the first matching row or an
# existence bit. A negative child is a miss. An out-of-range nonnegative
# child faults. The ViaChild case tests a second row under a guard.
def answer(index: Bool, i: Nat) -> S.Value:
  Bool.pick(S.Value,index,S.word(i),S.bit(True{}))

def absent(index: Bool) -> S.Value:
  Bool.pick(S.Value,index,S.boundary(True{},0n),S.bit(False{}))

def read(neg: Bool, inside: Bool, value: S.Value) -> S.Value:
  Bool.pick(S.Value,neg,S.bit(False{}),S.within(inside,value))

def inspect(+xs: List<&2,List<&2,Nat>>, +i: Nat, test: S.CheckChild, tag: S.Gate) -> S.Value:
  match test:
    case S.DirectChild{}: S.bit(S.follows(tag,i,S.row_at(xs,i)))
    case S.ViaChild{gate,column,narrow}:
      +row = S.row_at(xs,i)
      +j = S.link(narrow,S.cell(row,column))
      Bool.pick(S.Value,S.follows(gate,i,row),
        read(Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),S.bit(S.follows(tag,j,S.row_at(xs,j)))),
        S.bit(False{}))

def probe(+xs: List<&2,List<&2,Nat>>, +i: Nat, test: S.CheckChild, tag: S.Gate) -> S.Value:
  read(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),inspect(xs,i,test,tag))

def step(stop: Bool, inside: Bool, hit: S.Value, +index: Bool, i: Nat, more: S.Value) -> S.Value:
  Bool.pick(S.Value,stop,absent(index),S.within(inside,S.choose(hit,answer(index,i),more)))

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
         +key: Nat, +narrow: Bool, +column: Nat, +small: Bool, +test: S.CheckChild, +tag: S.Gate, +index: Bool) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +row = S.row_at(xs,i)
      step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),
        probe(ys,S.link(small,S.cell(row,column)),test,tag),index,i,
        scan(k,xs,ys,S.link(narrow,S.cell(row,key)),key,narrow,column,small,test,tag,index))

def Total(index: Bool, +v: S.Value) -> Type:
  match index:
    case True{}: (&a:S.Atom -> {v == S.Good{a} : S.Value})
    case False{}: (&b:Bool -> {S.predicate(v) == Some{b} : Maybe<&2,Bool>})

def Bit(+v: S.Value) -> Type:
  (&b:Bool -> {v == S.bit(b) : S.Value})

def via(+gate: Bool, +neg: Bool, +inside: Bool, +hit: Bool,
        ok: A.Truth(Bool.or(Bool.not(gate),Bool.or(neg,inside)))) ->
  Bit(Bool.pick(S.Value,gate,read(neg,inside,S.bit(hit)),S.bit(False{}))):
  match gate neg inside:
    case False{} _ _: (False{},{==})
    case True{} True{} _: (False{},{==})
    case True{} False{} False{}: match ok:
    case True{} False{} True{}: (hit,{==})

def checked(+xs: List<&2,List<&2,Nat>>, +i: Nat, +test: S.CheckChild, +tag: S.Gate,
            ok: A.Truth(S.indirect(test,xs,i))) -> Bit(inspect(xs,i,test,tag)):
  match test:
    case S.DirectChild{}: (S.follows(tag,i,S.row_at(xs,i)),{==})
    case S.ViaChild{gate,column,narrow}:
      +row = S.row_at(xs,i)
      +j = S.link(narrow,S.cell(row,column))
      via(S.follows(gate,i,row),Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),
          S.follows(tag,j,S.row_at(xs,j)),ok)

def valid(+neg: Bool, +inside: Bool, +indirect: Bool, +value: S.Value,
          ok: A.Truth(Bool.or(neg,Bool.and(inside,indirect))), go: A.Truth(indirect) -> Bit(value)) ->
  Bit(read(neg,inside,value)):
  match neg inside:
    case True{} _: (False{},{==})
    case False{} False{}: match ok:
    case False{} True{}: go(ok)

def lookup(+xs: List<&2,List<&2,Nat>>, +i: Nat, +test: S.CheckChild, +tag: S.Gate,
           ok: A.Truth(S.child_valid(test,xs,i))) -> Bit(probe(xs,i,test,tag)):
  valid(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.indirect(test,xs,i),
    inspect(xs,i,test,tag),ok,check => checked(xs,i,test,tag,check))

def missing(+index: Bool) -> Total(index,absent(index)):
  match index:
    case True{}: (S.Limit{True{},0n},{==})
    case False{}: (False{},{==})

def found(+index: Bool, +i: Nat) -> Total(index,answer(index,i)):
  match index:
    case True{}: (S.Word{i},{==})
    case False{}: (True{},{==})

def choose(+index: Bool, +i: Nat, +b: Bool, +v: S.Value, more: Total(index,v)) ->
  Total(index,S.choose(S.bit(b),answer(index,i),v)):
  match b:
    case True{}: found(index,i)
    case False{}: more

def decide(+index: Bool, +i: Nat, +hit: S.Value, +v: S.Value, check: Bit(hit), more: Total(index,v)) ->
  Total(index,S.choose(hit,answer(index,i),v)):
  (b,same) = check
  %Equal.sym(S.Value,hit,S.bit(b),same) : Total(index,S.choose(_,answer(index,i),v))
  choose(index,i,b,v,more)

def advance(+index: Bool, +i: Nat, +hit: S.Value, +v: S.Value, +check: Bool, +more: Bool,
            ok: A.Truth(Bool.and(check,more)), read: A.Truth(check) -> Bit(hit),
            next: A.Truth(more) -> Total(index,v)) ->
  Total(index,S.choose(hit,answer(index,i),v)):
  match check:
    case False{}: match ok:
    case True{}: decide(index,i,hit,v,read(Unit{}),next(ok))

def one(+stop: Bool, +inside: Bool, +hit: S.Value, +index: Bool, +i: Nat, +v: S.Value,
        +check: Bool, +more: Bool, ok: A.Truth(Bool.or(stop,Bool.and(inside,Bool.and(check,more)))),
        read: A.Truth(check) -> Bit(hit), next: A.Truth(more) -> Total(index,v)) ->
  Total(index,step(stop,inside,hit,index,i,v)):
  match stop inside:
    case True{} _: missing(index)
    case False{} False{}: match ok:
    case False{} True{}: advance(index,i,hit,v,check,more,ok,read,next)

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
           +key: Nat, +narrow: Bool, +column: Nat, +small: Bool, +test: S.CheckChild, +tag: S.Gate, +index: Bool,
           ok: A.Truth(S.guarded(n,xs,key,narrow,column,small,ys,test,i))) ->
  Total(index,scan(n,xs,ys,i,key,narrow,column,small,test,tag,index)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +child = S.link(small,S.cell(row,column))
      +j = S.link(narrow,S.cell(row,key))
      one(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),probe(ys,child,test,tag),index,i,
        scan(k,xs,ys,j,key,narrow,column,small,test,tag,index),S.child_valid(test,ys,child),
        S.guarded(k,xs,key,narrow,column,small,ys,test,j),ok,
        proof => lookup(ys,child,test,tag,proof),
        proof => finite(k,xs,ys,j,key,narrow,column,small,test,tag,index,proof))
