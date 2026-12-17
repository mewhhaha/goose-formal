import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./ListLinks.bend as L
import ./Token.bend as T

# The caller can observe additional scalar fields after overflow.
# The same theorem covers the direct call and its inlined worker path.
def state(xs: List<&2,List<&2,Nat>>, cap: Nat, at: Nat, overflow: Bool, tail: S.Atom) -> S.Atom:
  S.Field{9n,S.Table{xs},S.Field{10n,S.Word{cap},S.Field{11n,S.Word{at},
    S.Field{13n,S.Bit{overflow},tail}}}}

def packed(tag: Nat, index: Nat) -> Nat:
  B.word_or(64n,B.low(64n,B.shift(4n,index)),tag)

def gate(full: Bool, present: Bool, room: Bool) -> S.Value:
  S.choose(S.bit(full),S.bit(True{}),S.choose(S.bit(present),S.bit(room),S.bit(False{})))

def requires(xs: List<&2,List<&2,Nat>>,cap: Nat,+at: Nat) -> S.Value:
  gate(Nat.is_eq(at,cap),Nat.is_lt(at,S.rows(xs)),S.safe(S.Plus{},63n,at,1n))

def decide(full: Bool,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,+tail: S.Atom,v: Nat) -> S.Atom:
  Bool.pick(S.Atom,full,state(xs,cap,at,True{},tail),
    state(S.replaced(xs,at,0n,v),cap,S.sum(64n,at,1n),b,tail))

def result(xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,tail: S.Atom,tag: Nat,index: Nat) -> S.Atom:
  decide(Nat.is_eq(at,cap),xs,cap,at,b,tail,packed(tag,index))

def write(full: Bool,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,+tail: S.Atom,
          rows: S.Value,+next: S.Value) -> S.Value:
  S.choose(S.bit(full),S.Good{state(xs,cap,at,True{},tail)},
    S.chain(S.update(rows,S.Good{state(xs,cap,at,b,tail)},9n),+r => S.update(next,r,11n)))

def source(+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,tail: S.Atom,tag: Nat,index: Nat,
           policy: S.Policy) -> S.Value:
  write(Nat.is_eq(at,cap),xs,cap,at,b,tail,S.set_row(xs,at,0n,packed(tag,index)),
    S.calculate(S.Plus{},False{},policy,S.word(at),S.word(1n)))

def checked(+full: Bool,+present: Bool,+room: Bool,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,
            +b: Bool,+tail: S.Atom,+v: Nat, ok: T.Active(gate(full,present,room))) ->
  {write(full,xs,cap,at,b,tail,S.within(present,S.table(S.replaced(xs,at,0n,v))),
    S.checked(room,S.sum(64n,at,1n))) == S.Good{decide(full,xs,cap,at,b,tail,v)} : S.Value}:
  match full present room:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: match ok:
    case False{} False{} _: match ok:

def correct(+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+tail: S.Atom,+tag: Nat,+index: Nat,
            ok: {requires(xs,cap,at) == S.bit(True{}) : S.Value}) ->
  {source(xs,cap,at,b,tail,tag,index,S.Exact{}) ==
    S.Good{result(xs,cap,at,b,tail,tag,index)} : S.Value}:
  +full = Nat.is_eq(at,cap)
  +room = S.safe(S.Plus{},63n,at,1n)
  +v = packed(tag,index)
  +next = S.checked(room,S.sum(64n,at,1n))
  %Equal.sym(S.Value,S.set_row(xs,at,0n,v),S.within(Nat.is_lt(at,S.rows(xs)),S.table(S.replaced(xs,at,0n,v))),
    L.edit(xs,at,0n,v)) : {write(full,xs,cap,at,b,tail,_,next) == S.Good{decide(full,xs,cap,at,b,tail,v)} : S.Value}
  checked(full,Nat.is_lt(at,S.rows(xs)),room,xs,cap,at,b,tail,v,T.yes(requires(xs,cap,at),ok))
