import Base
import ./Bits.bend as B
import ./NodeLinks.bend as J
import ./Semantics.bend as S
import ./NodeWrites.bend as N

# Slot 4 contains the nodes table. The other fields are still present
# in the caller's record after each update, including on nested calls.
def owner(data: S.Atom, more: S.Atom) -> S.Value:
  S.Good{S.Field{4n,data,more}}

def next(edits: List<&2,N.Edit>, i: S.Value, old: S.Atom, more: S.Atom, value: S.Value) -> S.Value:
  S.chain(S.update(value,owner(old,more),4n),+p => N.edits(edits,i,p))

def proceed(+edits: List<&2,N.Edit>, +i: S.Value, +old: S.Atom, +more: S.Atom, +v: S.Value,
            later: @+data:S.Atom -> {N.edits(edits,i,owner(data,more)) == N.edits(edits,i,owner(data,S.EmptyRecord{})) : S.Value}) ->
  {next(edits,i,old,more,v) == next(edits,i,old,S.EmptyRecord{},v) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{x}: later(x)

def separate(+edits: List<&2,N.Edit>, +i: S.Value, +old: S.Atom, +more: S.Atom) ->
  {N.edits(edits,i,owner(old,more)) == N.edits(edits,i,owner(old,S.EmptyRecord{})) : S.Value}:
  match edits:
    case Nil{}: {==}
    case N.Write{c,v} <> +rest:
      change = S.apply(~S.pair,i,S.apply(~S.pair,S.word(c),v))
      updated = S.apply(~S.revise,S.Good{old},change)
      proceed(rest,i,old,more,updated,+data => separate(rest,i,data,more))

def begin(+xs: List<&2,List<&2,Nat>>, +more: S.Atom, edits: List<&2,N.Edit>, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),owner(S.Table{xs},more),4n),+p =>
      S.bind(S.first(out),+i => N.edits(edits,i,p))))

def detach(+xs: List<&2,List<&2,Nat>>, +more: S.Atom, +cells: List<&2,S.Cell>, +edits: List<&2,N.Edit>) ->
  {begin(xs,more,edits,N.result(xs,cells)) == N.run(xs,cells,edits) : S.Value}:
  separate(edits,S.word(S.rows(xs)),S.Table{S.extend_cells(xs,cells)},more)

# Contract checks are present only when proving the call obligations.
def allow(enabled: Bool, pre: S.Value) -> S.Value:
  Bool.pick(S.Value,enabled,pre,S.bit(True{}))

def check(enabled: Bool, pre: S.Value, call: S.Value) -> S.Value:
  S.choose(allow(enabled,pre),call,S.Fault{})

def create(+xs: List<&2,List<&2,Nat>>, +mode: S.Policy, +checks: Bool, kind: Nat, +t: Nat) -> S.Value:
  check(checks,S.bit(N.valid(t)),N.build(xs,S.word(kind),S.cast32(mode,S.word(t))))

def accepted(checks: Bool, test: S.Value) -> Type:
  {allow(checks,test) == S.bit(True{}) : S.Value}

def initial(+xs: List<&2,List<&2,Nat>>, +mode: S.Policy, +checks: Bool, +k: Nat, +t: Nat,
            cast: J.cast(mode,t), valid: accepted(checks,S.bit(N.valid(t)))) ->
  {create(xs,mode,checks,k,t) == N.result(xs,N.empty(k,t)) : S.Value}:
  +call = N.build(xs,S.word(k),S.cast32(mode,S.word(t)))
  %Equal.sym(S.Value,allow(checks,S.bit(N.valid(t))),S.bit(True{}),valid) :
    {S.choose(_,call,S.Fault{}) == N.result(xs,N.empty(k,t)) : S.Value}
  %Equal.sym(S.Value,S.cast32(mode,S.word(t)),S.word(B.low(32n,t)),cast) :
    {N.build(xs,S.word(k),_) == N.result(xs,N.empty(k,t)) : S.Value}
  {==}

def valid(+checks: Bool, +pre: S.Value, proof: {pre == S.bit(True{}) : S.Value}) ->
  accepted(checks,pre):
  match checks:
    case True{}: proof
    case False{}: {==}
