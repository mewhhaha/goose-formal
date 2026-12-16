import Base
import ./Bits.bend as B
import ./Event.bend as E
import ./Immediate.bend as I
import ./Parts.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# An event records the old byte length. The instruction itself is always
# emitted, including parameter accesses that suppress the event.
def effect(+events: List<&2,List<&2,Nat>>, active: Bool, enabled: Bool,
           +code: List<&2,Nat>, +tag: Nat, +slot: Nat) -> S.Atom:
  seen = E.recorded(events,Bool.and(active,enabled),code,tag,slot)
  S.Pair{seen,S.Buffer{code,B.low(8n,tag) <> P.unsigned(slot)}}

def access(+params: Nat, +slot: Nat) -> Bool:
  Cmp.is_ge(Z.compare(slot,params))

def when(+events: List<&2,List<&2,Nat>>, active: Bool, enabled: Bool, item: S.Value) -> S.Value:
  S.choose(S.bit(active),S.choose(S.bit(enabled),item,S.table(events)),S.table(events))

def select(+events: List<&2,List<&2,Nat>>, +active: Bool, +enabled: Bool,
           +code: List<&2,Nat>, +tag: Nat, +slot: Nat) ->
  {when(events,active,enabled,S.Good{E.recorded(events,True{},code,tag,slot)}) ==
   S.Good{E.recorded(events,Bool.and(active,enabled),code,tag,slot)} : S.Value}:
  match active enabled:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def row(+events: List<&2,List<&2,Nat>>, code: List<&2,Nat>, tag: Nat, slot: Nat) -> S.Value:
  E.build(events,S.cast32(S.Exact{},S.word(S.count(code))),S.cast32(S.Exact{},S.word(slot)),E.cast8(tag))

def source(+events: List<&2,List<&2,Nat>>, active: Bool, enabled: Bool,
           +code: List<&2,Nat>, +tag: Nat, +slot: Nat) -> S.Value:
  logged = when(events,active,enabled,row(events,code,tag,slot))
  S.apply(~S.pair,logged,S.bind(P.cast(tag),+v => I.op(code,v,slot)))

def verified(+events: List<&2,List<&2,Nat>>, +active: Bool, +enabled: Bool,
             +code: List<&2,Nat>, +tag: Nat, +slot: Nat,
             valid: {S.bit(E.fits(S.count(code))) == S.bit(True{}) : S.Value} &
                    {S.bit(E.fits(slot)) == S.bit(True{}) : S.Value},
             byte: {S.bit(Nat.is_lt(tag,256n)) == S.bit(True{}) : S.Value}) ->
  {source(events,active,enabled,code,tag,slot) == S.Good{effect(events,active,enabled,code,tag,slot)} : S.Value}:
  (offset,operand) = valid
  +first : S.Value = S.Good{E.recorded(events,True{},code,tag,slot)}
  +logged : S.Value = S.Good{E.recorded(events,Bool.and(active,enabled),code,tag,slot)}
  +writer = S.bind(P.cast(tag),+v => I.op(code,v,slot))
  +end : S.Value = S.Good{effect(events,active,enabled,code,tag,slot)}
  %Equal.sym(S.Value,row(events,code,tag,slot),first,E.checked(events,code,tag,slot,(offset,(operand,byte)))) :
    {S.apply(~S.pair,when(events,active,enabled,_),writer) == end : S.Value}
  %Equal.sym(S.Value,when(events,active,enabled,first),logged,select(events,active,enabled,code,tag,slot)) :
    {S.apply(~S.pair,_,writer) == end : S.Value}
  %Equal.sym(S.Value,writer,P.buffer(code,B.low(8n,tag) <> P.unsigned(slot)),I.instruction(code,tag,slot)) :
    {S.apply(~S.pair,logged,_) == end : S.Value}
  {==}

def read(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +tag: Nat,
         ok: {E.both(E.fits(S.count(code)),E.fits(slot)) == S.bit(True{}) : S.Value},
         byte: {S.bit(Nat.is_lt(tag,256n)) == S.bit(True{}) : S.Value}) ->
  {source(events,access(params,slot),enabled,code,tag,slot) ==
   S.Good{effect(events,access(params,slot),enabled,code,tag,slot)} : S.Value}:
  +a = E.fits(S.count(code))
  +b = E.fits(slot)
  verified(events,access(params,slot),enabled,code,tag,slot,E.split(a,b,T.yes(E.both(a,b),ok)),byte)
