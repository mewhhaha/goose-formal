import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Follow procedure_run up to a call without running the callee. Each
# step repeats one of its cases for the choices that are already known.
# A caller's proof compares both by evaluation, so nothing depends on
# these definitions: a wrong step only makes that comparison fail.
type At is Data:
  At{walk: W.Walk, fields: W.Slot}

def active(f: W.Flow, +part: W.Section, +top: Nat, +room: Nat, +code: W.Code, +plan: W.Plan, +rest: List<&2,W.Route>, +fields: W.Slot, +m: Nat) -> At:
  match f:
    case W.Fork{b,yes,no}: At{W.Walk{W.Active{Bool.pick(W.Flow,b,yes,no),part,top,room},code,plan,rest},fields}
    case W.Run{ls,s,st}: At{W.active_step(plan,code,rest,part,ls,s,st,top,room,m),fields}
    case W.Jump{d,ls,st}: At{W.active_jump(d,rest,part,ls,st,top,room),fields}
    case f: At{W.Walk{W.Active{f,part,top,room},code,plan,rest},fields}

def settling(x: W.Settled, part: W.Section, +s: W.Stack, +ls: W.Locals, +code: W.Code, +plan: W.Plan, +rest: List<&2,W.Route>, +fields: W.Slot) -> At:
  match x:
    case W.Contents{S.Good{a},top,room}: At{W.Walk{W.Resting{s,ls,top,room},code,plan,rest},W.settled_fields(part,fields,a)}
    case W.Values{entries,top,room}: At{W.Walk{W.Resting{s,ls,top,room},code,plan,rest},W.from_entries(fields,entries)}
    case W.Unchanged{top,room}: At{W.Walk{W.Resting{s,ls,top,room},code,plan,rest},fields}
    case x: At{W.broken(),fields}

def phased(phase: W.Phase, +code: W.Code, +plan: W.Plan, +rest: List<&2,W.Route>, +r: Nat, +fields: W.Slot, +m: Nat, limit: Nat) -> At:
  match phase:
    case W.Active{f,part,top,room}: active(f,part,top,room,code,plan,rest,fields,m)
    case W.Settling{x,part,s,ls}: settling(x,part,s,ls,code,plan,rest,fields)
    case W.Resting{s,ls,top,room}: At{W.resting_step(plan,code,rest,s,ls,top,room,r,fields,m,limit),fields}
    case other: At{W.broken(),fields}

# Stop at the first lent call, with the fuel that is left.
type Stop is Data:
  Stop{fuel: Nat, stack: W.Stack, locals: W.Locals, top: Nat, room: Nat, code: W.Code, plan: W.Plan, rest: List<&2,W.Route>, fields: W.Slot}
  Missed{}

def walked(n: Nat, at: At, +r: Nat, +m: Nat, +limit: Nat) -> Stop:
  match n at:
    case 1n+n At{W.Walk{W.Resting{s,ls,top,room},code,W.LendSaved{want,used,rest},more},fields}:
      Stop{n,s,ls,top,room,code,W.LendSaved{want,used,rest},more,fields}
    case 1n+n At{W.Walk{phase,code,plan,rest},fields}: walked(n,phased(phase,code,plan,rest,r,fields,m,limit),r,m,limit)
    case _ _: Missed{}

# The rest of the run after a lent call. The stack test and the result
# of the callee are inputs, so a proof can replace both.
def lent_saved(fits: Bool, result: S.Value, stop: Stop, +r: Nat, +keys: List<&2,Nat>, +m: Nat, +limit: Nat) -> S.Value:
  match stop:
    case Stop{n,s,+ls,+top,+room,W.Call{i,+k,fn,+tail},W.LendSaved{+want,+used,+rest},+more,+fields}:
      back = W.land_saved(result,fields,W.wanted(0n,want),W.wanted(3n,want),W.opened_stack(W.below(k,s)))
      W.procedure_run(0n,n,Bool.pick(W.Walk,fits,W.Walk{W.Back{back,ls,top,Nat.sub(room,used)},tail,rest,more},W.broken()),r,fields,keys,m,limit)
    case _: S.Fault{}
