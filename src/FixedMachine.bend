import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

# Execute a long sequence of fixed writer calls in stages. Each stage
# ends in a concrete state, so the kernel evaluates one call at a time
# instead of carrying unevaluated copies of all earlier ones. A stage
# is stated for any remaining code, which stays closed while it runs.
def end(f: W.Flow,m: Nat,budget: Nat) -> {W.fixed_in(W.End{},f,m,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code,+b: Bool,+yes: W.Flow,+no: W.Flow,+m: Nat,+budget: Nat) ->
  {W.fixed_in(code,W.Fork{b,yes,no},m,budget) ==
   W.Fork{b,W.fixed_in(code,yes,m,budget),W.fixed_in(code,no,m,budget)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,W.fixed_in(W.End{},yes,m,budget),yes,end(yes,m,budget)) :
        {W.Fork{b,yes,no} == W.Fork{b,_,W.fixed_in(W.End{},no,m,budget)} : W.Flow}
      %Equal.sym(W.Flow,W.fixed_in(W.End{},no,m,budget),no,end(no,m,budget)) :
        {W.Fork{b,yes,no} == W.Fork{b,yes,_} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

# Resolving the branches already taken does not change what follows.
def through(+code: W.Code,+f: W.Flow,+m: Nat,+budget: Nat) ->
  {F.path(W.fixed_in(code,f,m,budget)) == F.path(W.fixed_in(code,F.path(f),m,budget)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      %Equal.sym(W.Flow,W.fixed_in(code,W.Fork{True{},yes,no},m,budget),
        W.Fork{True{},W.fixed_in(code,yes,m,budget),W.fixed_in(code,no,m,budget)},split(code,True{},yes,no,m,budget)) :
        {F.path(_) == F.path(W.fixed_in(code,F.path(yes),m,budget)) : W.Flow}
      through(code,yes,m,budget)
    case W.Fork{False{},+yes,+no}:
      %Equal.sym(W.Flow,W.fixed_in(code,W.Fork{False{},yes,no},m,budget),
        W.Fork{False{},W.fixed_in(code,yes,m,budget),W.fixed_in(code,no,m,budget)},split(code,False{},yes,no,m,budget)) :
        {F.path(_) == F.path(W.fixed_in(code,F.path(no),m,budget)) : W.Flow}
      through(code,no,m,budget)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

# One stage of the body. Branches occur only inside its blocks and calls.
type Part is Data:
  PartEnd{}
  PartStep{op: W.Instr, next: Part}
  PartBlock{body: W.Code, next: Part}
  PartCall{index: W.Immediate, arity: Nat, body: W.Code, next: Part}

def code(stage: Part,last: W.Code) -> W.Code:
  match stage:
    case PartEnd{}: last
    case PartStep{op,next}: W.Step{op,code(next,last)}
    case PartBlock{body,next}: W.Block{body,code(next,last)}
    case PartCall{index,arity,body,next}: W.Call{index,arity,body,code(next,last)}

# A jump, result or trap skips all remaining code.
def jumped(code: W.Code,+d: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+budget: Nat) ->
  {W.fixed_in(code,W.Jump{d,ls,st},m,budget) == W.Jump{d,ls,st} : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{op,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def exited(code: W.Code,+v: W.Slot,+st: W.State,+m: Nat,+budget: Nat) ->
  {W.fixed_in(code,W.Exited{v,st},m,budget) == W.Exited{v,st} : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{op,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def trapped(code: W.Code,+m: Nat,+budget: Nat) -> {W.fixed_in(code,W.Trap{},m,budget) == W.Trap{} : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{op,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

# Running a stage with its remaining code is running the two in order.
# A stage lemma then follows only the path it takes. It never compares
# the untaken arms of the inlined checks.
def after(+part: Part,+last: W.Code,+f: W.Flow,+m: Nat,+budget: Nat) ->
  {W.fixed_in(code(part,last),f,m,budget) == W.fixed_in(last,W.fixed_in(code(part,W.End{}),f,m,budget),m,budget) : W.Flow}:
  match part f:
    case +part W.Fork{+b,+yes,+no}:
      +only = code(part,W.End{})
      +whole = code(part,last)
      +left = W.fixed_in(only,yes,m,budget)
      +right = W.fixed_in(only,no,m,budget)
      %Equal.sym(W.Flow,W.fixed_in(whole,W.Fork{b,yes,no},m,budget),
        W.Fork{b,W.fixed_in(whole,yes,m,budget),W.fixed_in(whole,no,m,budget)},split(whole,b,yes,no,m,budget)) :
        {_ == W.fixed_in(last,W.fixed_in(only,W.Fork{b,yes,no},m,budget),m,budget) : W.Flow}
      %Equal.sym(W.Flow,W.fixed_in(only,W.Fork{b,yes,no},m,budget),W.Fork{b,left,right},split(only,b,yes,no,m,budget)) :
        {W.Fork{b,W.fixed_in(whole,yes,m,budget),W.fixed_in(whole,no,m,budget)} == W.fixed_in(last,_,m,budget) : W.Flow}
      %Equal.sym(W.Flow,W.fixed_in(last,W.Fork{b,left,right},m,budget),
        W.Fork{b,W.fixed_in(last,left,m,budget),W.fixed_in(last,right,m,budget)},split(last,b,left,right,m,budget)) :
        {W.Fork{b,W.fixed_in(whole,yes,m,budget),W.fixed_in(whole,no,m,budget)} == _ : W.Flow}
      %after(part,last,yes,m,budget) :
        {W.Fork{b,W.fixed_in(whole,yes,m,budget),W.fixed_in(whole,no,m,budget)} ==
         W.Fork{b,_,W.fixed_in(last,right,m,budget)} : W.Flow}
      %after(part,last,no,m,budget) :
        {W.Fork{b,W.fixed_in(whole,yes,m,budget),W.fixed_in(whole,no,m,budget)} ==
         W.Fork{b,W.fixed_in(whole,yes,m,budget),_} : W.Flow}
      {==}
    case +part W.Jump{+d,+ls,+st}:
      +only = code(part,W.End{})
      %Equal.sym(W.Flow,W.fixed_in(code(part,last),W.Jump{d,ls,st},m,budget),W.Jump{d,ls,st},jumped(code(part,last),d,ls,st,m,budget)) :
        {_ == W.fixed_in(last,W.fixed_in(only,W.Jump{d,ls,st},m,budget),m,budget) : W.Flow}
      %Equal.sym(W.Flow,W.fixed_in(only,W.Jump{d,ls,st},m,budget),W.Jump{d,ls,st},jumped(only,d,ls,st,m,budget)) :
        {W.Jump{d,ls,st} == W.fixed_in(last,_,m,budget) : W.Flow}
      Equal.sym(W.Flow,W.fixed_in(last,W.Jump{d,ls,st},m,budget),W.Jump{d,ls,st},jumped(last,d,ls,st,m,budget))
    case +part W.Exited{+v,+st}:
      +only = code(part,W.End{})
      %Equal.sym(W.Flow,W.fixed_in(code(part,last),W.Exited{v,st},m,budget),W.Exited{v,st},exited(code(part,last),v,st,m,budget)) :
        {_ == W.fixed_in(last,W.fixed_in(only,W.Exited{v,st},m,budget),m,budget) : W.Flow}
      %Equal.sym(W.Flow,W.fixed_in(only,W.Exited{v,st},m,budget),W.Exited{v,st},exited(only,v,st,m,budget)) :
        {W.Exited{v,st} == W.fixed_in(last,_,m,budget) : W.Flow}
      Equal.sym(W.Flow,W.fixed_in(last,W.Exited{v,st},m,budget),W.Exited{v,st},exited(last,v,st,m,budget))
    case +part W.Trap{}:
      +only = code(part,W.End{})
      %Equal.sym(W.Flow,W.fixed_in(code(part,last),W.Trap{},m,budget),W.Trap{},trapped(code(part,last),m,budget)) :
        {_ == W.fixed_in(last,W.fixed_in(only,W.Trap{},m,budget),m,budget) : W.Flow}
      %Equal.sym(W.Flow,W.fixed_in(only,W.Trap{},m,budget),W.Trap{},trapped(only,m,budget)) :
        {W.Trap{} == W.fixed_in(last,_,m,budget) : W.Flow}
      Equal.sym(W.Flow,W.fixed_in(last,W.Trap{},m,budget),W.Trap{},trapped(last,m,budget))
    case PartEnd{} W.Run{+ls,+s,+st}: {==}
    case PartStep{+op,+next} W.Run{+ls,+s,+st}:
      after(next,last,W.literal_step(op,s,ls,st,m,budget),m,budget)
    case PartBlock{+body,+next} W.Run{+ls,+s,+st}:
      after(next,last,W.restore(s,W.leave(W.fixed_in(body,W.Run{ls,W.EmptyStack{},st},m,budget))),m,budget)
    case PartCall{+index,+arity,+body,+next} W.Run{+ls,+s,+st}:
      +context = W.invoke(body,arity,s,st,W.shared(ls))
      +called = W.drive(~W.literal_step,~W.literal_loop,body,W.call_entry(context,10n),m,
        W.call_limit(context,10n,10n),10n,W.unallocated(context,budget))
      after(next,last,W.restore(W.pending(arity,s),W.return_to(context,called,ls)),m,budget)

# Join one stage to the remaining stages. The arguments are variables,
# so checking a use compares the stated programs without running them.
def advance(+part: Part,+last: W.Code,+whole: W.Code,+f: W.Flow,+next: W.Flow,+out: W.Flow,+m: Nat,+budget: Nat,
            same: {code(part,last) == whole : W.Code},
            stage: {F.path(W.fixed_in(code(part,W.End{}),f,m,budget)) == next : W.Flow},
            rest: {F.path(W.fixed_in(last,next,m,budget)) == out : W.Flow}) ->
  {F.path(W.fixed_in(whole,f,m,budget)) == out : W.Flow}:
  +left = W.fixed_in(code(part,W.End{}),f,m,budget)
  %same : {F.path(W.fixed_in(_,f,m,budget)) == out : W.Flow}
  %Equal.sym(W.Flow,W.fixed_in(code(part,last),f,m,budget),W.fixed_in(last,left,m,budget),after(part,last,f,m,budget)) :
    {F.path(_) == out : W.Flow}
  %Equal.sym(W.Flow,F.path(W.fixed_in(last,left,m,budget)),F.path(W.fixed_in(last,F.path(left),m,budget)),through(last,left,m,budget)) :
    {_ == out : W.Flow}
  %Equal.sym(W.Flow,F.path(left),next,stage) : {F.path(W.fixed_in(last,_,m,budget)) == out : W.Flow}
  rest

# After the prologue the calls run in one block, followed by the code
# that releases the frame.
def block(+body: W.Code,+exit: W.Code,+f: W.Flow,+ls: W.Locals,+st: W.State,+last: W.Flow,+m: Nat,+budget: Nat,
          entry: {W.Run{ls,W.EmptyStack{},st} == f : W.Flow},
          ok: {F.path(W.fixed_in(body,f,m,budget)) == last : W.Flow}) ->
  {F.path(W.fixed_in(W.Block{body,exit},f,m,budget)) ==
   F.path(W.fixed_in(exit,F.path(W.leave(last)),m,budget)) : W.Flow}:
  +start : W.Flow = W.Run{ls,W.EmptyStack{},st}
  +inner = W.fixed_in(body,start,m,budget)
  +left = W.leave(inner)
  %ok : {F.path(W.fixed_in(W.Block{body,exit},f,m,budget)) == F.path(W.fixed_in(exit,F.path(W.leave(_)),m,budget)) : W.Flow}
  %entry : {F.path(W.fixed_in(W.Block{body,exit},_,m,budget)) ==
            F.path(W.fixed_in(exit,F.path(W.leave(F.path(W.fixed_in(body,_,m,budget)))),m,budget)) : W.Flow}
  %F.leaving(inner) : {F.path(W.fixed_in(exit,left,m,budget)) == F.path(W.fixed_in(exit,_,m,budget)) : W.Flow}
  through(exit,left,m,budget)

# Observe the whole body once its prologue, calls and exit are known.
def finish(+code: W.Code,+whole: W.Code,+ls: W.Locals,+f: W.Flow,+out: W.Flow,+value: S.Value,+m: Nat,+budget: Nat,
           same: {code == whole : W.Code},frames: {budget == W.reservation(whole) : Nat},
           entry: {f == W.Run{ls,W.EmptyStack{},W.prepare(ls,W.initial(W.get(ls,0n)))} : W.Flow},
           ok: {F.path(W.fixed_in(code,f,m,budget)) == out : W.Flow},result: {W.observe(out) == value : S.Value}) ->
  {W.fixed_writer(whole,ls,m) == value : S.Value}:
  %frames : {W.observe(W.fixed_in(whole,W.Run{ls,W.EmptyStack{},W.prepare(ls,W.initial(W.get(ls,0n)))},m,_)) == value : S.Value}
  %entry : {W.observe(W.fixed_in(whole,_,m,budget)) == value : S.Value}
  %same : {W.observe(W.fixed_in(_,f,m,budget)) == value : S.Value}
  %Equal.sym(S.Value,W.observe(W.fixed_in(code,f,m,budget)),W.observe(F.path(W.fixed_in(code,f,m,budget))),
     F.observe(W.fixed_in(code,f,m,budget))) : {_ == value : S.Value}
  %Equal.sym(W.Flow,F.path(W.fixed_in(code,f,m,budget)),out,ok) : {W.observe(_) == value : S.Value}
  result
