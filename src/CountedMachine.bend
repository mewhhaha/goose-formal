import Base
import ./FixedMachine.bend as M
import ./SelectedFlow.bend as F
import ./Wasm.bend as W

# Execute the writes of a counting writer in stages, as FixedMachine does
# for fixed writers. Only the rule for a nested call differs: a second
# counting writer borrows the record, and a number writer appends to it.
def run(+code: W.Code,f: W.Flow,m: Nat,budget: Nat) -> W.Flow:
  W.dispatch_by(~W.field_block,~W.counter_step,~W.bounded,~W.counter_call,code,f,m,10n,10n,budget)

def end(f: W.Flow,m: Nat,budget: Nat) -> {run(W.End{},f,m,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code,+b: Bool,+yes: W.Flow,+no: W.Flow,+m: Nat,+budget: Nat) ->
  {run(code,W.Fork{b,yes,no},m,budget) ==
   W.Fork{b,run(code,yes,m,budget),run(code,no,m,budget)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,run(W.End{},yes,m,budget),yes,end(yes,m,budget)) :
        {W.Fork{b,yes,no} == W.Fork{b,_,run(W.End{},no,m,budget)} : W.Flow}
      %Equal.sym(W.Flow,run(W.End{},no,m,budget),no,end(no,m,budget)) :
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
  {F.path(run(code,f,m,budget)) == F.path(run(code,F.path(f),m,budget)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      %Equal.sym(W.Flow,run(code,W.Fork{True{},yes,no},m,budget),
        W.Fork{True{},run(code,yes,m,budget),run(code,no,m,budget)},split(code,True{},yes,no,m,budget)) :
        {F.path(_) == F.path(run(code,F.path(yes),m,budget)) : W.Flow}
      through(code,yes,m,budget)
    case W.Fork{False{},+yes,+no}:
      %Equal.sym(W.Flow,run(code,W.Fork{False{},yes,no},m,budget),
        W.Fork{False{},run(code,yes,m,budget),run(code,no,m,budget)},split(code,False{},yes,no,m,budget)) :
        {F.path(_) == F.path(run(code,F.path(no),m,budget)) : W.Flow}
      through(code,no,m,budget)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

# A jump, result or trap skips all remaining code.
def jumped(code: W.Code,+d: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+budget: Nat) ->
  {run(code,W.Jump{d,ls,st},m,budget) == W.Jump{d,ls,st} : W.Flow}:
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
  {run(code,W.Exited{v,st},m,budget) == W.Exited{v,st} : W.Flow}:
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

def trapped(code: W.Code,+m: Nat,+budget: Nat) -> {run(code,W.Trap{},m,budget) == W.Trap{} : W.Flow}:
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
def after(+part: M.Part,+last: W.Code,+f: W.Flow,+m: Nat,+budget: Nat) ->
  {run(M.code(part,last),f,m,budget) == run(last,run(M.code(part,W.End{}),f,m,budget),m,budget) : W.Flow}:
  match part f:
    case +part W.Fork{+b,+yes,+no}:
      +only = M.code(part,W.End{})
      +whole = M.code(part,last)
      +left = run(only,yes,m,budget)
      +right = run(only,no,m,budget)
      %Equal.sym(W.Flow,run(whole,W.Fork{b,yes,no},m,budget),
        W.Fork{b,run(whole,yes,m,budget),run(whole,no,m,budget)},split(whole,b,yes,no,m,budget)) :
        {_ == run(last,run(only,W.Fork{b,yes,no},m,budget),m,budget) : W.Flow}
      %Equal.sym(W.Flow,run(only,W.Fork{b,yes,no},m,budget),W.Fork{b,left,right},split(only,b,yes,no,m,budget)) :
        {W.Fork{b,run(whole,yes,m,budget),run(whole,no,m,budget)} == run(last,_,m,budget) : W.Flow}
      %Equal.sym(W.Flow,run(last,W.Fork{b,left,right},m,budget),
        W.Fork{b,run(last,left,m,budget),run(last,right,m,budget)},split(last,b,left,right,m,budget)) :
        {W.Fork{b,run(whole,yes,m,budget),run(whole,no,m,budget)} == _ : W.Flow}
      %after(part,last,yes,m,budget) :
        {W.Fork{b,run(whole,yes,m,budget),run(whole,no,m,budget)} ==
         W.Fork{b,_,run(last,right,m,budget)} : W.Flow}
      %after(part,last,no,m,budget) :
        {W.Fork{b,run(whole,yes,m,budget),run(whole,no,m,budget)} ==
         W.Fork{b,run(whole,yes,m,budget),_} : W.Flow}
      {==}
    case +part W.Jump{+d,+ls,+st}:
      +only = M.code(part,W.End{})
      %Equal.sym(W.Flow,run(M.code(part,last),W.Jump{d,ls,st},m,budget),W.Jump{d,ls,st},jumped(M.code(part,last),d,ls,st,m,budget)) :
        {_ == run(last,run(only,W.Jump{d,ls,st},m,budget),m,budget) : W.Flow}
      %Equal.sym(W.Flow,run(only,W.Jump{d,ls,st},m,budget),W.Jump{d,ls,st},jumped(only,d,ls,st,m,budget)) :
        {W.Jump{d,ls,st} == run(last,_,m,budget) : W.Flow}
      Equal.sym(W.Flow,run(last,W.Jump{d,ls,st},m,budget),W.Jump{d,ls,st},jumped(last,d,ls,st,m,budget))
    case +part W.Exited{+v,+st}:
      +only = M.code(part,W.End{})
      %Equal.sym(W.Flow,run(M.code(part,last),W.Exited{v,st},m,budget),W.Exited{v,st},exited(M.code(part,last),v,st,m,budget)) :
        {_ == run(last,run(only,W.Exited{v,st},m,budget),m,budget) : W.Flow}
      %Equal.sym(W.Flow,run(only,W.Exited{v,st},m,budget),W.Exited{v,st},exited(only,v,st,m,budget)) :
        {W.Exited{v,st} == run(last,_,m,budget) : W.Flow}
      Equal.sym(W.Flow,run(last,W.Exited{v,st},m,budget),W.Exited{v,st},exited(last,v,st,m,budget))
    case +part W.Trap{}:
      +only = M.code(part,W.End{})
      %Equal.sym(W.Flow,run(M.code(part,last),W.Trap{},m,budget),W.Trap{},trapped(M.code(part,last),m,budget)) :
        {_ == run(last,run(only,W.Trap{},m,budget),m,budget) : W.Flow}
      %Equal.sym(W.Flow,run(only,W.Trap{},m,budget),W.Trap{},trapped(only,m,budget)) :
        {W.Trap{} == run(last,_,m,budget) : W.Flow}
      Equal.sym(W.Flow,run(last,W.Trap{},m,budget),W.Trap{},trapped(last,m,budget))
    case M.PartEnd{} W.Run{+ls,+s,+st}: {==}
    case M.PartStep{+op,+next} W.Run{+ls,+s,+st}:
      after(next,last,W.counter_step(op,s,ls,st,m,budget),m,budget)
    case M.PartBlock{+body,+next} W.Run{+ls,W.EmptyStack{},+st}:
      after(next,last,W.restore(W.EmptyStack{},W.leave(run(body,W.Run{ls,W.EmptyStack{},st},m,budget))),m,budget)
    case M.PartBlock{+body,+next} W.Run{+ls,W.Push{+x,+s},+st}:
      Equal.sym(W.Flow,run(last,W.Trap{},m,budget),W.Trap{},trapped(last,m,budget))
    case M.PartCall{+index,+arity,+body,+next} W.Run{+ls,+s,+st}:
      +context = W.invoke(body,arity,s,st,W.shared(ls))
      +called = W.dispatch_by(~W.field_block,~W.counter_step,~W.bounded,~W.counter_call,body,W.call_entry(context,10n),m,
        W.call_limit(context,10n,10n),10n,W.unallocated(context,budget))
      after(next,last,W.counter_call(body,arity,s,st,ls,m,W.restore(W.pending(arity,s),W.return_to(context,called,ls))),m,budget)

# Join one stage to the remaining stages. The arguments are variables,
# so checking a use compares the stated programs without running them.
def advance(+part: M.Part,+last: W.Code,+whole: W.Code,+f: W.Flow,+next: W.Flow,+out: W.Flow,+m: Nat,+budget: Nat,
            same: {M.code(part,last) == whole : W.Code},
            stage: {F.path(run(M.code(part,W.End{}),f,m,budget)) == next : W.Flow},
            rest: {F.path(run(last,next,m,budget)) == out : W.Flow}) ->
  {F.path(run(whole,f,m,budget)) == out : W.Flow}:
  +left = run(M.code(part,W.End{}),f,m,budget)
  %same : {F.path(run(_,f,m,budget)) == out : W.Flow}
  %Equal.sym(W.Flow,run(M.code(part,last),f,m,budget),run(last,left,m,budget),after(part,last,f,m,budget)) :
    {F.path(_) == out : W.Flow}
  %Equal.sym(W.Flow,F.path(run(last,left,m,budget)),F.path(run(last,F.path(left),m,budget)),through(last,left,m,budget)) :
    {_ == out : W.Flow}
  %Equal.sym(W.Flow,F.path(left),next,stage) : {F.path(run(last,_,m,budget)) == out : W.Flow}
  rest

# After the prologue the calls run in one block, followed by the code
# that releases the frame.
def block(+body: W.Code,+exit: W.Code,+f: W.Flow,+ls: W.Locals,+st: W.State,+last: W.Flow,+m: Nat,+budget: Nat,
          entry: {W.Run{ls,W.EmptyStack{},st} == f : W.Flow},
          ok: {F.path(run(body,f,m,budget)) == last : W.Flow}) ->
  {F.path(run(W.Block{body,exit},f,m,budget)) ==
   F.path(run(exit,F.path(W.leave(last)),m,budget)) : W.Flow}:
  +start : W.Flow = W.Run{ls,W.EmptyStack{},st}
  +inner = run(body,start,m,budget)
  +left = W.leave(inner)
  %ok : {F.path(run(W.Block{body,exit},f,m,budget)) == F.path(run(exit,F.path(W.leave(_)),m,budget)) : W.Flow}
  %entry : {F.path(run(W.Block{body,exit},_,m,budget)) ==
            F.path(run(exit,F.path(W.leave(F.path(run(body,_,m,budget)))),m,budget)) : W.Flow}
  %F.leaving(inner) : {F.path(run(exit,left,m,budget)) == F.path(run(exit,_,m,budget)) : W.Flow}
  through(exit,left,m,budget)

# The first items of a body, and the code that follows them.
def take(n: Nat,code: W.Code) -> M.Part:
  match n code:
    case 1n+k W.Step{op,next}: M.PartStep{op,take(k,next)}
    case 1n+k W.Block{body,next}: M.PartBlock{body,take(k,next)}
    case 1n+k W.Call{i,arity,body,next}: M.PartCall{i,arity,body,take(k,next)}
    case _ _: M.PartEnd{}

def drop(n: Nat,code: W.Code) -> W.Code:
  match n code:
    case 1n+k W.Step{op,next}: drop(k,next)
    case 1n+k W.Block{body,next}: drop(k,next)
    case 1n+k W.Call{i,arity,body,next}: drop(k,next)
    case _ rest: rest

def rejoined(n: Nat,code: W.Code) -> {M.code(take(n,code),drop(n,code)) == code : W.Code}:
  match n code:
    case 0n +code: {==}
    case 1n+k W.Step{+op,+next}:
      %rejoined(k,next) : {W.Step{op,M.code(take(k,next),drop(k,next))} == W.Step{op,_} : W.Code}
      {==}
    case 1n+k W.Block{+body,+next}:
      %rejoined(k,next) : {W.Block{body,M.code(take(k,next),drop(k,next))} == W.Block{body,_} : W.Code}
      {==}
    case 1n+k W.Call{+i,+arity,+body,+next}:
      %rejoined(k,next) : {W.Call{i,arity,body,M.code(take(k,next),drop(k,next))} == W.Call{i,arity,body,_} : W.Code}
      {==}
    case 1n+k W.End{}: {==}
    case 1n+k W.Loop{body,next}: {==}
    case 1n+k W.IfVoid{a,b}: {==}
    case 1n+k W.IfElse{a,b,c}: {==}
    case 1n+k W.If32{a,b,c}: {==}
    case 1n+k W.If64{a,b,c}: {==}
