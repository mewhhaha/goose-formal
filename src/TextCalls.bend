import Base
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./Semantics.bend as S

# A function that appends fixed text, its own text parameters and named
# numbers, one call after another. Comparing its captured tree with its model
# in one step grows with every call, because each result holds all earlier
# ones. The lemma below goes over the calls by induction. A proof then only
# compares the body of each callee, once.

# A text is a literal or a parameter in a slot. A parameter holds these bytes.
type Words is Data:
  FixedWords{fixed: List<&2,Nat>}
  GivenWords{slot: Nat, given: List<&2,Nat>}

type Calls is Data:
  TextCall{words: Words, next: Calls}
  # The text and then the i64 parameter in the slot, which holds the number.
  NameCall{words: Words, slot: Nat, number: Nat, next: Calls}
  LastText{words: Words}

# The call index of a callee, the slots of its parameters and its body. The
# last slot is unused if the callee takes no number.
type Callee is Data:
  Callee{index: Nat, target: Nat, words: Nat, number: Nat, body: G.Expr}

def bytes(w: Words) -> List<&2,Nat>:
  match w:
    case FixedWords{xs}: xs
    case GivenWords{slot,xs}: xs

def term(w: Words) -> G.Expr:
  match w:
    case FixedWords{xs}: G.Literal{xs}
    case GivenWords{slot,xs}: G.Name{slot}

def text_call(buffer: Nat, c: Callee, w: Words) -> G.Expr:
  match c:
    case Callee{index,target,words,number,body}: G.Call{index,G.Let{target,G.Name{buffer},G.Let{words,term(w),body}}}

def name_call(buffer: Nat, c: Callee, w: Words, slot: Nat) -> G.Expr:
  match c:
    case Callee{index,target,words,number,body}:
      G.Call{index,G.Let{target,G.Name{buffer},G.Let{words,term(w),G.Let{number,G.Name{slot},body}}}}

def tree(+buffer: Nat, +text: Callee, +name: Callee, calls: Calls) -> G.Expr:
  match calls:
    case TextCall{w,next}: G.Let{buffer,text_call(buffer,text,w),tree(buffer,text,name,next)}
    case NameCall{w,slot,x,next}: G.Let{buffer,name_call(buffer,name,w,slot),tree(buffer,text,name,next)}
    case LastText{w}: G.Let{buffer,text_call(buffer,text,w),G.Name{buffer}}

def parts(calls: Calls) -> P.Parts:
  match calls:
    case TextCall{w,next}: P.PlainBytes{bytes(w),parts(next)}
    case NameCall{w,slot,x,next}: P.PlainName{bytes(w),x,parts(next)}
    case LastText{w}: P.ClosingCall{bytes(w)}

# Each body does what its model does, for every buffer, text and number.
def Says(c: Callee, +env: G.Env, +a: S.Atom, +xs: List<&2,Nat>) -> Type:
  match c:
    case Callee{index,target,words,number,body}:
      {G.execute(body,G.Bind{words,S.view(xs),G.Bind{target,S.Good{a},env}},S.Exact{}) == P.put(S.Good{a},xs) : S.Value}

# The body gives this result for a buffer, a text and a number.
def Gives(c: Callee, +env: G.Env, +a: S.Atom, +xs: List<&2,Nat>, +x: Nat, +result: S.Value) -> Type:
  match c:
    case Callee{index,target,words,number,body}:
      {G.execute(body,G.Bind{number,S.word(x),G.Bind{words,S.view(xs),G.Bind{target,S.Good{a},env}}},S.Exact{}) ==
       result : S.Value}

def Labels(+c: Callee, +env: G.Env, +a: S.Atom, +xs: List<&2,Nat>, +x: Nat) -> Type:
  Gives(c,env,a,xs,x,P.name(S.Good{a},xs,x))

# The body does what its model does, for every buffer.
def Said(+c: Callee, +xs: List<&2,Nat>) -> Type:
  @+env:G.Env -> @+a:S.Atom -> Says(c,env,a,xs)

def Labelled(+c: Callee, +xs: List<&2,Nat>, +x: Nat) -> Type:
  @+env:G.Env -> @+a:S.Atom -> Labels(c,env,a,xs,x)

# A parameter keeps its value when another slot is bound.
def Apart(+a: Nat, +b: Nat) -> Data:
  {Nat.is_eq(a,b) == False{} : Bool}

def Holds(+env: G.Env, +buffer: Nat, +slot: Nat, +value: S.Value) -> Type:
  {G.lookup(env,slot) == value : S.Value} & Apart(buffer,slot)

def Reads(+env: G.Env, +buffer: Nat, +target: Nat, w: Words) -> Type:
  match w:
    case FixedWords{xs}: Unit
    case GivenWords{+slot,xs}: Holds(env,buffer,slot,S.view(xs)) & Apart(target,slot)

def into(c: Callee) -> Nat:
  match c:
    case Callee{index,target,words,number,body}: target

def texts(c: Callee) -> Nat:
  match c:
    case Callee{index,target,words,number,body}: words

# What a proof has to give for each call.
def Known(+env: G.Env, +buffer: Nat, +text: Callee, +name: Callee, calls: Calls) -> Type:
  match calls:
    case TextCall{+w,next}: Said(text,bytes(w)) & (Reads(env,buffer,into(text),w) & Known(env,buffer,text,name,next))
    case NameCall{+w,+slot,+x,next}:
      Labelled(name,bytes(w),x) & (Reads(env,buffer,into(name),w) & (Holds(env,buffer,slot,S.word(x)) &
        (Apart(into(name),slot) & (Apart(texts(name),slot) & Known(env,buffer,text,name,next)))))
    case LastText{+w}: Said(text,bytes(w)) & Reads(env,buffer,into(text),w)

def skipped(+slot: Nat, +bound: Nat, +v: S.Value, +env: G.Env, +value: S.Value,
            apart: Apart(bound,slot), held: {G.lookup(env,slot) == value : S.Value}) ->
  {G.lookup(G.Bind{bound,v,env},slot) == value : S.Value}:
  %Equal.sym(Bool,Nat.is_eq(bound,slot),False{},apart) :
    {S.choose(S.bit(_),v,G.lookup(env,slot)) == value : S.Value}
  held

def read(+w: Words, +env: G.Env, +buffer: Nat, +target: Nat, +v: S.Value, reads: Reads(env,buffer,target,w)) ->
  {G.execute(term(w),G.Bind{target,v,env},S.Exact{}) == S.view(bytes(w)) : S.Value}:
  match w reads:
    case FixedWords{xs} reads: {==}
    case GivenWords{+slot,+xs} reads:
      (held,apart) = reads
      (value,other) = held
      skipped(slot,target,v,env,S.view(xs),apart,value)

def plain(+target: Nat, +w: Words) -> {G.replaces(target,term(w)) == False{} : Bool}:
  match w:
    case FixedWords{xs}: {==}
    case GivenWords{slot,xs}: {==}

# One call of either kind gives the result of its model.
def said(c: Callee, +w: Words, +env: G.Env, +buffer: Nat, +a: S.Atom,
         held: {G.lookup(env,buffer) == S.Good{a} : S.Value}, reads: Reads(env,buffer,into(c),w), ok: Says(c,env,a,bytes(w))) ->
  {G.execute(text_call(buffer,c,w),env,S.Exact{}) == P.put(S.Good{a},bytes(w)) : S.Value}:
  match c reads ok:
    case Callee{+index,+target,+words,+number,+body} reads ok:
      %Equal.sym(S.Value,G.lookup(env,buffer),S.Good{a},held) :
        {S.bind(_,+v => G.execute(G.Let{words,term(w),body},G.Bind{target,v,env},S.Exact{})) == P.put(S.Good{a},bytes(w)) : S.Value}
      %Equal.sym(Bool,G.replaces(words,term(w)),False{},plain(words,w)) :
        {S.stage(_,G.execute(term(w),G.Bind{target,S.Good{a},env},S.Exact{}),
           +v => G.execute(body,G.Bind{words,v,G.Bind{target,S.Good{a},env}},S.Exact{})) == P.put(S.Good{a},bytes(w)) : S.Value}
      %Equal.sym(S.Value,G.execute(term(w),G.Bind{target,S.Good{a},env},S.Exact{}),S.view(bytes(w)),
          read(w,env,buffer,target,S.Good{a},reads)) :
        {S.bind(_,+v => G.execute(body,G.Bind{words,v,G.Bind{target,S.Good{a},env}},S.Exact{})) == P.put(S.Good{a},bytes(w)) : S.Value}
      ok

# A call of any function with these parameters gives the result of its body.
def given(c: Callee, +w: Words, +slot: Nat, +x: Nat, +env: G.Env, +buffer: Nat, +a: S.Atom, +result: S.Value,
          held: {G.lookup(env,buffer) == S.Good{a} : S.Value}, reads: Reads(env,buffer,into(c),w),
          number: {G.lookup(env,slot) == S.word(x) : S.Value}, first: Apart(into(c),slot), second: Apart(texts(c),slot),
          ok: Gives(c,env,a,bytes(w),x,result)) ->
  {G.execute(name_call(buffer,c,w,slot),env,S.Exact{}) == result : S.Value}:
  match c reads first second ok:
    case Callee{+index,+target,+words,+id,+body} reads first second ok:
      %Equal.sym(S.Value,G.lookup(env,buffer),S.Good{a},held) :
        {S.bind(_,+v => G.execute(G.Let{words,term(w),G.Let{id,G.Name{slot},body}},G.Bind{target,v,env},S.Exact{})) ==
         result : S.Value}
      %Equal.sym(Bool,G.replaces(words,term(w)),False{},plain(words,w)) :
        {S.stage(_,G.execute(term(w),G.Bind{target,S.Good{a},env},S.Exact{}),
           +v => G.execute(G.Let{id,G.Name{slot},body},G.Bind{words,v,G.Bind{target,S.Good{a},env}},S.Exact{})) == result : S.Value}
      %Equal.sym(S.Value,G.execute(term(w),G.Bind{target,S.Good{a},env},S.Exact{}),S.view(bytes(w)),read(w,env,buffer,target,S.Good{a},reads)) :
        {S.bind(_,+v => G.execute(G.Let{id,G.Name{slot},body},G.Bind{words,v,G.Bind{target,S.Good{a},env}},S.Exact{})) == result : S.Value}
      %Equal.sym(S.Value,G.lookup(G.Bind{words,S.view(bytes(w)),G.Bind{target,S.Good{a},env}},slot),S.word(x),
          skipped(slot,words,S.view(bytes(w)),G.Bind{target,S.Good{a},env},S.word(x),second,skipped(slot,target,S.Good{a},env,S.word(x),first,number))) :
        {S.bind(_,+v => G.execute(body,G.Bind{id,v,G.Bind{words,S.view(bytes(w)),G.Bind{target,S.Good{a},env}}},S.Exact{})) == result : S.Value}
      ok

def named(+c: Callee, +w: Words, +slot: Nat, +x: Nat, +env: G.Env, +buffer: Nat, +a: S.Atom,
          held: {G.lookup(env,buffer) == S.Good{a} : S.Value}, reads: Reads(env,buffer,into(c),w),
          number: {G.lookup(env,slot) == S.word(x) : S.Value}, first: Apart(into(c),slot), second: Apart(texts(c),slot),
          ok: Labels(c,env,a,bytes(w),x)) ->
  {G.execute(name_call(buffer,c,w,slot),env,S.Exact{}) == P.name(S.Good{a},bytes(w),x) : S.Value}:
  given(c,w,slot,x,env,buffer,a,P.name(S.Good{a},bytes(w),x),held,reads,number,first,second,ok)

# What is known about the parameters stays known after a call.
def holding(+env: G.Env, +buffer: Nat, +slot: Nat, +value: S.Value, +v: S.Value,
         now: {G.lookup(env,slot) == value : S.Value}, +apart: Apart(buffer,slot)) ->
  Holds(G.Bind{buffer,v,env},buffer,slot,value):
  (skipped(slot,buffer,v,env,value,apart,now),apart)

def still(+env: G.Env, +buffer: Nat, +target: Nat, w: Words, +v: S.Value, reads: Reads(env,buffer,target,w)) ->
  Reads(G.Bind{buffer,v,env},buffer,target,w):
  match w reads:
    case FixedWords{xs} reads: reads
    case GivenWords{+slot,+xs} reads:
      (holds,apart) = reads
      (value,other) = holds
      (holding(env,buffer,slot,S.view(xs),v,value,other),apart)

def kept(calls: Calls, +env: G.Env, +buffer: Nat, +text: Callee, +name: Callee, +v: S.Value, known: Known(env,buffer,text,name,calls)) ->
  Known(G.Bind{buffer,v,env},buffer,text,name,calls):
  match calls known:
    case TextCall{+w,+next} known:
      (ok,given) = known
      (reads,others) = given
      (ok,(still(env,buffer,into(text),w,v,reads),kept(next,env,buffer,text,name,v,others)))
    case NameCall{+w,+slot,+x,+next} known:
      (ok,given) = known
      (reads,more) = given
      (holds,rest) = more
      (value,other) = holds
      (first,last) = rest
      (second,others) = last
      (ok,(still(env,buffer,into(name),w,v,reads),(holding(env,buffer,slot,S.word(x),v,value,other),(first,(second,
        kept(next,env,buffer,text,name,v,others))))))
    case LastText{+w} known:
      (ok,reads) = known
      (ok,still(env,buffer,into(text),w,v,reads))

# The buffer is replaced by the result of a call.
def writes(+buffer: Nat, c: Callee, +w: Words) -> {G.replaces(buffer,text_call(buffer,c,w)) == Nat.is_eq(buffer,buffer) : Bool}:
  match c:
    case Callee{index,target,words,number,body}: {==}

def renames(+buffer: Nat, c: Callee, +w: Words, +slot: Nat) ->
  {G.replaces(buffer,name_call(buffer,c,w,slot)) == Nat.is_eq(buffer,buffer) : Bool}:
  match c:
    case Callee{index,target,words,number,body}: {==}

def itself(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: itself(k)

def current(+buffer: Nat, +v: S.Value, +env: G.Env) -> {G.lookup(G.Bind{buffer,v,env},buffer) == v : S.Value}:
  %Equal.sym(Bool,Nat.is_eq(buffer,buffer),True{},itself(buffer)) : {S.choose(S.bit(_),v,G.lookup(env,buffer)) == v : S.Value}
  {==}

# The rest agrees whether the call failed or not.
def after(+result: S.Value, +slot: Nat, +rest: G.Expr, +env: G.Env, then: @+v:S.Value -> S.Value,
          others: @+a:S.Atom -> {G.execute(rest,G.Bind{slot,S.Good{a},env},S.Exact{}) == then(S.Good{a}) : S.Value}) ->
  {S.chain(result,+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{})) == S.chain(result,then) : S.Value}:
  match result:
    case S.Fault{}: {==}
    case S.Good{+a}: others(a)

# The call gives this result, and the rest agrees for every buffer after it.
def step(+slot: Nat, +call: G.Expr, +rest: G.Expr, +env: G.Env, +result: S.Value, then: @+v:S.Value -> S.Value,
         writes: {G.replaces(slot,call) == Nat.is_eq(slot,slot) : Bool},
         called: {G.execute(call,env,S.Exact{}) == result : S.Value},
         others: @+a:S.Atom -> {G.execute(rest,G.Bind{slot,S.Good{a},env},S.Exact{}) == then(S.Good{a}) : S.Value}) ->
  {G.execute(G.Let{slot,call,rest},env,S.Exact{}) == S.chain(result,then) : S.Value}:
  %Equal.sym(Bool,G.replaces(slot,call),True{},Equal.trans(Bool,G.replaces(slot,call),Nat.is_eq(slot,slot),True{},writes,itself(slot))) :
    {S.stage(_,G.execute(call,env,S.Exact{}),+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{})) == S.chain(result,then) : S.Value}
  %Equal.sym(S.Value,G.execute(call,env,S.Exact{}),result,called) :
    {S.chain(_,+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{})) == S.chain(result,then) : S.Value}
  after(result,slot,rest,env,then,others)

def agree(+text: Callee, +name: Callee, calls: Calls, +env: G.Env, +buffer: Nat, +a: S.Atom,
          held: {G.lookup(env,buffer) == S.Good{a} : S.Value}, known: Known(env,buffer,text,name,calls)) ->
  {G.execute(tree(buffer,text,name,calls),env,S.Exact{}) == P.run(parts(calls),S.Good{a}) : S.Value}:
  match calls known:
    case TextCall{+w,+rest} known:
      (ok,given) = known
      (reads,others) = given
      step(buffer,text_call(buffer,text,w),tree(buffer,text,name,rest),env,P.put(S.Good{a},bytes(w)),
        +v => P.run(parts(rest),v),writes(buffer,text,w),said(text,w,env,buffer,a,held,reads,ok(env,a)),
        +b => agree(text,name,rest,G.Bind{buffer,S.Good{b},env},buffer,b,current(buffer,S.Good{b},env),
          kept(rest,env,buffer,text,name,S.Good{b},others)))
    case NameCall{+w,+slot,+x,+rest} known:
      (ok,given) = known
      (reads,more) = given
      (holds,late) = more
      (value,other) = holds
      (first,last) = late
      (second,others) = last
      step(buffer,name_call(buffer,name,w,slot),tree(buffer,text,name,rest),env,P.name(S.Good{a},bytes(w),x),
        +v => P.run(parts(rest),v),renames(buffer,name,w,slot),
        named(name,w,slot,x,env,buffer,a,held,reads,value,first,second,ok(env,a)),
        +b => agree(text,name,rest,G.Bind{buffer,S.Good{b},env},buffer,b,current(buffer,S.Good{b},env),
          kept(rest,env,buffer,text,name,S.Good{b},others)))
    case LastText{+w} known:
      (ok,reads) = known
      step(buffer,text_call(buffer,text,w),G.Name{buffer},env,P.put(S.Good{a},bytes(w)),+v => v,
        writes(buffer,text,w),said(text,w,env,buffer,a,held,reads,ok(env,a)),+b => current(buffer,S.Good{b},env))
