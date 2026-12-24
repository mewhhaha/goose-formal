import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Parts.bend as J
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./StoredNumber.bend as N
import ./TextCalls.bend as T

# The texts between the numbers. A step below names a text the same way on
# both sides, as T.bytes of one of these. The kernel then never compares two
# runs of a callee.
def named_symbol() -> T.Words:
  T.FixedWords{[103n,95n,115n]}

def named_type() -> T.Words:
  T.FixedWords{[103n,95n,116n]}

def named_target() -> T.Words:
  T.FixedWords{[103n,95n,118n]}

def undef_word() -> T.Words:
  T.FixedWords{[35n,117n,110n,100n,101n,102n,32n]}

def define_word() -> T.Words:
  T.FixedWords{[35n,100n,101n,102n,105n,110n,101n,32n]}

def line_break() -> T.Words:
  T.FixedWords{[10n]}

def space() -> T.Words:
  T.FixedWords{[32n,40n,42n,40n]}

def address() -> T.Words:
  T.FixedWords{[42n,41n,103n,95n,97n,100n,100n,114n,101n,115n,115n,40n]}

def close() -> T.Words:
  T.FixedWords{L.close()}

# The text parameter of cc_undef is in its slot 5.
def given_symbol() -> T.Words:
  T.GivenWords{5n,T.bytes(named_symbol())}

# The calls of cc_undef, whose text parameter is in slot 5 and number in 6.
def undefine(+x: Nat) -> T.Calls:
  T.TextCall{undef_word(),T.NameCall{given_symbol(),6n,x,
    T.LastText{line_break()}}}

# What follows the type.
def ending(+x: Nat) -> T.Calls:
  T.TextCall{address(),T.NameCall{named_target(),3n,x,T.LastText{close()}}}

def cleared(+x: Nat) -> P.Parts:
  T.parts(undefine(x))

def last(+x: Nat) -> P.Parts:
  T.parts(ending(x))

def read(+types: S.Value, +s: Nat) -> S.Value:
  S.apply(~S.column,S.member(types,11n),S.apply(~S.pair,S.word(s),S.word(1n)))

# The model in stages, each from the buffer that the calls before it leave.
def after_space(+v: S.Value, +t: Nat, +b: S.Value) -> S.Value:
  S.chain(Model.callee3(b,v),+c => P.run(last(t),c))

def after_name(+v: S.Value, +t: Nat, +b: S.Value) -> S.Value:
  S.chain(P.put(b,T.bytes(space())),+c => after_space(v,t,c))

def after_define(+v: S.Value, +s: Nat, +t: Nat, +b: S.Value) -> S.Value:
  S.chain(P.name(b,T.bytes(named_symbol()),s),+c => after_name(v,t,c))

def after_undefine(+v: S.Value, +s: Nat, +t: Nat, +b: S.Value) -> S.Value:
  S.chain(P.put(b,T.bytes(define_word())),+c => after_define(v,s,t,c))

def staged(+xs: List<&2,Nat>, +v: S.Value, +s: Nat, +t: Nat) -> S.Value:
  S.chain(P.run(cleared(s),P.result(xs,Nil{})),+c => after_undefine(v,s,t,c))

def program(+symbols: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(11n,S.table(symbols),S.blank())

def stages(+symbols: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +symbol: Nat, +target: Nat) ->
  {Model.run(symbols,xs,symbol,target) ==
   staged(xs,read(program(symbols),S.bits64(symbol)),S.bits64(symbol),S.bits64(target)) : S.Value}:
  {==}

# Append one piece and go on.
def link(+first: S.Value, then: @+v:S.Value -> S.Value, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +zs: List<&2,Nat>, +more: List<&2,Nat>,
         done: {first == P.result(xs,S.concat(ys,zs)) : S.Value},
         rest: {then(P.result(xs,S.concat(ys,zs))) == P.result(xs,S.concat(S.concat(ys,zs),more)) : S.Value}) ->
  {S.chain(first,then) == P.result(xs,S.concat(ys,S.concat(zs,more))) : S.Value}:
  %Equal.sym(S.Value,first,P.result(xs,S.concat(ys,zs)),done) :
    {S.chain(_,then) == P.result(xs,S.concat(ys,S.concat(zs,more))) : S.Value}
  %J.assoc(ys,zs,more) : {then(P.result(xs,S.concat(ys,zs))) == P.result(xs,_) : S.Value}
  rest

def named(+w: T.Words, +x: Nat) -> List<&2,Nat>:
  S.concat(T.bytes(w),S.signed_digits(x))

def typed(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +c: Nat, fits: {B.low(64n,c) == c : Nat}) ->
  {Model.callee3(P.result(xs,ys),S.word(c)) == P.result(xs,S.concat(ys,named(named_type(),c))) : S.Value}:
  P.through(P.name(P.result(xs,ys),T.bytes(named_type()),c),S.Buffer{xs,S.concat(ys,named(named_type(),c))},P.named(xs,ys,T.bytes(named_type()),c,fits))

def written(+xs: List<&2,Nat>, +s: Nat, +c: Nat, +t: Nat, +one: {B.low(64n,s) == s : Nat}, two: {B.low(64n,c) == c : Nat},
            three: {B.low(64n,t) == t : Nat}) ->
  {staged(xs,S.word(c),s,t) == P.result(xs,S.concat(P.text(cleared(s)),S.concat(T.bytes(define_word()),
     S.concat(named(named_symbol(),s),S.concat(T.bytes(space()),S.concat(named(named_type(),c),P.text(last(t)))))))) : S.Value}:
  +word : List<&2,Nat> = T.bytes(define_word())
  +a = P.text(cleared(s))
  +b = S.concat(a,word)
  +d = S.concat(b,named(named_symbol(),s))
  +e = S.concat(d,T.bytes(space()))
  +f = S.concat(e,named(named_type(),c))
  +i = P.text(last(t))
  +h = S.concat(named(named_type(),c),i)
  +g = S.concat(T.bytes(space()),h)
  +k = S.concat(named(named_symbol(),s),g)
  link(P.run(cleared(s),P.result(xs,Nil{})),+v => after_undefine(S.word(c),s,t,v),xs,Nil{},a,S.concat(word,k),
    P.appended(cleared(s),xs,Nil{},(one,Unit{})),
    link(P.put(P.result(xs,a),word),+v => after_define(S.word(c),s,t,v),xs,a,word,k,P.placed(xs,a,word),
      link(P.name(P.result(xs,b),T.bytes(named_symbol()),s),+v => after_name(S.word(c),t,v),xs,b,named(named_symbol(),s),g,P.named(xs,b,T.bytes(named_symbol()),s,one),
        link(P.put(P.result(xs,d),T.bytes(space())),+v => after_space(S.word(c),t,v),xs,d,T.bytes(space()),h,P.placed(xs,d,T.bytes(space())),
          link(Model.callee3(P.result(xs,e),S.word(c)),+v => P.run(last(t),v),xs,e,named(named_type(),c),i,typed(xs,e,c,two),
            P.appended(last(t),xs,f,(three,Unit{})))))))

def L.emit(symbols,xs,symbol,target,inside,fits):
  +symbols = symbols
  +xs = xs
  +symbol = symbol
  +target = target
  +c = L.type_id(symbols,symbol)
  +s = S.bits64(symbol)
  +t = S.bits64(target)
  +goal = P.result(xs,L.lines(s,c,t))
  %Equal.sym(S.Value,Model.run(symbols,xs,symbol,target),staged(xs,read(program(symbols),s),s,t),stages(symbols,xs,symbol,target)) :
    {_ == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(s,S.rows(symbols)),True{},inside) : {staged(xs,S.within(_,S.word(c)),s,t) == goal : S.Value}
  %J.assoc(S.signed_digits(s),[10n],S.concat(T.bytes(define_word()),
     S.concat(named(named_symbol(),s),S.concat(T.bytes(space()),S.concat(named(named_type(),c),P.text(last(t))))))) :
    {staged(xs,S.word(c),s,t) == P.result(xs,S.concat(L.undef(),_)) : S.Value}
  written(xs,s,c,t,P.masked(64n,symbol),fits,P.masked(64n,target))

def given(+symbols: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +symbol: Nat, +target: Nat,
          allowed: {G.eval(Requires.entry(),C.inputs(symbols,xs,symbol,target),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  N.Known(Nat.is_lt(S.bits64(symbol),S.rows(symbols)),L.type_id(symbols,symbol)):
  N.known(Nat.is_lt(S.bits64(symbol),S.rows(symbols)),L.type_id(symbols,symbol),allowed)

def emitted(+symbols: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +symbol: Nat, +target: Nat,
            known: N.Known(Nat.is_lt(S.bits64(symbol),S.rows(symbols)),L.type_id(symbols,symbol))) ->
  {Model.run(symbols,xs,symbol,target) ==
   P.result(xs,L.lines(S.bits64(symbol),L.type_id(symbols,symbol),S.bits64(target))) : S.Value}:
  (inside,fits) = known
  L.emit(symbols,xs,symbol,target,inside,fits)

def Safety.total(symbols,xs,symbol,target,allowed):
  +symbols = symbols
  +xs = xs
  +symbol = symbol
  +target = target
  (S.Buffer{xs,L.lines(S.bits64(symbol),L.type_id(symbols,symbol),S.bits64(target))},
   emitted(symbols,xs,symbol,target,given(symbols,xs,symbol,target,allowed)))

def Safety.satisfiable():
  ([Nil{}],(Nil{},(0n,(0n,{==}))))

# The captured tree, with the bodies of cc_text and cc_id. The loop over the
# digits of a number is unfolded, as in the evaluation of the whole tree.
def text() -> T.Callee:
  T.Callee{2n,7n,8n,0n,C.body2()}

def name() -> T.Callee:
  T.Callee{3n,9n,10n,11n,G.expand(C.body3(),G.EmptyEnv{})}

def undefined() -> T.Callee:
  T.Callee{1n,4n,5n,6n,G.expand(C.body1(),G.EmptyEnv{})}

def says(+w: T.Words, +env: G.Env, +a: S.Atom) -> T.Says(text(),env,a,T.bytes(w)):
  {==}

def labels(+w: T.Words, +x: Nat, +env: G.Env, +a: S.Atom) -> T.Labels(name(),env,a,T.bytes(w),x):
  {==}

# cc_undef is itself such a chain of calls.
def chained(+x: Nat) ->
  {G.Block{T.tree(4n,text(),name(),undefine(x))} == G.expand(C.body1(),G.EmptyEnv{}) : G.Expr}:
  {==}

# A block runs what is in it. The run itself stays opaque here.
def block(+body: G.Expr, +env: G.Env, +result: S.Value, ok: {G.execute(body,env,S.Exact{}) == result : S.Value}) ->
  {G.execute(G.Block{body},env,S.Exact{}) == result : S.Value}:
  ok

# The same run under another name for the code.
def renamed(+code: G.Expr, +whole: G.Expr, +env: G.Env, +result: S.Value, same: {code == whole : G.Expr},
            ok: {G.execute(code,env,S.Exact{}) == result : S.Value}) -> {G.execute(whole,env,S.Exact{}) == result : S.Value}:
  %same : {G.execute(_,env,S.Exact{}) == result : S.Value}
  ok

def undefines(+x: Nat, +env: G.Env, +a: S.Atom) ->
  T.Gives(undefined(),env,a,T.bytes(named_symbol()),x,P.run(cleared(x),S.Good{a})):
  %chained(x) :
    {G.execute(_,G.Bind{6n,S.word(x),G.Bind{5n,S.view(T.bytes(named_symbol())),G.Bind{4n,S.Good{a},env}}},S.Exact{}) ==
     P.run(cleared(x),S.Good{a}) : S.Value}
  block(T.tree(4n,text(),name(),undefine(x)),
    G.Bind{6n,S.word(x),G.Bind{5n,S.view(T.bytes(named_symbol())),G.Bind{4n,S.Good{a},env}}},P.run(cleared(x),S.Good{a}),
    T.agree(text(),name(),undefine(x),G.Bind{6n,S.word(x),G.Bind{5n,S.view(T.bytes(named_symbol())),G.Bind{4n,S.Good{a},env}}},4n,a,{==},
      (+e => +b => says(undef_word(),e,b),(Unit{},
       (+e => +b => labels(given_symbol(),x,e,b),((({==},{==}),{==}),(({==},{==}),({==},({==},
        (+e => +b => says(line_break(),e,b),Unit{}))))))))))

# The type is read from the table and put in slot 19 of cc_type.
def type_body() -> G.Expr:
  G.Let{18n,T.name_call(18n,name(),named_type(),19n),G.Name{18n}}

def type_of(+body: G.Expr) -> G.Expr:
  G.Call{5n,G.Let{18n,G.Name{1n},G.Let{19n,G.Column{G.Member{0n,11n},G.Pair{G.Name{2n},G.Integer{1n}}},G.Block{body}}}}

def at_text(+w: T.Words, +rest: G.Expr) -> G.Expr:
  G.Let{1n,T.text_call(1n,text(),w),rest}

def at_name(+c: T.Callee, +rest: G.Expr) -> G.Expr:
  G.Let{1n,T.name_call(1n,c,named_symbol(),2n),rest}

def from_type(+t: Nat) -> G.Expr:
  G.Let{1n,type_of(type_body()),T.tree(1n,text(),name(),ending(t))}

def tree(+t: Nat) -> G.Expr:
  at_name(undefined(),at_text(define_word(),at_name(name(),at_text(space(),from_type(t)))))

def spelled(+symbols: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +symbol: Nat, +target: Nat, +t: Nat) ->
  {G.Block{tree(t)} == G.prepare(C.tree(),C.inputs(symbols,xs,symbol,target)) : G.Expr}:
  {==}

# The parameters are not changed by the calls.
def Params(+env: G.Env, +types: S.Value, +s: Nat, +t: Nat) -> Data:
  +Sigma<{G.lookup(env,0n) == types : S.Value},_ =>
    +Sigma<{G.lookup(env,2n) == S.word(s) : S.Value},_ => {G.lookup(env,3n) == S.word(t) : S.Value}>>

def row(+env: G.Env, +types: S.Value, +s: Nat, +t: Nat, known: Params(env,types,s,t)) -> {G.lookup(env,2n) == S.word(s) : S.Value}:
  (table,others) = known
  (held,last) = others
  held

def arguments(+v: S.Value, +a: S.Atom, +env: G.Env) -> G.Env:
  G.Bind{19n,v,G.Bind{18n,S.Good{a},env}}

def type_text(+c: Nat, +a: S.Atom) -> S.Value:
  S.chain(P.name(S.Good{a},T.bytes(named_type()),c),+w => w)

def type_model(+c: Nat, +a: S.Atom) -> {type_text(c,a) == Model.callee3(S.Good{a},S.word(c)) : S.Value}:
  {==}

def typed_body(+c: Nat, +env: G.Env, +a: S.Atom) ->
  {G.execute(type_body(),arguments(S.word(c),a,env),S.Exact{}) == type_text(c,a) : S.Value}:
  renamed(G.Let{18n,T.name_call(18n,name(),named_type(),19n),G.Name{18n}},type_body(),arguments(S.word(c),a,env),type_text(c,a),{==},
    T.step(18n,T.name_call(18n,name(),named_type(),19n),G.Name{18n},arguments(S.word(c),a,env),P.name(S.Good{a},T.bytes(named_type()),c),
      +w => w,{==},
      T.named(name(),named_type(),19n,c,arguments(S.word(c),a,env),18n,a,{==},Unit{},{==},{==},{==},
        labels(named_type(),c,arguments(S.word(c),a,env),a)),+b => {==}))

# A missing row stops both. The body stays opaque here.
def typed_call(+inside: Bool, +c: Nat, +body: G.Expr, +env: G.Env, +a: S.Atom,
               ok: {G.execute(body,arguments(S.word(c),a,env),S.Exact{}) == Model.callee3(S.Good{a},S.word(c)) : S.Value}) ->
  {S.bind(S.within(inside,S.word(c)),+v => G.execute(G.Block{body},arguments(v,a,env),S.Exact{})) ==
   Model.callee3(S.Good{a},S.within(inside,S.word(c))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: ok

def type_read(+body: G.Expr, +types: S.Value, +s: Nat, +t: Nat, +env: G.Env, +a: S.Atom, known: Params(env,types,s,t)) ->
  {G.execute(type_of(body),G.Bind{1n,S.Good{a},env},S.Exact{}) ==
   S.bind(read(types,s),+v => G.execute(G.Block{body},arguments(v,a,G.Bind{1n,S.Good{a},env}),S.Exact{})) : S.Value}:
  (table,others) = known
  (held,last) = others
  +goal = S.bind(read(types,s),+v => G.execute(G.Block{body},arguments(v,a,G.Bind{1n,S.Good{a},env}),S.Exact{}))
  %Equal.sym(S.Value,G.lookup(env,0n),types,table) :
    {S.bind(S.apply(~S.column,S.member(_,11n),S.apply(~S.pair,G.lookup(env,2n),S.word(1n))),
       +v => G.execute(G.Block{body},arguments(v,a,G.Bind{1n,S.Good{a},env}),S.Exact{})) == goal : S.Value}
  %Equal.sym(S.Value,G.lookup(env,2n),S.word(s),held) :
    {S.bind(S.apply(~S.column,S.member(types,11n),S.apply(~S.pair,_,S.word(1n))),
       +v => G.execute(G.Block{body},arguments(v,a,G.Bind{1n,S.Good{a},env}),S.Exact{})) == goal : S.Value}
  {==}

def type_step(+symbols: List<&2,List<&2,Nat>>, +s: Nat, +t: Nat, +env: G.Env, +a: S.Atom, +known: Params(env,program(symbols),s,t)) ->
  {G.execute(type_of(type_body()),G.Bind{1n,S.Good{a},env},S.Exact{}) == Model.callee3(S.Good{a},read(program(symbols),s)) : S.Value}:
  +c = S.cell(S.row_at(symbols,s),1n)
  Equal.trans(S.Value,G.execute(type_of(type_body()),G.Bind{1n,S.Good{a},env},S.Exact{}),
    S.bind(read(program(symbols),s),+v => G.execute(G.Block{type_body()},arguments(v,a,G.Bind{1n,S.Good{a},env}),S.Exact{})),
    Model.callee3(S.Good{a},read(program(symbols),s)),
    type_read(type_body(),program(symbols),s,t,env,a,known),
    typed_call(Nat.is_lt(s,S.rows(symbols)),c,type_body(),G.Bind{1n,S.Good{a},env},a,
      Equal.trans(S.Value,G.execute(type_body(),arguments(S.word(c),a,G.Bind{1n,S.Good{a},env}),S.Exact{}),type_text(c,a),Model.callee3(S.Good{a},S.word(c)),
        typed_body(c,G.Bind{1n,S.Good{a},env},a),type_model(c,a))))

def closing(+env: G.Env, +types: S.Value, +s: Nat, +t: Nat, +a: S.Atom, known: Params(env,types,s,t)) ->
  {G.execute(T.tree(1n,text(),name(),ending(t)),G.Bind{1n,S.Good{a},env},S.Exact{}) == P.run(last(t),S.Good{a}) : S.Value}:
  (table,others) = known
  (row,held) = others
  T.agree(text(),name(),ending(t),G.Bind{1n,S.Good{a},env},1n,a,{==},
    (+e => +b => says(address(),e,b),(Unit{},
     (+e => +b => labels(named_target(),t,e,b),(Unit{},((held,{==}),({==},({==},
      (+e => +b => says(close(),e,b),Unit{})))))))))

# One step of the chain. The first equation unfolds only the code.
def next(+call: G.Expr, +rest: G.Expr, +whole: G.Expr, +env: G.Env, +a: S.Atom, +result: S.Value, then: @+v:S.Value -> S.Value,
         same: {G.Let{1n,call,rest} == whole : G.Expr}, writes: {G.replaces(1n,call) == Nat.is_eq(1n,1n) : Bool},
         called: {G.execute(call,G.Bind{1n,S.Good{a},env},S.Exact{}) == result : S.Value},
         others: @+b:S.Atom -> {G.execute(rest,G.Bind{1n,S.Good{b},G.Bind{1n,S.Good{a},env}},S.Exact{}) == then(S.Good{b}) : S.Value}) ->
  {G.execute(whole,G.Bind{1n,S.Good{a},env},S.Exact{}) == S.chain(result,then) : S.Value}:
  %same : {G.execute(_,G.Bind{1n,S.Good{a},env},S.Exact{}) == S.chain(result,then) : S.Value}
  T.step(1n,call,rest,G.Bind{1n,S.Good{a},env},result,then,writes,called,others)

def from_type_step(+symbols: List<&2,List<&2,Nat>>, +s: Nat, +t: Nat, +env: G.Env, +a: S.Atom, +known: Params(env,program(symbols),s,t)) ->
  {G.execute(from_type(t),G.Bind{1n,S.Good{a},env},S.Exact{}) == after_space(read(program(symbols),s),t,S.Good{a}) : S.Value}:
  next(type_of(type_body()),T.tree(1n,text(),name(),ending(t)),
    from_type(t),env,a,Model.callee3(S.Good{a},read(program(symbols),s)),
    +c => P.run(last(t),c),{==},{==},type_step(symbols,s,t,env,a,known),+b => closing(G.Bind{1n,S.Good{a},env},program(symbols),s,t,b,known))

def space_step(+symbols: List<&2,List<&2,Nat>>, +s: Nat, +t: Nat, +env: G.Env, +a: S.Atom, +known: Params(env,program(symbols),s,t)) ->
  {G.execute(at_text(space(),from_type(t)),G.Bind{1n,S.Good{a},env},S.Exact{}) == after_name(read(program(symbols),s),t,S.Good{a}) : S.Value}:
  next(T.text_call(1n,text(),space()),from_type(t),
    at_text(space(),from_type(t)),env,a,P.put(S.Good{a},T.bytes(space())),+c => after_space(read(program(symbols),s),t,c),{==},{==},
    T.said(text(),space(),G.Bind{1n,S.Good{a},env},1n,a,{==},Unit{},says(space(),G.Bind{1n,S.Good{a},env},a)),
    +b => from_type_step(symbols,s,t,G.Bind{1n,S.Good{a},env},b,known))

def name_step(+symbols: List<&2,List<&2,Nat>>, +s: Nat, +t: Nat, +env: G.Env, +a: S.Atom, +known: Params(env,program(symbols),s,t)) ->
  {G.execute(at_name(name(),at_text(space(),from_type(t))),G.Bind{1n,S.Good{a},env},S.Exact{}) ==
   after_define(read(program(symbols),s),s,t,S.Good{a}) : S.Value}:
  next(T.name_call(1n,name(),named_symbol(),2n),at_text(space(),from_type(t)),
    at_name(name(),at_text(space(),from_type(t))),env,a,P.name(S.Good{a},T.bytes(named_symbol()),s),
    +c => after_name(read(program(symbols),s),t,c),{==},{==},
    T.named(name(),named_symbol(),2n,s,G.Bind{1n,S.Good{a},env},1n,a,{==},Unit{},row(env,program(symbols),s,t,known),{==},{==},labels(named_symbol(),s,G.Bind{1n,S.Good{a},env},a)),
    +b => space_step(symbols,s,t,G.Bind{1n,S.Good{a},env},b,known))

def define_step(+symbols: List<&2,List<&2,Nat>>, +s: Nat, +t: Nat, +env: G.Env, +a: S.Atom, +known: Params(env,program(symbols),s,t)) ->
  {G.execute(at_text(define_word(),at_name(name(),at_text(space(),from_type(t)))),G.Bind{1n,S.Good{a},env},S.Exact{}) ==
   after_undefine(read(program(symbols),s),s,t,S.Good{a}) : S.Value}:
  next(T.text_call(1n,text(),define_word()),at_name(name(),at_text(space(),from_type(t))),
    at_text(define_word(),at_name(name(),at_text(space(),from_type(t)))),env,a,P.put(S.Good{a},T.bytes(define_word())),
    +c => after_define(read(program(symbols),s),s,t,c),{==},{==},
    T.said(text(),define_word(),G.Bind{1n,S.Good{a},env},1n,a,{==},Unit{},says(define_word(),G.Bind{1n,S.Good{a},env},a)),
    +b => name_step(symbols,s,t,G.Bind{1n,S.Good{a},env},b,known))

def translation(+symbols: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +symbol: Nat, +target: Nat) ->
  {Model.run(symbols,xs,symbol,target) == G.eval(C.tree(),C.inputs(symbols,xs,symbol,target),S.Exact{}) : S.Value}:
  +s = S.bits64(symbol)
  +t = S.bits64(target)
  +env = C.inputs(symbols,xs,symbol,target)
  +a : S.Atom = S.Buffer{xs,Nil{}}
  +v = read(program(symbols),s)
  %Equal.sym(S.Value,Model.run(symbols,xs,symbol,target),staged(xs,v,s,t),stages(symbols,xs,symbol,target)) :
    {_ == G.eval(C.tree(),env,S.Exact{}) : S.Value}
  %spelled(symbols,xs,symbol,target,t) : {staged(xs,v,s,t) == G.execute(_,env,S.Exact{}) : S.Value}
  Equal.sym(S.Value,G.execute(G.Block{tree(t)},env,S.Exact{}),staged(xs,v,s,t),
    block(tree(t),env,staged(xs,v,s,t),
      renamed(G.Let{1n,T.name_call(1n,undefined(),named_symbol(),2n),at_text(define_word(),at_name(name(),at_text(space(),from_type(t))))},tree(t),env,staged(xs,v,s,t),{==},
        T.step(1n,T.name_call(1n,undefined(),named_symbol(),2n),at_text(define_word(),at_name(name(),at_text(space(),from_type(t)))),
          env,P.run(cleared(s),S.Good{a}),+c => after_undefine(v,s,t,c),{==},
          T.given(undefined(),named_symbol(),2n,s,env,1n,a,P.run(cleared(s),S.Good{a}),{==},Unit{},{==},{==},{==},undefines(s,env,a)),
          +b => define_step(symbols,s,t,env,b,({==},({==},{==})))))))
