import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./AppendSteps.bend as Steps
import ./Fields.bend as Fields
import ./Goose.bend as G
import ./Model.bend as Model
import ./Parts.bend as Parts
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Safety.bend as Safety

def parts(+name: List<&2,Nat>,+object: Nat,+packed: Bool,+field: Nat,+offset: Nat,+value: Nat) -> P.Parts:
  L.store(packed,name,B.low(64n,object),B.low(64n,field),B.low(64n,offset),B.low(64n,value))

def written(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+packed: Bool,+field: Nat,+offset: Nat,+value: Nat) ->
  {P.run(parts(name,object,packed,field,offset,value),S.buffer(xs)) == P.result(xs,P.text(parts(name,object,packed,field,offset,value))) : S.Value}:
  match packed:
    case True{}:
      P.appended(parts(name,object,True{},field,offset,value),xs,Nil{},(P.masked(64n,object),P.masked(64n,field),P.masked(64n,value),Unit{}))
    case False{}:
      P.appended(parts(name,object,False{},field,offset,value),xs,Nil{},
        (P.masked(64n,object),P.masked(64n,offset),P.masked(64n,value),P.masked(64n,value),Unit{}))

def modelled(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+packed: Bool,+field: Nat,+offset: Nat,+value: Nat) ->
  {Model.run(xs,name,object,packed,field,offset,value) == P.run(parts(name,object,packed,field,offset,value),S.buffer(xs)) : S.Value}:
  match packed:
    case True{}: {==}
    case False{}: {==}

# The three functions that the source calls, with their loops expanded.
def copy() -> G.Expr:
  C.body2()

def digits() -> G.Expr:
  G.expand(C.body3(),G.EmptyEnv{})

def label(+copy: G.Expr,+digits: G.Expr) -> G.Expr:
  G.Block{G.Let{8n,G.Call{2n,G.Let{11n,G.Name{8n},G.Let{12n,G.Name{9n},copy}}},
    G.Let{8n,G.Call{3n,G.Let{13n,G.Name{8n},G.Let{14n,G.Name{10n},digits}}},G.Name{8n}}}}

def append(+copy: G.Expr,+bytes: List<&2,Nat>) -> G.Expr:
  G.Call{2n,G.Let{11n,G.Name{7n},G.Let{12n,G.Literal{bytes},copy}}}

def number(+digits: G.Expr,+x: G.Expr) -> G.Expr:
  G.Call{3n,G.Let{13n,G.Name{7n},G.Let{14n,x,digits}}}

def named(+body: G.Expr,+bytes: G.Expr,+x: G.Expr) -> G.Expr:
  G.Call{1n,G.Let{8n,G.Name{7n},G.Let{9n,bytes,G.Let{10n,x,body}}}}

# Each body appends its text in any environment.
def Copies(+copy: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+env: G.Env) -> Type:
  {G.execute(copy,G.Bind{12n,S.view(bytes),G.Bind{11n,P.result(xs,ys),env}},S.Exact{}) == P.result(xs,S.concat(ys,bytes)) : S.Value}

def Counts(+digits: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+x: Nat,+env: G.Env) -> Type:
  {G.execute(digits,G.Bind{14n,S.word(x),G.Bind{13n,P.result(xs,ys),env}},S.Exact{}) == P.result(xs,S.concat(ys,S.signed_digits(x))) : S.Value}

def Labels(+body: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+x: Nat,+env: G.Env) -> Type:
  {G.execute(body,G.Bind{10n,S.word(x),G.Bind{9n,S.view(bytes),G.Bind{8n,P.result(xs,ys),env}}},S.Exact{}) ==
   P.result(xs,S.concat(ys,S.concat(bytes,S.signed_digits(x)))) : S.Value}

def copies(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+env: G.Env) -> Copies(copy(),xs,ys,bytes,env):
  P.placed(xs,ys,bytes)

def counts(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+x: Nat,+env: G.Env,fit: {B.low(64n,x) == x : Nat}) -> Counts(digits(),xs,ys,x,env):
  P.integer(xs,ys,x,fit)

def inner(+bytes: List<&2,Nat>,+x: Nat,+start: S.Value,+env: G.Env) -> G.Env:
  G.Bind{10n,S.word(x),G.Bind{9n,S.view(bytes),G.Bind{8n,start,env}}}

def labelled(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+x: Nat,+env: G.Env,
             first: Copies(copy,xs,ys,bytes,inner(bytes,x,P.result(xs,ys),env)),
             second: Counts(digits,xs,S.concat(ys,bytes),x,G.Bind{8n,P.result(xs,S.concat(ys,bytes)),inner(bytes,x,P.result(xs,ys),env)})) ->
  Labels(label(copy,digits),xs,ys,bytes,x,env):
  +here = inner(bytes,x,P.result(xs,ys),env)
  +there : G.Env = G.Bind{8n,P.result(xs,S.concat(ys,bytes)),here}
  +p : S.Policy = S.Exact{}
  +one = G.execute(copy,G.Bind{12n,S.view(bytes),G.Bind{11n,P.result(xs,ys),here}},p)
  +two = G.execute(digits,G.Bind{14n,S.word(x),G.Bind{13n,P.result(xs,S.concat(ys,bytes)),there}},p)
  +out : S.Atom = S.Buffer{xs,S.concat(S.concat(ys,bytes),S.signed_digits(x))}
  %Parts.assoc(ys,bytes,S.signed_digits(x)) : {G.execute(label(copy,digits),here,p) == P.result(xs,_) : S.Value}
  Steps.continued(True{},one,S.Buffer{xs,S.concat(ys,bytes)},8n,
    G.Let{8n,G.Call{3n,G.Let{13n,G.Name{8n},G.Let{14n,G.Name{10n},digits}}},G.Name{8n}},here,S.Good{out},first,
    P.through(two,out,second))

def labels(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+x: Nat,+env: G.Env,fit: {B.low(64n,x) == x : Nat}) ->
  Labels(label(copy(),digits()),xs,ys,bytes,x,env):
  +here = inner(bytes,x,P.result(xs,ys),env)
  labelled(copy(),digits(),xs,ys,bytes,x,env,copies(xs,ys,bytes,here),
    counts(xs,S.concat(ys,bytes),x,G.Bind{8n,P.result(xs,S.concat(ys,bytes)),here},fit))

# NAME.fFIELD=g_vVALUE; and a newline.
def member_steps(+copy: G.Expr,+digits: G.Expr,+name: List<&2,Nat>,+object: Nat,+field: Nat,+value: Nat) -> Steps.Steps:
  +body = label(copy,digits)
  Steps.NameStep{named(body,G.Name{1n},G.Name{2n}),name,S.signed_digits(object),
    Steps.NameStep{named(body,G.Literal{[46n,102n]},G.Name{4n}),[46n,102n],S.signed_digits(field),
      Steps.MoreSteps{append(copy,[61n]),[61n],
        Steps.NameStep{named(body,G.Literal{L.local()},G.Name{6n}),L.local(),S.signed_digits(value),
          Steps.LastStep{append(copy,[59n,10n]),[59n,10n]}}}}}

def positive(+copy: G.Expr,+digits: G.Expr) -> G.Expr:
  G.If{G.Binary{S.SignedGt{},G.Name{5n},G.Integer{0n}},
    G.Block{G.Let{7n,append(copy,[43n]),number(digits,G.Name{5n})}},G.Name{7n}}

def copied_steps(+copy: G.Expr,+digits: G.Expr,+name: List<&2,Nat>,+object: Nat,+more: Bool,+offset: Nat,+value: Nat) -> Steps.Steps:
  +body = label(copy,digits)
  Steps.MoreSteps{append(copy,L.copy()),L.copy(),
    Steps.NameStep{named(body,G.Name{1n},G.Name{2n}),name,S.signed_digits(object),
      Steps.MoreSteps{positive(copy,digits),P.option(more,[43n],offset),
        Steps.MoreSteps{append(copy,[44n,38n]),[44n,38n],
          Steps.NameStep{named(body,G.Literal{L.local()},G.Name{6n}),L.local(),S.signed_digits(value),
            Steps.MoreSteps{append(copy,L.size()),L.size(),
              Steps.NameStep{named(body,G.Literal{L.local()},G.Name{6n}),L.local(),S.signed_digits(value),
                Steps.LastStep{append(copy,[41n,59n,10n]),[41n,59n,10n]}}}}}}}}

# The captured tree is exactly these steps.
def program(+member: G.Expr,+copied: G.Expr) -> G.Expr:
  G.Block{G.Let{7n,G.Member{0n,0n},G.Return{G.If{G.Name{3n},G.Block{member},G.Block{copied}}}}}

def steps(+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat) -> G.Expr:
  program(Steps.build(7n,member_steps(copy(),digits(),name,object,field,value)),
    Steps.build(7n,copied_steps(copy(),digits(),name,object,True{},offset,value)))

# The words are already reduced here, so the reduction is not repeated.
def env(xs: List<&2,Nat>,name: List<&2,Nat>,object: Nat,packed: Bool,field: Nat,offset: Nat,value: Nat) -> G.Env:
  G.Bind{6n,S.word(value),G.Bind{5n,S.word(offset),G.Bind{4n,S.word(field),G.Bind{3n,S.bit(packed),G.Bind{2n,S.word(object),
    G.Bind{1n,S.view(name),G.Bind{0n,S.put(0n,S.buffer(xs),S.blank()),G.EmptyEnv{}}}}}}}}

def shape(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+packed: Bool,+field: Nat,+offset: Nat,+value: Nat) ->
  {G.prepare(C.tree(),env(xs,name,object,packed,field,offset,value)) == steps(name,object,field,offset,value) : G.Expr}:
  {==}

# One call of each function, from its body. The operands are whatever
# evaluates to the bytes and the word in the frame of the call.
def appended(+copy: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+env: G.Env,
             ok: Copies(copy,xs,ys,bytes,Steps.at(7n,xs,ys,env))) ->
  {G.execute(append(copy,bytes),Steps.at(7n,xs,ys,env),S.Exact{}) == P.result(xs,S.concat(ys,bytes)) : S.Value}:
  ok

def operands(+bytes: G.Expr,+x: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+text: List<&2,Nat>,+word: Nat,+here: G.Env) -> Type:
  {G.execute(bytes,G.Bind{8n,P.result(xs,ys),here},S.Exact{}) == S.view(text) : S.Value} &
    {G.execute(x,G.Bind{9n,S.view(text),G.Bind{8n,P.result(xs,ys),here}},S.Exact{}) == S.word(word) : S.Value}

def entered(+body: G.Expr,+bytes: G.Expr,+x: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+text: List<&2,Nat>,+word: Nat,+env: G.Env,
            args: operands(bytes,x,xs,ys,text,word,Steps.at(7n,xs,ys,env)),ok: Labels(body,xs,ys,text,word,Steps.at(7n,xs,ys,env))) ->
  {G.execute(named(body,bytes,x),Steps.at(7n,xs,ys,env),S.Exact{}) == P.result(xs,S.concat(ys,S.concat(text,S.signed_digits(word)))) : S.Value}:
  (one,two) = args
  +start : G.Env = G.Bind{8n,P.result(xs,ys),Steps.at(7n,xs,ys,env)}
  +next : G.Env = G.Bind{9n,S.view(text),start}
  +goal = P.result(xs,S.concat(ys,S.concat(text,S.signed_digits(word))))
  Steps.continued(G.replaces(9n,bytes),G.execute(bytes,start,S.Exact{}),S.View{0n,S.count(text),text},9n,G.Let{10n,x,body},start,goal,one,
    Steps.continued(G.replaces(10n,x),G.execute(x,next,S.Exact{}),S.Word{word},10n,body,next,goal,two,ok))

def Fits(x: Nat) -> Type:
  +x = x
  {B.low(64n,x) == x : Nat}

def label_text(+bytes: List<&2,Nat>,+x: Nat) -> List<&2,Nat>:
  S.concat(bytes,S.signed_digits(x))

def member_facts(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat) -> Type:
  +e0 = env(xs,name,object,True{},field,offset,value)
  +y0 : List<&2,Nat> = Nil{}
  +y1 = S.concat(y0,label_text(name,object))
  +y2 = S.concat(y1,label_text([46n,102n],field))
  +y3 = S.concat(y2,[61n])
  +y4 = S.concat(y3,label_text(L.local(),value))
  +e1 = Steps.at(7n,xs,y0,e0)
  +e2 = Steps.at(7n,xs,y1,e1)
  +e3 = Steps.at(7n,xs,y2,e2)
  +e4 = Steps.at(7n,xs,y3,e3)
  Labels(label(copy,digits),xs,y0,name,object,Steps.at(7n,xs,y0,e0)) &
    Labels(label(copy,digits),xs,y1,[46n,102n],field,Steps.at(7n,xs,y1,e1)) &
    Copies(copy,xs,y2,[61n],Steps.at(7n,xs,y2,e2)) &
    Labels(label(copy,digits),xs,y3,L.local(),value,Steps.at(7n,xs,y3,e3)) &
    Copies(copy,xs,y4,[59n,10n],Steps.at(7n,xs,y4,e4))

def member_joined(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,
                 facts: member_facts(copy,digits,xs,name,object,field,offset,value)) ->
  Steps.Runs(7n,member_steps(copy,digits,name,object,field,value),xs,Nil{},env(xs,name,object,True{},field,offset,value)):
  (h1,h2,h3,h4,h5) = facts
  +e0 = env(xs,name,object,True{},field,offset,value)
  +y0 : List<&2,Nat> = Nil{}
  +y1 = S.concat(y0,label_text(name,object))
  +y2 = S.concat(y1,label_text([46n,102n],field))
  +y3 = S.concat(y2,[61n])
  +y4 = S.concat(y3,label_text(L.local(),value))
  +e1 = Steps.at(7n,xs,y0,e0)
  +e2 = Steps.at(7n,xs,y1,e1)
  +e3 = Steps.at(7n,xs,y2,e2)
  +e4 = Steps.at(7n,xs,y3,e3)
  (entered(label(copy,digits),G.Name{1n},G.Name{2n},xs,y0,name,object,e0,({==},{==}),h1),
    (entered(label(copy,digits),G.Literal{[46n,102n]},G.Name{4n},xs,y1,[46n,102n],field,e1,({==},{==}),h2),
      (appended(copy,xs,y2,[61n],e2,h3),
        (entered(label(copy,digits),G.Literal{L.local()},G.Name{6n},xs,y3,L.local(),value,e3,({==},{==}),h4),
          appended(copy,xs,y4,[59n,10n],e4,h5)))))

def member_runs(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,
                o: Fits(object),f: Fits(field),v: Fits(value)) ->
  Steps.Runs(7n,member_steps(copy(),digits(),name,object,field,value),xs,Nil{},env(xs,name,object,True{},field,offset,value)):
  +e0 = env(xs,name,object,True{},field,offset,value)
  +y0 : List<&2,Nat> = Nil{}
  +y1 = S.concat(y0,label_text(name,object))
  +y2 = S.concat(y1,label_text([46n,102n],field))
  +y3 = S.concat(y2,[61n])
  +y4 = S.concat(y3,label_text(L.local(),value))
  +e1 = Steps.at(7n,xs,y0,e0)
  +e2 = Steps.at(7n,xs,y1,e1)
  +e3 = Steps.at(7n,xs,y2,e2)
  +e4 = Steps.at(7n,xs,y3,e3)
  member_joined(copy(),digits(),xs,name,object,field,offset,value,
    (labels(xs,y0,name,object,Steps.at(7n,xs,y0,e0),o),
     labels(xs,y1,[46n,102n],field,Steps.at(7n,xs,y1,e1),f),
     copies(xs,y2,[61n],Steps.at(7n,xs,y2,e2)),
     labels(xs,y3,L.local(),value,Steps.at(7n,xs,y3,e3),v),
     copies(xs,y4,[59n,10n],Steps.at(7n,xs,y4,e4))))

def optional(+on: Bool,+first: S.Value,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+x: Nat,
             ok: {first == P.result(xs,S.concat(ys,S.concat(bytes,S.signed_digits(x)))) : S.Value}) ->
  {S.choose(S.bit(on),first,P.result(xs,ys)) == P.result(xs,S.concat(ys,P.option(on,bytes,x))) : S.Value}:
  match on:
    case True{}: ok
    case False{}:
      %Equal.sym(List<&2,Nat>,S.concat(ys,Nil{}),ys,Fields.empty(ys)) : {P.result(xs,ys) == P.result(xs,_) : S.Value}
      {==}

# The word of the condition is the word that is written.
def tested(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+x: Nat,+env: G.Env,
           word: {G.execute(G.Name{5n},Steps.at(7n,xs,ys,env),S.Exact{}) == S.word(x) : S.Value},
           ok: {G.execute(G.Let{7n,append(copy,[43n]),number(digits,G.Name{5n})},Steps.at(7n,xs,ys,env),S.Exact{}) ==
                P.result(xs,S.concat(ys,label_text([43n],x))) : S.Value}) ->
  {G.execute(positive(copy,digits),Steps.at(7n,xs,ys,env),S.Exact{}) ==
   P.result(xs,S.concat(ys,P.option(Cmp.is_gt(Z.compare(x,0n)),[43n],x))) : S.Value}:
  +here = Steps.at(7n,xs,ys,env)
  +first = G.execute(G.Let{7n,append(copy,[43n]),number(digits,G.Name{5n})},here,S.Exact{})
  %Equal.sym(S.Value,G.execute(G.Name{5n},here,S.Exact{}),S.word(x),word) :
    {S.choose(S.binary(S.SignedGt{},S.Exact{},_,S.word(0n)),first,P.result(xs,ys)) ==
     P.result(xs,S.concat(ys,P.option(Cmp.is_gt(Z.compare(x,0n)),[43n],x))) : S.Value}
  optional(Cmp.is_gt(Z.compare(x,0n)),first,xs,ys,[43n],x,ok)

def counted(+digits: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+x: Nat,+env: G.Env,
            word: {G.execute(G.Name{5n},G.Bind{13n,P.result(xs,ys),Steps.at(7n,xs,ys,env)},S.Exact{}) == S.word(x) : S.Value},
            ok: Counts(digits,xs,ys,x,Steps.at(7n,xs,ys,env))) ->
  {G.execute(number(digits,G.Name{5n}),Steps.at(7n,xs,ys,env),S.Exact{}) == P.result(xs,S.concat(ys,S.signed_digits(x))) : S.Value}:
  +start : G.Env = G.Bind{13n,P.result(xs,ys),Steps.at(7n,xs,ys,env)}
  Steps.continued(False{},G.execute(G.Name{5n},start,S.Exact{}),S.Word{x},14n,digits,start,
    P.result(xs,S.concat(ys,S.signed_digits(x))),word,ok)

def Optional(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+x: Nat,+env: G.Env) -> Type:
  {G.execute(positive(copy,digits),Steps.at(7n,xs,ys,env),S.Exact{}) ==
   P.result(xs,S.concat(ys,P.option(Cmp.is_gt(Z.compare(x,0n)),[43n],x))) : S.Value}

def positive_run(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+x: Nat,+env: G.Env,
                 word: {G.execute(G.Name{5n},Steps.at(7n,xs,ys,env),S.Exact{}) == S.word(x) : S.Value},
                 later: {G.execute(G.Name{5n},G.Bind{13n,P.result(xs,S.concat(ys,[43n])),Steps.at(7n,xs,S.concat(ys,[43n]),Steps.at(7n,xs,ys,env))},S.Exact{}) == S.word(x) : S.Value},
                 fit: Fits(x)) ->
  {G.execute(positive(copy(),digits()),Steps.at(7n,xs,ys,env),S.Exact{}) ==
   P.result(xs,S.concat(ys,P.option(Cmp.is_gt(Z.compare(x,0n)),[43n],x))) : S.Value}:
  +here = Steps.at(7n,xs,ys,env)
  +zs = S.concat(ys,[43n])
  tested(copy(),digits(),xs,ys,x,env,word,
    Steps.performed(Steps.MoreSteps{append(copy(),[43n]),[43n],Steps.LastStep{number(digits(),G.Name{5n}),S.signed_digits(x)}},7n,xs,ys,env,
      (appended(copy(),xs,ys,[43n],env,copies(xs,ys,[43n],Steps.at(7n,xs,ys,env))),counted(digits(),xs,zs,x,here,later,counts(xs,zs,x,Steps.at(7n,xs,zs,here),fit)))))

def copied_facts(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat) -> Type:
  +e0 = env(xs,name,object,False{},field,offset,value)
  +y0 : List<&2,Nat> = Nil{}
  +y1 = S.concat(y0,L.copy())
  +y2 = S.concat(y1,label_text(name,object))
  +y3 = S.concat(y2,P.option(Cmp.is_gt(Z.compare(offset,0n)),[43n],offset))
  +y4 = S.concat(y3,[44n,38n])
  +y5 = S.concat(y4,label_text(L.local(),value))
  +y6 = S.concat(y5,L.size())
  +y7 = S.concat(y6,label_text(L.local(),value))
  +e1 = Steps.at(7n,xs,y0,e0)
  +e2 = Steps.at(7n,xs,y1,e1)
  +e3 = Steps.at(7n,xs,y2,e2)
  +e4 = Steps.at(7n,xs,y3,e3)
  +e5 = Steps.at(7n,xs,y4,e4)
  +e6 = Steps.at(7n,xs,y5,e5)
  +e7 = Steps.at(7n,xs,y6,e6)
  Copies(copy,xs,y0,L.copy(),Steps.at(7n,xs,y0,e0)) &
    Labels(label(copy,digits),xs,y1,name,object,Steps.at(7n,xs,y1,e1)) &
    Optional(copy,digits,xs,y2,offset,e2) &
    Copies(copy,xs,y3,[44n,38n],Steps.at(7n,xs,y3,e3)) &
    Labels(label(copy,digits),xs,y4,L.local(),value,Steps.at(7n,xs,y4,e4)) &
    Copies(copy,xs,y5,L.size(),Steps.at(7n,xs,y5,e5)) &
    Labels(label(copy,digits),xs,y6,L.local(),value,Steps.at(7n,xs,y6,e6)) &
    Copies(copy,xs,y7,[41n,59n,10n],Steps.at(7n,xs,y7,e7))

def copied_joined(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,
                 facts: copied_facts(copy,digits,xs,name,object,field,offset,value)) ->
  Steps.Runs(7n,copied_steps(copy,digits,name,object,Cmp.is_gt(Z.compare(offset,0n)),offset,value),xs,Nil{},env(xs,name,object,False{},field,offset,value)):
  (h1,h2,h3,h4,h5,h6,h7,h8) = facts
  +e0 = env(xs,name,object,False{},field,offset,value)
  +y0 : List<&2,Nat> = Nil{}
  +y1 = S.concat(y0,L.copy())
  +y2 = S.concat(y1,label_text(name,object))
  +y3 = S.concat(y2,P.option(Cmp.is_gt(Z.compare(offset,0n)),[43n],offset))
  +y4 = S.concat(y3,[44n,38n])
  +y5 = S.concat(y4,label_text(L.local(),value))
  +y6 = S.concat(y5,L.size())
  +y7 = S.concat(y6,label_text(L.local(),value))
  +e1 = Steps.at(7n,xs,y0,e0)
  +e2 = Steps.at(7n,xs,y1,e1)
  +e3 = Steps.at(7n,xs,y2,e2)
  +e4 = Steps.at(7n,xs,y3,e3)
  +e5 = Steps.at(7n,xs,y4,e4)
  +e6 = Steps.at(7n,xs,y5,e5)
  +e7 = Steps.at(7n,xs,y6,e6)
  (appended(copy,xs,y0,L.copy(),e0,h1),
    (entered(label(copy,digits),G.Name{1n},G.Name{2n},xs,y1,name,object,e1,({==},{==}),h2),
      (h3,
        (appended(copy,xs,y3,[44n,38n],e3,h4),
          (entered(label(copy,digits),G.Literal{L.local()},G.Name{6n},xs,y4,L.local(),value,e4,({==},{==}),h5),
            (appended(copy,xs,y5,L.size(),e5,h6),
              (entered(label(copy,digits),G.Literal{L.local()},G.Name{6n},xs,y6,L.local(),value,e6,({==},{==}),h7),
                appended(copy,xs,y7,[41n,59n,10n],e7,h8))))))))

def copied_runs(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,
                o: Fits(object),d: Fits(offset),v: Fits(value),again: Fits(value)) ->
  Steps.Runs(7n,copied_steps(copy(),digits(),name,object,Cmp.is_gt(Z.compare(offset,0n)),offset,value),xs,Nil{},env(xs,name,object,False{},field,offset,value)):
  +e0 = env(xs,name,object,False{},field,offset,value)
  +y0 : List<&2,Nat> = Nil{}
  +y1 = S.concat(y0,L.copy())
  +y2 = S.concat(y1,label_text(name,object))
  +y3 = S.concat(y2,P.option(Cmp.is_gt(Z.compare(offset,0n)),[43n],offset))
  +y4 = S.concat(y3,[44n,38n])
  +y5 = S.concat(y4,label_text(L.local(),value))
  +y6 = S.concat(y5,L.size())
  +y7 = S.concat(y6,label_text(L.local(),value))
  +e1 = Steps.at(7n,xs,y0,e0)
  +e2 = Steps.at(7n,xs,y1,e1)
  +e3 = Steps.at(7n,xs,y2,e2)
  +e4 = Steps.at(7n,xs,y3,e3)
  +e5 = Steps.at(7n,xs,y4,e4)
  +e6 = Steps.at(7n,xs,y5,e5)
  +e7 = Steps.at(7n,xs,y6,e6)
  copied_joined(copy(),digits(),xs,name,object,field,offset,value,
    (copies(xs,y0,L.copy(),Steps.at(7n,xs,y0,e0)),
     labels(xs,y1,name,object,Steps.at(7n,xs,y1,e1),o),
     positive_run(xs,y2,offset,e2,{==},{==},d),
     copies(xs,y3,[44n,38n],Steps.at(7n,xs,y3,e3)),
     labels(xs,y4,L.local(),value,Steps.at(7n,xs,y4,e4),v),
     copies(xs,y5,L.size(),Steps.at(7n,xs,y5,e5)),
     labels(xs,y6,L.local(),value,Steps.at(7n,xs,y6,e6),again),
     copies(xs,y7,[41n,59n,10n],Steps.at(7n,xs,y7,e7))))

# The flag selects one list of steps.
def opened(+packed: Bool,+member: G.Expr,+copied: G.Expr,+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat) ->
  {G.execute(program(member,copied),env(xs,name,object,packed,field,offset,value),S.Exact{}) ==
   S.choose(S.bit(packed),G.execute(member,Steps.at(7n,xs,Nil{},env(xs,name,object,packed,field,offset,value)),S.Exact{}),
     G.execute(copied,Steps.at(7n,xs,Nil{},env(xs,name,object,packed,field,offset,value)),S.Exact{})) : S.Value}:
  {==}

def selected(+packed: Bool,+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,
             o: Fits(object),f: Fits(field),d: Fits(offset),v: Fits(value),again: Fits(value)) ->
  {S.choose(S.bit(packed),
     G.execute(Steps.build(7n,member_steps(copy(),digits(),name,object,field,value)),Steps.at(7n,xs,Nil{},env(xs,name,object,packed,field,offset,value)),S.Exact{}),
     G.execute(Steps.build(7n,copied_steps(copy(),digits(),name,object,Cmp.is_gt(Z.compare(offset,0n)),offset,value)),
       Steps.at(7n,xs,Nil{},env(xs,name,object,packed,field,offset,value)),S.Exact{})) ==
   P.result(xs,P.text(L.store(packed,name,object,field,offset,value))) : S.Value}:
  match packed:
    case True{}:
      Steps.performed(member_steps(copy(),digits(),name,object,field,value),7n,xs,Nil{},env(xs,name,object,True{},field,offset,value),
        member_runs(xs,name,object,field,offset,value,o,f,v))
    case False{}:
      Steps.performed(copied_steps(copy(),digits(),name,object,Cmp.is_gt(Z.compare(offset,0n)),offset,value),7n,xs,Nil{},
        env(xs,name,object,False{},field,offset,value),copied_runs(xs,name,object,field,offset,value,o,d,v,again))

def reduced(+packed: Bool,+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,
            o: Fits(object),f: Fits(field),d: Fits(offset),v: Fits(value),again: Fits(value)) ->
  {G.eval(C.tree(),env(xs,name,object,packed,field,offset,value),S.Exact{}) ==
   P.result(xs,P.text(L.store(packed,name,object,field,offset,value))) : S.Value}:
  +inputs = env(xs,name,object,packed,field,offset,value)
  +p : S.Policy = S.Exact{}
  +member = Steps.build(7n,member_steps(copy(),digits(),name,object,field,value))
  +copied = Steps.build(7n,copied_steps(copy(),digits(),name,object,Cmp.is_gt(Z.compare(offset,0n)),offset,value))
  +here = Steps.at(7n,xs,Nil{},inputs)
  +run = G.execute(program(member,copied),inputs,p)
  +apart = S.choose(S.bit(packed),G.execute(member,here,p),G.execute(copied,here,p))
  +out = P.result(xs,P.text(L.store(packed,name,object,field,offset,value)))
  Equal.trans(S.Value,G.eval(C.tree(),inputs,p),run,out,
    Steps.prepared(C.tree(),program(member,copied),inputs,p,shape(xs,name,object,packed,field,offset,value)),
    Equal.trans(S.Value,run,apart,out,opened(packed,member,copied,xs,name,object,field,offset,value),
      selected(packed,xs,name,object,field,offset,value,o,f,d,v,again)))

def captured(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+packed: Bool,+field: Nat,+offset: Nat,+value: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,name,object,packed,field,offset,value),S.Exact{}) ==
   P.result(xs,P.text(parts(name,object,packed,field,offset,value))) : S.Value}:
  +o = B.low(64n,object)
  +f = B.low(64n,field)
  +d = B.low(64n,offset)
  +v = B.low(64n,value)
  Steps.moved(C.tree(),env(xs,name,o,packed,f,d,v),C.inputs(xs,name,object,packed,field,offset,value),S.Exact{},
    P.result(xs,P.text(parts(name,object,packed,field,offset,value))),{==},
    reduced(packed,xs,name,o,f,d,v,P.masked(64n,object),P.masked(64n,field),P.masked(64n,offset),P.masked(64n,value),P.masked(64n,value)))

def L.emit(xs,name,object,packed,field,offset,value):
  +xs = xs
  +name = name
  +object = object
  +packed = packed
  +field = field
  +offset = offset
  +value = value
  Equal.trans(S.Value,Model.run(xs,name,object,packed,field,offset,value),P.run(parts(name,object,packed,field,offset,value),S.buffer(xs)),
    P.result(xs,P.text(parts(name,object,packed,field,offset,value))),modelled(xs,name,object,packed,field,offset,value),
    written(xs,name,object,packed,field,offset,value))

def translation(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+packed: Bool,+field: Nat,+offset: Nat,+value: Nat) ->
  {Model.run(xs,name,object,packed,field,offset,value) == G.eval(C.tree(),C.inputs(xs,name,object,packed,field,offset,value),S.Exact{}) : S.Value}:
  +tree = G.eval(C.tree(),C.inputs(xs,name,object,packed,field,offset,value),S.Exact{})
  +out = P.result(xs,P.text(parts(name,object,packed,field,offset,value)))
  Equal.trans(S.Value,Model.run(xs,name,object,packed,field,offset,value),out,tree,L.emit(xs,name,object,packed,field,offset,value),
    Equal.sym(S.Value,tree,out,captured(xs,name,object,packed,field,offset,value)))

def Safety.total(xs,name,object,packed,field,offset,value):
  +xs = xs
  +name = name
  +object = object
  +packed = packed
  +field = field
  +offset = offset
  +value = value
  (S.Buffer{xs,P.text(L.store(packed,name,B.low(64n,object),B.low(64n,field),B.low(64n,offset),B.low(64n,value)))},
   L.emit(xs,name,object,packed,field,offset,value))
