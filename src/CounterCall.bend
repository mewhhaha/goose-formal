import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalCounter.bend as D
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The compiled form of DecimalCounter. The emitted addition wraps. Its
# source is the same program with a wrapping count, which never faults.
def wrapping() -> G.Expr:
  G.Binary{S.WrapAdd{64n},G.Member{0n,9n},G.Integer{1n}}

def checked() -> G.Expr:
  G.Compute{S.Plus{},False{},G.Member{0n,9n},G.Integer{1n}}

def program(+front: List<&2,Nat>,+last: List<&2,Nat>,+name: G.Expr,+copy: G.Expr,+next: G.Expr) -> G.Expr:
  G.Block{G.Let{1n,G.Member{0n,9n},G.Let{0n,G.Update{0n,9n,next},G.Let{2n,G.Member{0n,0n},
    G.Let{2n,G.Call{1n,G.Let{3n,G.Name{2n},G.Let{4n,G.Literal{front},G.Let{5n,G.Name{1n},name}}}},
      G.Let{2n,G.Call{2n,G.Let{6n,G.Name{2n},G.Let{7n,G.Literal{last},copy}}},
        G.Return{G.Pair{G.Name{1n},G.Update{0n,0n,G.Name{2n}}}}}}}}}}

def tree(+front: List<&2,Nat>,+last: List<&2,Nat>) -> G.Expr:
  program(front,last,C.body1(),C.body2(),wrapping())

def env(xs: List<&2,Nat>,n: Nat) -> G.Env:
  G.Bind{0n,D.entry(xs,n),G.EmptyEnv{}}

# The called bodies are variables here, so neither is evaluated.
def counted(+front: List<&2,Nat>,+last: List<&2,Nat>,+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+n: Nat,+m: Nat) ->
  {G.execute(program(front,last,name,copy,checked()),env(xs,n),S.Modulo{m}) ==
   G.execute(program(front,last,name,copy,wrapping()),env(xs,n),S.Modulo{m}) : S.Value}:
  {==}

def direct(+e: G.Expr,+f: G.Expr,+inputs: G.Env,+policy: S.Policy,same: {G.prepare(e,inputs) == f : G.Expr}) ->
  {G.eval(e,inputs,policy) == G.execute(f,inputs,policy) : S.Value}:
  %same : {G.execute(G.prepare(e,inputs),inputs,policy) == G.execute(_,inputs,policy) : S.Value}
  {==}

def wrapped(+front: List<&2,Nat>,+last: List<&2,Nat>,+inputs: G.Env) ->
  {G.prepare(tree(front,last),inputs) ==
   program(front,last,G.expand(C.body1(),inputs),G.expand(C.body2(),inputs),wrapping()) : G.Expr}:
  {==}

# The locals of the two calls. The second one gets the text of the first.
def base(+xs: List<&2,Nat>,+n: Nat) -> G.Env:
  G.Bind{2n,P.result(xs,Nil{}),G.Bind{0n,S.Good{D.body(xs,Nil{},S.sum(64n,n,1n))},G.Bind{1n,S.word(n),env(xs,n)}}}

def named(+front: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat) -> G.Env:
  G.Bind{5n,S.word(n),G.Bind{4n,S.view(front),G.Bind{3n,P.result(xs,Nil{}),base(xs,n)}}}

def closing(+last: List<&2,Nat>,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat) -> G.Env:
  G.Bind{7n,S.view(last),G.Bind{6n,P.result(xs,ys),G.Bind{2n,P.result(xs,ys),base(xs,n)}}}

def first(+front: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat) ->
  {G.execute(G.expand(C.body1(),env(xs,n)),named(front,xs,n),S.Exact{}) == P.name(P.result(xs,Nil{}),front,n) : S.Value}:
  {==}

def second(+last: List<&2,Nat>,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat) ->
  {G.execute(G.expand(C.body2(),env(xs,n)),closing(last,xs,ys,n),S.Exact{}) == P.put(P.result(xs,ys),last) : S.Value}:
  {==}

# Neither called body is evaluated here, only its result is used.
def ending_with(+front: List<&2,Nat>,+last: List<&2,Nat>,+name: G.Expr,+copy: G.Expr,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,
                one: {G.execute(name,named(front,xs,n),S.Exact{}) == P.result(xs,ys) : S.Value},
                two: {G.execute(copy,closing(last,xs,ys,n),S.Exact{}) == P.result(xs,S.concat(ys,last)) : S.Value}) ->
  {G.execute(program(front,last,name,copy,wrapping()),env(xs,n),S.Exact{}) ==
   S.Good{S.Pair{S.Word{n},D.body(xs,S.concat(ys,last),S.sum(64n,n,1n))}} : S.Value}:
  +next = S.sum(64n,n,1n)
  %Equal.sym(S.Value,G.execute(name,named(front,xs,n),S.Exact{}),P.result(xs,ys),one) :
    {S.chain(_,+v => S.chain(S.seq(v,G.execute(copy,G.Bind{7n,S.view(last),G.Bind{6n,v,G.Bind{2n,v,base(xs,n)}}},S.Exact{})),
       +u => S.apply(~S.pair,S.word(n),S.update(u,S.Good{D.body(xs,Nil{},next)},0n)))) ==
     S.Good{S.Pair{S.Word{n},D.body(xs,S.concat(ys,last),next)}} : S.Value}
  %Equal.sym(S.Value,G.execute(copy,closing(last,xs,ys,n),S.Exact{}),P.result(xs,S.concat(ys,last)),two) :
    {S.chain(_,+u => S.apply(~S.pair,S.word(n),S.update(u,S.Good{D.body(xs,Nil{},next)},0n))) ==
     S.Good{S.Pair{S.Word{n},D.body(xs,S.concat(ys,last),next)}} : S.Value}
  {==}

def exact(+front: List<&2,Nat>,+last: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat,fit: {B.low(64n,n) == n : Nat}) ->
  {G.execute(program(front,last,G.expand(C.body1(),env(xs,n)),G.expand(C.body2(),env(xs,n)),wrapping()),env(xs,n),S.Exact{}) ==
   S.Good{S.Pair{S.Word{n},D.body(xs,D.text(front,n,last),S.sum(64n,n,1n))}} : S.Value}:
  +ys = S.concat(front,S.signed_digits(n))
  ending_with(front,last,G.expand(C.body1(),env(xs,n)),G.expand(C.body2(),env(xs,n)),xs,ys,n,
    Equal.trans(S.Value,G.execute(G.expand(C.body1(),env(xs,n)),named(front,xs,n),S.Exact{}),P.name(P.result(xs,Nil{}),front,n),P.result(xs,ys),
      first(front,xs,n),P.named(xs,Nil{},front,n,fit)),
    Equal.trans(S.Value,G.execute(G.expand(C.body2(),env(xs,n)),closing(last,xs,ys,n),S.Exact{}),P.put(P.result(xs,ys),last),P.result(xs,S.concat(ys,last)),
      second(last,xs,ys,n),P.placed(xs,ys,last)))

# Every program stays closed while the four facts are joined.
def joined(+t: G.Expr,+u: G.Expr,+old: G.Expr,+new: G.Expr,+inputs: G.Env,+m: Nat,+answer: S.Atom,
           a: {G.prepare(t,inputs) == old : G.Expr},+b: {G.prepare(u,inputs) == new : G.Expr},
           c: {G.execute(old,inputs,S.Modulo{m}) == G.execute(new,inputs,S.Modulo{m}) : S.Value},
           d: {G.execute(new,inputs,S.Exact{}) == S.Good{answer} : S.Value}) ->
  {G.eval(t,inputs,S.Modulo{m}) == S.Good{answer} : S.Value}:
  +policy : S.Policy = S.Modulo{m}
  Equal.trans(S.Value,G.eval(t,inputs,policy),G.execute(old,inputs,policy),S.Good{answer},direct(t,old,inputs,policy,a),
    Equal.trans(S.Value,G.execute(old,inputs,policy),G.execute(new,inputs,policy),S.Good{answer},c,
      Equal.trans(S.Value,G.execute(new,inputs,policy),G.eval(u,inputs,policy),S.Good{answer},
        Equal.sym(S.Value,G.eval(u,inputs,policy),G.execute(new,inputs,policy),direct(u,new,inputs,policy,b)),
        R.returned(u,inputs,m,answer,
          Equal.trans(S.Value,G.eval(u,inputs,S.Exact{}),G.execute(new,inputs,S.Exact{}),S.Good{answer},
            direct(u,new,inputs,S.Exact{},b),d)))))

# The captured program must expand to the program above.
def source(+front: List<&2,Nat>,+last: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat,+m: Nat,fit: {B.low(64n,n) == n : Nat},
           +shape: {G.prepare(C.tree(),env(xs,n)) ==
                    program(front,last,G.expand(C.body1(),env(xs,n)),G.expand(C.body2(),env(xs,n)),checked()) : G.Expr}) ->
  {G.eval(C.tree(),env(xs,n),S.Modulo{m}) == D.saved(xs,n,S.sum(64n,n,1n),front,last) : S.Value}:
  joined(C.tree(),tree(front,last),
    program(front,last,G.expand(C.body1(),env(xs,n)),G.expand(C.body2(),env(xs,n)),checked()),
    program(front,last,G.expand(C.body1(),env(xs,n)),G.expand(C.body2(),env(xs,n)),wrapping()),env(xs,n),m,
    S.Pair{S.Word{n},D.body(xs,D.text(front,n,last),S.sum(64n,n,1n))},shape,wrapped(front,last,env(xs,n)),
    counted(front,last,G.expand(C.body1(),env(xs,n)),G.expand(C.body2(),env(xs,n)),xs,n,m),exact(front,last,xs,n,fit))

def cells(+header: Nat,+data: Nat,+n: Nat,+xs: List<&2,Nat>) -> W.Slot:
  W.Cell{0n,W.Header{header,W.Packed{data,S.count(xs),xs}},W.Cell{25n,W.Long{n},W.Unknown{}}}

# One call of cc_number is pending when the body ends.
def calls(+front: List<&2,Nat>,+n: Nat,+header: Nat) -> F.Calls:
  F.Pending{n,header,front,F.NoneLeft{}}

def ending(+front: List<&2,Nat>,+last: List<&2,Nat>,+n: Nat,+record: Nat,+header: Nat,+room: Nat) -> W.Counted:
  W.Counted{S.word(n),W.Record{record,0n,W.Cell{0n,W.Output{header,Nil{},1n+room,W.Unknown{}},
      W.Cell{25n,W.Long{S.sum(64n,n,1n)},W.Unknown{}}}},
    W.Ended{F.slots(T.writer0(),calls(front,n,header)),P.result(Nil{},last)}}

def finished(+front: List<&2,Nat>,+last: List<&2,Nat>,+xs: List<&2,Nat>,+n: Nat,+record: Nat,+header: Nat,+room: Nat,+m: Nat,
             fit: {B.low(64n,n) == n : Nat}) ->
  {W.counted_result(ending(front,last,n,record,header,room),xs,m,9n,0n,D.entry(xs,n)) ==
   D.saved(xs,n,S.sum(64n,n,1n),front,last) : S.Value}:
  +end : W.Ended = W.Ended{F.slots(T.writer0(),calls(front,n,header)),P.result(Nil{},last)}
  +next = S.sum(64n,n,1n)
  +whole = S.concat(F.text(calls(front,n,header)),last)
  %Equal.sym(S.Value,W.field_result_of(end,xs,m),P.result(xs,whole),
     F.finished(end,calls(front,n,header),T.writer0(),last,xs,m,{==},Caller.written(calls(front,n,header),m))) :
    {S.apply(~S.pair,S.word(n),S.update(_,S.update(S.word(next),D.entry(xs,n),9n),0n)) == D.saved(xs,n,next,front,last) : S.Value}
  +low = B.low(64n,n)
  %Equal.sym(Nat,low,n,fit) :
    {S.Good{S.Pair{S.Word{n},D.body(xs,S.concat(S.concat(front,S.signed_digits(_)),last),next)}} == D.saved(xs,n,next,front,last) : S.Value}
  {==}

# The code and the source stay closed here. Only their inputs and the
# common result are exchanged.
def carried(+code: W.Code,+t: G.Expr,+ls: W.Locals,+given: W.Locals,+inputs: G.Env,+known: G.Env,+record: S.Value,+old: S.Value,
            +xs: List<&2,Nat>,+m: Nat,+room: Nat,+key: Nat,+out: Nat,+end: W.Counted,+answer: S.Value,
            a: {ls == given : W.Locals},b: {inputs == known : G.Env},c: {record == old : S.Value},
            prefix: {W.field_prefix(W.get(given,0n)) == xs : List<&2,Nat>},
            ran: {W.field_counted(code,given,m,room) == end : W.Counted},
            read: {W.counted_result(end,xs,m,key,out,old) == answer : S.Value},
            source: {G.eval(t,known,S.Modulo{m}) == answer : S.Value}) ->
  {W.field_counter(code,ls,m,room,key,out,record) == G.eval(t,inputs,S.Modulo{m}) : S.Value}:
  %Equal.sym(W.Locals,ls,given,a) : {W.field_counter(code,_,m,room,key,out,record) == G.eval(t,inputs,S.Modulo{m}) : S.Value}
  %Equal.sym(G.Env,inputs,known,b) : {W.field_counter(code,given,m,room,key,out,record) == G.eval(t,_,S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,record,old,c) : {W.field_counter(code,given,m,room,key,out,_) == G.eval(t,known,S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,G.eval(t,known,S.Modulo{m}),answer,source) : {W.field_counter(code,given,m,room,key,out,old) == _ : S.Value}
  %read : {W.field_counter(code,given,m,room,key,out,old) == _ : S.Value}
  %prefix : {W.field_counter(code,given,m,room,key,out,old) == W.counted_result(end,_,m,key,out,old) : S.Value}
  %ran : {W.field_counter(code,given,m,room,key,out,old) == W.counted_result(_,W.field_prefix(W.get(given,0n)),m,key,out,old) : S.Value}
  {==}
