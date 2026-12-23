import Base
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./FrameOwner.bend as O
import ./ImageMemo.bend as I
import ./RecordImage.bend as X
import ./RecordImageSafety.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z

# One level of the query as the source text has it: the flag and the
# updated receiver travel in a pair. The model and the captured source
# share this shape, and both reduce to one step of the rule. The last
# part gets the type of the tail field as the node table holds it.
def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(xs,ys)}

def asked(call: S.Value,+j: S.Value) -> S.Value:
  S.chain(call,+v => S.bind(S.second(v),+q => S.choose(S.first(v),S.apply(~S.pair,S.bit(True{}),q),
    S.apply(~S.pair,S.binary(S.SignedLt{},S.Exact{},T.fetch(S.member(q,5n),j,16n),S.word(0n)),q))))

def body(+q: S.Value,+j: S.Value,known: S.Value,next: @+q:S.Value -> @+t:S.Value -> S.Value) -> S.Value:
  S.bind(known,+g => S.choose(S.binary(S.SignedGe{},S.Exact{},g,S.word(0n)),
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},g,S.word(1n)),q),
    S.bind(T.fetch(S.member(q,5n),j,16n),+a => S.bind(T.fetch(S.member(q,4n),a,10n),+c => next(q,c)))))

def shape(call: S.Value,+j: S.Value,known: @+q:S.Value -> S.Value,next: @+v:S.Value -> @+q:S.Value -> @+t:S.Value -> S.Value) -> S.Value:
  S.chain(asked(call,j),+v => S.bind(S.second(v),+q => S.choose(S.first(v),S.apply(~S.pair,S.bit(False{}),q),
    body(q,j,known(q),next(v)))))

def last(+q: S.Value,array: S.Value,done: S.Value,enum: S.Value,set: @+q:S.Value -> @+v:S.Value -> S.Value,tail: S.Value) -> S.Value:
  S.choose(array,done,
    S.chain(S.choose(enum,S.apply(~S.pair,S.bit(True{}),q),tail),+v => S.bind(S.second(v),+u => set(u,S.first(v)))))

def first(+skip: Bool,+rec: S.Atom,-call: S.Value,+j: S.Value,-known: @+q:S.Value -> S.Value,
          -next: @+v:S.Value -> @+q:S.Value -> @+t:S.Value -> S.Value) ->
  {shape(S.choose(S.bit(skip),S.apply(~S.pair,S.bit(True{}),S.Good{rec}),call),j,known,next) ==
   S.choose(S.bit(skip),S.Good{S.Pair{S.Bit{False{}},rec}},shape(call,j,known,next)) : S.Value}:
  match skip:
    case True{}: {==}
    case False{}: {==}

def linked(+neg: Bool,+at: Bool,+w: Nat,+t: Nat,+rec: S.Atom,-known: S.Value,-next: @+t:S.Value -> S.Value) ->
  {S.choose(S.bit(neg),S.Good{S.Pair{S.Bit{False{}},rec}},
     S.bind(known,+g => S.choose(S.binary(S.SignedGe{},S.Exact{},g,S.word(0n)),
       S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},g,S.word(1n)),S.Good{rec}),
       S.bind(S.within(at,S.word(w)),+c => next(c))))) ==
   S.choose(S.bit(neg),S.Good{S.Pair{S.Bit{False{}},rec}},
     X.prior(rec,known,S.within(at,next(S.word(w))))) : S.Value}:
  match at:
    case True{}: {==}
    case False{}: {==}

def direct(+x: S.Value,+rec: S.Atom,+j: S.Value,-known: @+q:S.Value -> S.Value,-next: @+v:S.Value -> @+q:S.Value -> @+t:S.Value -> S.Value) ->
  {S.chain(S.apply(~S.pair,x,S.Good{rec}),+v => S.bind(S.second(v),+q => S.choose(S.first(v),S.apply(~S.pair,S.bit(False{}),q),
     body(q,j,known(q),next(v))))) ==
   S.choose(x,S.Good{S.Pair{S.Bit{False{}},rec}},body(S.Good{rec},j,known(S.Good{rec}),next(S.apply(~S.pair,x,S.Good{rec})))) : S.Value}:
  match x:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def within(+here: Bool,+t: Nat,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,-known: S.Value,-next: @+t:S.Value -> S.Value) ->
  {S.choose(S.binary(S.SignedLt{},S.Exact{},S.within(here,S.word(t)),S.word(0n)),O.no(xs,zs),
       S.bind(known,+g => S.choose(S.binary(S.SignedGe{},S.Exact{},g,S.word(0n)),
         S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},g,S.word(1n)),input(xs,zs)),
         S.bind(S.within(here,S.word(t)),+a => S.bind(T.fetch(S.table(xs),a,10n),+c => next(c)))))) ==
   S.within(here,S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),O.no(xs,zs),X.prior(D.record(xs,zs),known,
     S.within(Nat.is_lt(t,S.rows(xs)),next(S.word(D.cell(xs,t,10n))))))) : S.Value}:
  match here:
    case True{}: linked(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),D.cell(xs,t,10n),t,D.record(xs,zs),known,next)
    case False{}: {==}

def turned(+k: O.Rule,+r: H.Reply,+xs: List<&2,List<&2,Nat>>,+j: Nat,-known: @+q:S.Value -> S.Value,
           -next: @+v:S.Value -> @+q:S.Value -> @+t:S.Value -> S.Value,-go: @+zs:List<&2,List<&2,Nat>> -> S.Value,
           a: @+zs:List<&2,List<&2,Nat>> -> {known(input(xs,zs)) == I.known(zs,j,X.checked(k),X.policy(k)) : S.Value},
           b: @+v:S.Value -> @+zs:List<&2,List<&2,Nat>> -> {next(v,input(xs,zs),S.word(D.cell(xs,O.tail(zs,j),10n))) == go(zs) : S.Value}) ->
  {shape(H.value(xs,r),S.word(j),known,next) == X.turn(k,r,xs,j,go) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{True{},+zs}: {==}
    case H.Flagged{False{},+zs}:
      +t = O.tail(zs,j)
      %b(S.apply(~S.pair,S.binary(S.SignedLt{},S.Exact{},T.fetch(S.table(zs),S.word(j),16n),S.word(0n)),input(xs,zs)),zs) : {shape(H.value(xs,H.Flagged{False{},zs}),S.word(j),known,next) == S.within(Nat.is_lt(j,S.rows(zs)),S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),O.no(xs,zs),
        X.prior(D.record(xs,zs),I.known(zs,j,X.checked(k),X.policy(k)),S.within(Nat.is_lt(t,S.rows(xs)),_)))) : S.Value}
      %a(zs) : {shape(H.value(xs,H.Flagged{False{},zs}),S.word(j),known,next) == S.within(Nat.is_lt(j,S.rows(zs)),S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),O.no(xs,zs),
        X.prior(D.record(xs,zs),_,S.within(Nat.is_lt(t,S.rows(xs)),next(S.apply(~S.pair,S.binary(S.SignedLt{},S.Exact{},T.fetch(S.table(zs),S.word(j),16n),S.word(0n)),input(xs,zs)),input(xs,zs),S.word(D.cell(xs,t,10n))))))) : S.Value}
      %within(Nat.is_lt(j,S.rows(zs)),t,xs,zs,known(input(xs,zs)),next(S.apply(~S.pair,S.binary(S.SignedLt{},S.Exact{},T.fetch(S.table(zs),S.word(j),16n),S.word(0n)),input(xs,zs)),input(xs,zs))) : {shape(H.value(xs,H.Flagged{False{},zs}),S.word(j),known,next) == _ : S.Value}
      direct(S.binary(S.SignedLt{},S.Exact{},T.fetch(S.table(zs),S.word(j),16n),S.word(0n)),D.record(xs,zs),S.word(j),known,next)

# Storing the answer, once the tail type is known.
def setting(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,-set: @+q:S.Value -> @+v:S.Value -> S.Value) -> Type:
  @+zs:List<&2,List<&2,Nat>> -> @+b:Bool -> {set(input(xs,zs),S.bit(b)) == X.store(k,xs,zs,j,f,b) : S.Value}

def picked(+c: Bool,-q: S.Value -> S.Value,-yes: S.Value,-no: S.Value,a: {q(S.bit(True{})) == yes : S.Value},
           b: {q(S.bit(False{})) == no : S.Value}) -> {q(S.bit(c)) == S.choose(S.bit(c),yes,no) : S.Value}:
  match c:
    case True{}: a
    case False{}: b

def placed(+v: S.Value,flag: F.Flag(v),-q: S.Value -> S.Value,-yes: S.Value,-no: S.Value,a: {q(S.bit(True{})) == yes : S.Value},
           b: {q(S.bit(False{})) == no : S.Value}) -> {q(v) == S.choose(v,yes,no) : S.Value}:
  (c,same) = flag
  +c = c
  %Equal.sym(S.Value,v,S.bit(c),same) : {q(_) == S.choose(_,yes,no) : S.Value}
  picked(c,q,yes,no,a,b)

def grown(+here: Bool,+c: Nat,+d: Nat,-q: S.Value -> S.Value,-yes: S.Value,-no: S.Value,a: {q(S.bit(True{})) == yes : S.Value},
          b: {q(S.bit(False{})) == no : S.Value},trap: {q(S.Fault{}) == S.Fault{} : S.Value}) ->
  {q(F.growing(here,c,d)) == S.choose(F.growing(here,c,d),yes,no) : S.Value}:
  match here:
    case True{}: placed(F.growing(True{},c,d),F.counted(Nat.is_eq(c,1n),Nat.is_eq(c,2n),Cmp.is_lt(Z.compare(d,0n))),q,yes,no,a,b)
    case False{}: trap

def saved(+k: O.Rule,+r: H.Reply,+xs: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,-set: @+q:S.Value -> @+v:S.Value -> S.Value,
          ok: setting(k,xs,j,f,set)) ->
  {S.chain(H.value(xs,r),+v => S.bind(S.second(v),+u => set(u,S.first(v)))) == X.put(k,xs,j,f,r) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{b,ys}: ok(ys,b)

def rest(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+t: Nat,+deep: S.Value,
         -set: @+q:S.Value -> @+v:S.Value -> S.Value,ok: setting(k,xs,j,f,set),
         yes: {set(input(xs,ys),S.bit(True{})) == X.store(k,xs,ys,j,f,True{}) : S.Value},
         no: {set(input(xs,ys),S.bit(False{})) == X.store(k,xs,ys,j,f,False{}) : S.Value},
         trap: {set(input(xs,ys),S.Fault{}) == S.Fault{} : S.Value},proof: H.Proper(xs,S.rows(ys),deep)) ->
  {last(input(xs,ys),X.array(ys,t),set(input(xs,ys),X.grows(ys,t)),X.enum(ys,t),set,deep) == X.rest(k,xs,ys,j,f,t,deep) : S.Value}:
  +q = input(xs,ys)
  +one : S.Value = S.Good{D.keep(xs,ys,True{})}
  +n = S.rows(ys)
  +v = S.choose(X.enum(ys,t),one,deep)
  +grow = S.choose(X.grows(ys,t),X.store(k,xs,ys,j,f,True{}),X.store(k,xs,ys,j,f,False{}))
  %saved(k,O.reply(v),xs,j,f,set,ok) : {last(q,X.array(ys,t),set(q,X.grows(ys,t)),X.enum(ys,t),set,deep) == S.choose(X.array(ys,t),grow,_) : S.Value}
  %O.answered(xs,n,v,H.choose(xs,n,X.enum(ys,t),one,deep,H.good(xs,ys,n,True{},{==}),proof)) :
    {last(q,X.array(ys,t),set(q,X.grows(ys,t)),X.enum(ys,t),set,deep) == S.choose(X.array(ys,t),grow,S.chain(_,+v => S.bind(S.second(v),+u => set(u,S.first(v))))) : S.Value}
  %grown(Nat.is_lt(t,S.rows(ys)),D.cell(ys,t,9n),D.cell(ys,t,2n),v => set(input(xs,ys),v),X.store(k,xs,ys,j,f,True{}),
      X.store(k,xs,ys,j,f,False{}),yes,no,trap) :
    {last(q,X.array(ys,t),set(q,X.grows(ys,t)),X.enum(ys,t),set,deep) == S.choose(X.array(ys,t),_,S.chain(v,+v => S.bind(S.second(v),+u => set(u,S.first(v))))) : S.Value}
  {==}
