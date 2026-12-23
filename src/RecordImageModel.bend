import Base
import ./ByteCallSource.bend as Q
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./FieldMemo.bend as F
import ./FrameOwner.bend as M
import ./ImageMemo.bend as I
import ./Model.bend as Model
import ./RecordImage.bend as X
import ./RecordImageLevel.bend as L
import ./ByteBound.bend as Y
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Signed.bend as Z

# The strict model of the byte-record query, field by field.
def fields(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+f: Bool,+known: S.Value) ->
  {Model.walk7(n,Q.input(xs,ys),S.word(i),known,S.word(j),f) ==
   D.scan(n,xs,ys,j,F.source(xs,ys,i,f,True{},False{},S.Exact{}),F.source(xs,ys,i,f,False{},False{},S.Exact{})) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(xs,j)
      +next = S.link(True{},S.cell(row,6n))
      +yes = F.source(xs,ys,i,f,True{},False{},S.Exact{})
      +no = F.source(xs,ys,i,f,False{},False{},S.Exact{})
      +here = Model.walk7(1n+k,Q.input(xs,ys),S.word(i),known,S.word(j),f)
      %fields(k,xs,ys,i,next,f,known) :
        {here == N.step(Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),D.field(ys,row),yes,no,_) : S.Value}
      %Q.field(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),xs,ys,row,yes,no,
        +v => Model.walk7(k,Q.input(xs,ys),S.word(i),known,v,f)) : {here == _ : S.Value}
      {==}

def begin(+inside: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+f: Bool,+known: S.Value) ->
  {S.bind(S.within(inside,S.word(j)),+v => Model.walk7(1n+S.rows(xs),Q.input(xs,ys),S.word(i),known,v,f)) ==
   S.within(inside,D.scan(1n+S.rows(xs),xs,ys,j,F.source(xs,ys,i,f,True{},False{},S.Exact{}),
     F.source(xs,ys,i,f,False{},False{},S.Exact{}))) : S.Value}:
  match inside:
    case True{}: fields(1n+S.rows(xs),xs,ys,i,j,f,known)
    case False{}: {==}

def call(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) ->
  {Model.callee1(Q.input(xs,ys),S.word(i),f) == M.call(M.Plain{S.Exact{}},xs,ys,i,f) : S.Value}:
  %begin(Nat.is_lt(i,S.rows(ys)),xs,ys,i,D.cell(ys,i,4n),f,T.known(ys,i,False{},S.Exact{})) :
    {Model.callee1(Q.input(xs,ys),S.word(i),f) ==
     T.start(xs,ys,i,False{},S.Exact{},F.source(xs,ys,i,f,False{},False{},S.Exact{}),_) : S.Value}
  {==}


def set(+j: Nat,+f: Bool,+q: S.Value,+v: S.Value) -> S.Value:
  Model.callee3(q,S.word(j),S.word(2n),v,f)

def grows(+q: S.Value,+t: S.Value) -> S.Value:
  +kind = T.fetch(S.member(q,5n),t,9n)
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(1n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(2n)),
      S.binary(S.SignedLt{},S.Exact{},T.fetch(S.member(q,5n),t,2n),S.word(0n))))

def ask(m: Nat,+j: Nat,+f: Bool,+q: S.Value,+t: S.Value) -> S.Value:
  L.last(q,S.binary(S.Eq{},S.Exact{},Model.callee0(q,t,f),S.word(5n)),set(j,f,q,grows(q,t)),Model.callee4(q,t,f),
    +u => +v => set(j,f,u,v),Model.query0(m,q,t,f))

def one(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) ->
  {Model.query0(1n+m,Q.input(xs,ys),S.word(j),f) ==
   L.shape(S.choose(T.ignore(ys,j),S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),Model.callee1(Q.input(xs,ys),S.word(j),f)),
     S.word(j),+q => Model.callee2(q,S.word(j),S.word(2n),f),+v => +q => +c => ask(m,j,f,q,S.widen32(c))) : S.Value}:
  {==}

def known(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) ->
  {Model.callee2(Q.input(xs,ys),S.word(j),S.word(2n),f) == I.known(ys,j,False{},S.Exact{}) : S.Value}:
  {==}

def stored(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+b: Bool) ->
  {set(j,f,Q.input(xs,ys),S.bit(b)) == I.source(xs,ys,j,f,b,False{},S.Exact{}) : S.Value}:
  match f b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def asked(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+t: Nat,+deep: S.Value,
          same: {Model.query0(m,Q.input(xs,ys),S.word(t),f) == deep : S.Value},proof: H.Proper(xs,S.rows(ys),deep)) ->
  {ask(m,j,f,Q.input(xs,ys),S.word(t)) == X.rest(M.Plain{S.Exact{}},xs,ys,j,f,t,deep) : S.Value}:
  %L.rest(M.Plain{S.Exact{}},xs,ys,j,f,t,deep,+q => +v => set(j,f,q,v),+zs => +b => stored(xs,zs,j,f,b),
    stored(xs,ys,j,f,True{}),stored(xs,ys,j,f,False{}),{==},proof) : {ask(m,j,f,Q.input(xs,ys),S.word(t)) == _ : S.Value}
  %same : {ask(m,j,f,Q.input(xs,ys),S.word(t)) ==
    L.last(Q.input(xs,ys),X.array(ys,t),set(j,f,Q.input(xs,ys),X.grows(ys,t)),X.enum(ys,t),+u => +v => set(j,f,u,v),_) : S.Value}
  {==}

def entered(+skip: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,-call: S.Value,-turn: S.Value,
            -known: @+q:S.Value -> S.Value,-next: @+v:S.Value -> @+q:S.Value -> @+t:S.Value -> S.Value,
            ok: {T.ignore(ys,j) == S.bit(skip) : S.Value},same: {L.shape(call,S.word(j),known,next) == turn : S.Value}) ->
  {L.shape(S.choose(T.ignore(ys,j),S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),call),S.word(j),known,next) ==
   S.choose(T.ignore(ys,j),M.no(xs,ys),turn) : S.Value}:
  %same : {L.shape(S.choose(T.ignore(ys,j),S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),call),S.word(j),known,next) ==
    S.choose(T.ignore(ys,j),M.no(xs,ys),_) : S.Value}
  %Equal.sym(S.Value,T.ignore(ys,j),S.bit(skip),ok) :
    {L.shape(S.choose(_,S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),call),S.word(j),known,next) ==
     S.choose(_,M.no(xs,ys),L.shape(call,S.word(j),known,next)) : S.Value}
  L.first(skip,D.record(xs,ys),call,S.word(j),known,next)

def look(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) ->
  {Model.query0(n,Q.input(xs,ys),S.word(j),f) == X.look(n,M.Plain{S.Exact{}},xs,ys,j,f) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +k : M.Rule = M.Plain{S.Exact{}}
      +v = M.call(k,xs,ys,j,f)
      +r = M.reply(v)
      +c = Model.callee1(Q.input(xs,ys),S.word(j),f)
      Equal.trans(S.Value,Model.query0(1n+m,Q.input(xs,ys),S.word(j),f),
        L.shape(S.choose(T.ignore(ys,j),S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),c),
          S.word(j),+q => Model.callee2(q,S.word(j),S.word(2n),f),+v => +q => +c => ask(m,j,f,q,S.widen32(c))),X.look(1n+m,k,xs,ys,j,f),one(m,xs,ys,j,f),
        entered(D.skip(ys,j),xs,ys,j,c,X.turn(k,r,xs,j,+zs => X.go(m,k,xs,j,f,zs)),
          +q => Model.callee2(q,S.word(j),S.word(2n),f),+v => +q => +c => ask(m,j,f,q,S.widen32(c)),Y.ignore(ys,j),
          (%Equal.sym(S.Value,c,v,call(xs,ys,j,f)) :
            {L.shape(_,S.word(j),+q => Model.callee2(q,S.word(j),S.word(2n),f),+v => +q => +c => ask(m,j,f,q,S.widen32(c))) ==
             X.turn(k,r,xs,j,+zs => X.go(m,k,xs,j,f,zs)) : S.Value}
          %Equal.sym(S.Value,v,H.value(xs,r),M.answered(xs,S.rows(ys),v,M.proper(k,xs,ys,j,f))) :
            {L.shape(_,S.word(j),+q => Model.callee2(q,S.word(j),S.word(2n),f),+v => +q => +c => ask(m,j,f,q,S.widen32(c))) ==
             X.turn(k,r,xs,j,+zs => X.go(m,k,xs,j,f,zs)) : S.Value}
          L.turned(k,r,xs,j,+q => Model.callee2(q,S.word(j),S.word(2n),f),+v => +q => +c => ask(m,j,f,q,S.widen32(c)),+zs => X.go(m,k,xs,j,f,zs),
            +zs => known(xs,zs,j,f),+v => +zs =>
              +i = M.after(xs,zs,j)
              asked(m,xs,zs,j,f,i,X.look(m,k,xs,zs,i,f),look(m,xs,zs,i,f),X.proper(m,k,xs,zs,i,f))))))

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+f: Bool) ->
  {Model.run(xs,ys,id,f) == X.run(M.Plain{S.Exact{}},xs,ys,S.bits64(id),f) : S.Value}:
  look(1n+S.rows(ys),xs,ys,S.bits64(id),f)
