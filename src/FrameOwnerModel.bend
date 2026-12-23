import Base
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./FieldMemo.bend as F
import ./FrameOwner.bend as M
import ./ByteCallSource.bend as Q
import ./FrameOwnerSource.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Signed.bend as Z

# The strict model of the byte-record query, field by field.
def fields(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+f: Bool,+known: S.Value) ->
  {Model.walk3(n,Q.input(xs,ys),S.word(i),known,S.word(j),f) ==
   D.scan(n,xs,ys,j,F.source(xs,ys,i,f,True{},False{},S.Exact{}),F.source(xs,ys,i,f,False{},False{},S.Exact{})) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(xs,j)
      +next = S.link(True{},S.cell(row,6n))
      +yes = F.source(xs,ys,i,f,True{},False{},S.Exact{})
      +no = F.source(xs,ys,i,f,False{},False{},S.Exact{})
      +here = Model.walk3(1n+k,Q.input(xs,ys),S.word(i),known,S.word(j),f)
      %fields(k,xs,ys,i,next,f,known) :
        {here == N.step(Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),D.field(ys,row),yes,no,_) : S.Value}
      %Q.field(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),xs,ys,row,yes,no,
        +v => Model.walk3(k,Q.input(xs,ys),S.word(i),known,v,f)) : {here == _ : S.Value}
      {==}

def begin(+inside: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+f: Bool,+known: S.Value) ->
  {S.bind(S.within(inside,S.word(j)),+v => Model.walk3(1n+S.rows(xs),Q.input(xs,ys),S.word(i),known,v,f)) ==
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

# The model binds the outcome of the call once.
def arm(+c: S.Value,+j: S.Value,next: @+p:S.Value -> @+v:S.Value -> S.Value) -> S.Value:
  S.chain(P.settled(c,j),+v => S.bind(S.second(v),+p => S.choose(S.first(v),S.apply(~S.pair,S.bit(False{}),p),
    S.bind(S.widen32(T.fetch(S.member(p,4n),T.fetch(S.member(p,5n),j,16n),10n)),+w => next(p,w)))))

def one(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: S.Value,+j: Nat,+f: Bool) ->
  {Model.walk(1n+n,Q.input(xs,ys),i,S.word(j),f) ==
   S.choose(M.record(ys,j),arm(Model.callee1(Q.input(xs,ys),S.word(j),f),S.word(j),+p => +v => Model.walk(n,p,i,v,f)),
     M.last(xs,ys,j)) : S.Value}:
  {==}

def linked(+sign: Cmp,+present: Bool,+w: Nat,+rec: S.Atom,-next: @+p:S.Value -> @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),S.Good{S.Pair{S.Bit{False{}},rec}},
     S.bind(S.widen32(S.within(present,S.word(w))),+v => next(S.Good{rec},v))) ==
   M.step(False{},True{},sign,present,S.Good{S.Pair{S.Bit{False{}},rec}},next(S.Good{rec},S.word(S.link(True{},w)))) : S.Value}:
  match sign present:
    case LT{} _: {==}
    case EQ{} True{}: {==}
    case EQ{} False{}: {==}
    case GT{} True{}: {==}
    case GT{} False{}: {==}

def direct(+x: S.Value,+rec: S.Atom,+j: S.Value,-next: @+p:S.Value -> @+v:S.Value -> S.Value) ->
  {S.chain(S.apply(~S.pair,x,S.Good{rec}),+v => S.bind(S.second(v),+p => S.choose(S.first(v),S.apply(~S.pair,S.bit(False{}),p),
     S.bind(S.widen32(T.fetch(S.member(p,4n),T.fetch(S.member(p,5n),j,16n),10n)),+w => next(p,w))))) ==
   S.choose(x,S.Good{S.Pair{S.Bit{False{}},rec}},
     S.bind(S.widen32(T.fetch(S.member(S.Good{rec},4n),T.fetch(S.member(S.Good{rec},5n),j,16n),10n)),+w => next(S.Good{rec},w))) : S.Value}:
  match x:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def bounded(+inside: Bool,+t: Nat,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
            -next: @+p:S.Value -> @+v:S.Value -> S.Value) ->
  {S.choose(S.binary(S.SignedLt{},S.Exact{},S.within(inside,S.word(t)),S.word(0n)),M.no(xs,zs),
     S.bind(S.widen32(T.fetch(S.table(xs),S.within(inside,S.word(t)),10n)),+w => next(Q.input(xs,zs),w))) ==
   M.step(False{},inside,Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),M.no(xs,zs),
     next(Q.input(xs,zs),S.word(S.link(True{},D.cell(xs,t,10n))))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: linked(Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),D.cell(xs,t,10n),D.record(xs,zs),next)

def visit(+r: H.Reply,+xs: List<&2,List<&2,Nat>>,+j: Nat,-next: @+p:S.Value -> @+v:S.Value -> S.Value) ->
  {arm(H.value(xs,r),S.word(j),next) == M.turn(r,xs,j,+zs => next(Q.input(xs,zs),S.word(M.after(xs,zs,j)))) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{True{},+zs}: {==}
    case H.Flagged{False{},+zs}:
      +x = S.binary(S.SignedLt{},S.Exact{},T.fetch(S.table(zs),S.word(j),16n),S.word(0n))
      %bounded(Nat.is_lt(j,S.rows(zs)),M.tail(zs,j),xs,zs,next) :
        {arm(H.value(xs,H.Flagged{False{},zs}),S.word(j),next) == _ : S.Value}
      direct(x,D.record(xs,zs),S.word(j),next)

def walk(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: S.Value,+j: Nat,+f: Bool) ->
  {Model.walk(n,Q.input(xs,ys),i,S.word(j),f) == M.walk(n,M.Plain{S.Exact{}},xs,ys,j,f) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +k : M.Rule = M.Plain{S.Exact{}}
      +value = Model.walk(1n+m,Q.input(xs,ys),i,S.word(j),f)
      +out = M.call(k,xs,ys,j,f)
      +r = M.reply(out)
      +test = M.record(ys,j)
      +last = M.last(xs,ys,j)
      %P.rest(r,xs,j,+zs => Model.walk(m,Q.input(xs,zs),i,S.word(M.after(xs,zs,j)),f),
          +zs => M.walk(m,k,xs,zs,M.after(xs,zs,j),f),+zs => walk(m,xs,zs,i,M.after(xs,zs,j),f)) :
        {value == S.choose(test,_,last) : S.Value}
      %visit(r,xs,j,+p => +v => Model.walk(m,p,i,v,f)) : {value == S.choose(test,_,last) : S.Value}
      %M.answered(xs,S.rows(ys),out,M.proper(k,xs,ys,j,f)) :
        {value == S.choose(test,arm(_,S.word(j),+p => +v => Model.walk(m,p,i,v,f)),last) : S.Value}
      %call(xs,ys,j,f) :
        {value == S.choose(test,arm(_,S.word(j),+p => +v => Model.walk(m,p,i,v,f)),last) : S.Value}
      one(m,xs,ys,i,j,f)

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+f: Bool) ->
  {Model.run(xs,ys,id,f) == M.run(M.Plain{S.Exact{}},xs,ys,S.bits64(id),f) : S.Value}:
  +i = S.bits64(id)
  %walk(1n+S.rows(xs),xs,ys,S.word(i),i,f) :
    {Model.run(xs,ys,id,f) == S.choose(S.binary(S.Ne{},S.Exact{},T.kind(ys,i),S.word(8n)),M.no(xs,ys),_) : S.Value}
  {==}
