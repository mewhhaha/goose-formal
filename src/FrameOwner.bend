import Base
import ./ByteBound.bend as B
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

# How the walk calls the byte-record query: as the program does, under
# some arithmetic, or with its entry condition checked first.
type Rule is Data:
  Plain{policy: S.Policy}
  Checked{}

def call(k: Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) -> S.Value:
  match k:
    case Plain{p}: T.source(xs,ys,j,f,False{},p)
    case Checked{}: S.choose(B.allowed(xs,ys,j),T.source(xs,ys,j,f,True{},S.Exact{}),S.Fault{})

def reply(v: S.Value) -> H.Reply:
  match v:
    case S.Good{S.Pair{S.Bit{b},S.Field{4n,_,S.Field{5n,S.Table{ys},S.EmptyRecord{}}}}}: H.Flagged{b,ys}
    case _: H.Failed{}

def proper(+k: Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) ->
  H.Proper(xs,S.rows(ys),call(k,xs,ys,j,f)):
  match k:
    case Plain{+p}: H.source(xs,ys,j,f,False{},p)
    case Checked{}:
      H.choose(xs,S.rows(ys),B.allowed(xs,ys,j),T.source(xs,ys,j,f,True{},S.Exact{}),S.Fault{},
        H.source(xs,ys,j,f,True{},S.Exact{}),H.fault(xs,S.rows(ys)))

def back(+xs: List<&2,List<&2,Nat>>,+r: H.Reply) -> {reply(H.value(xs,r)) == r : H.Reply}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{b,ys}: {==}

def answered(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,proof: H.Proper(xs,n,v)) ->
  {v == H.value(xs,reply(v)) : S.Value}:
  (r,same,fits) = proof
  +r = r
  %Equal.sym(S.Value,v,H.value(xs,r),same) : {_ == H.value(xs,reply(_)) : S.Value}
  %Equal.sym(H.Reply,reply(H.value(xs,r)),r,back(xs,r)) : {H.value(xs,r) == H.value(xs,_) : S.Value}
  {==}

def sized(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,proof: H.Proper(xs,n,v)) -> H.Sized(n,reply(v)):
  (r,same,fits) = proof
  +r = r
  %Equal.sym(S.Value,v,H.value(xs,r),same) : H.Sized(n,reply(_))
  %Equal.sym(H.Reply,reply(H.value(xs,r)),r,back(xs,r)) : H.Sized(n,_)
  fits

def no(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.keep(xs,ys,False{})}

# A record type goes on to the type of its tail field. An unboxed
# record or a missing tail settles the answer.
def step(b: Bool,inside: Bool,sign: Cmp,present: Bool,+stop: S.Value,next: S.Value) -> S.Value:
  S.choose(S.bit(b),stop,S.within(inside,S.choose(S.bit(Cmp.is_lt(sign)),stop,S.within(present,next))))

def tail(+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Nat:
  D.cell(ys,j,16n)

def after(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Nat:
  S.link(True{},D.cell(xs,tail(ys,j),10n))

def turn(r: H.Reply,+xs: List<&2,List<&2,Nat>>,+j: Nat,next: @+zs:List<&2,List<&2,Nat>> -> S.Value) -> S.Value:
  match r:
    case H.Failed{}: S.Fault{}
    case H.Flagged{b,+zs}:
      +t = tail(zs,j)
      step(b,Nat.is_lt(j,S.rows(zs)),Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),no(xs,zs),next(zs))

def record(+ys: List<&2,List<&2,Nat>>,+j: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},T.kind(ys,j),S.word(8n))

# At the end of the chain an array type owns its storage unless it is
# a borrowed fixed array. Only growing storage needs a frame.
def owns(+ys: List<&2,List<&2,Nat>>,+j: Nat) -> S.Value:
  +kind = T.fetch(S.table(ys),S.word(j),9n)
  either = S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(1n)),S.binary(S.Eq{},S.Exact{},kind,S.word(3n)))
  any = S.binary(S.Or{},S.Exact{},either,S.binary(S.Eq{},S.Exact{},kind,S.word(4n)))
  fixed = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(2n)),
    S.binary(S.SignedLt{},S.Exact{},T.fetch(S.table(ys),S.word(j),2n),S.word(0n)))
  S.choose(S.choose(S.bit(D.early(j)),S.bit(True{}),S.binary(S.Ne{},S.Exact{},T.kind(ys,j),S.word(5n))),S.bit(False{}),
    S.seq(kind,S.binary(S.Or{},S.Exact{},any,fixed)))

def grows(+ys: List<&2,List<&2,Nat>>,+j: Nat) -> S.Value:
  +kind = T.fetch(S.table(ys),S.word(j),9n)
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(3n)),S.binary(S.Eq{},S.Exact{},kind,S.word(4n)))

def last(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> S.Value:
  S.apply(~S.pair,S.binary(S.And{},S.Exact{},owns(ys,j),grows(ys,j)),S.Good{D.record(xs,ys)})

def walk(n: Nat,+k: Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+ +m:
      S.choose(record(ys,j),turn(reply(call(k,xs,ys,j,f)),xs,j,+zs => walk(m,k,xs,zs,after(xs,zs,j),f)),last(xs,ys,j))

def run(+k: Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},T.kind(ys,i),S.word(8n)),no(xs,ys),walk(1n+S.rows(xs),k,xs,ys,i,f))
