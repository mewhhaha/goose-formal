import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Leb.bend as D
import ./LebCall.bend as Call
import ./LebMachine.bend as H
import ./LebWrite.bend as U
import ./Model.bend as Model
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W
import ./Width.bend as X
import ./WidthMachine.bend as M

def fields(kind: Nat, count: Nat, len: Nat) -> List<&2,Y.Field>:
  [Y.Byte{S.bits64(kind)},Y.Unsigned{len},Y.Unsigned{S.bits64(count)}]

type Header is Data:
  Params{xs: List<&2,Nat>, kind: Nat, count: Nat, payload: Nat, ptr: Nat, m: Nat, fuel: Nat}

def finish(header: Header, size: S.Value) -> S.Value:
  match header size:
    case Params{xs,kind,count,payload,ptr,m,fuel} S.Good{S.Word{i}}:
      fs = fields(kind,count,S.sum(64n,S.bits64(payload),i))
      Y.run(fs,Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,Nil{},0n,0n,21n,m,fuel)
    case _ _:
      S.Fault{}

def loop(n: Nat, +h: Header, +i: Nat, +v: Nat) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+j:
      S.choose(S.bit(Nat.is_eq(v,0n)),finish(h,S.word(i)),loop(j,h,1n+i,B.high(7n,v)))

def fast(+h: Header, +v: Nat) -> S.Value:
  H.select(v,finish(h,S.word(1n)),finish(h,S.word(2n)),loop(10n,h,2n,B.high(14n,v)))

def program(+fuel: Nat, +xs: List<&2,Nat>, +kind: Nat, +count: Nat, +payload: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_segments(Target.code(),Target.inputs(xs,kind,count,payload,ptr),m,10n,fuel) ==
   fast(Params{xs,kind,count,payload,ptr,m,fuel},S.bits64(count)) : S.Value}:
  {==}

def branch(+h: Header, +b: Bool, +a: S.Value, +c: S.Value) ->
  {S.choose(S.bit(b),finish(h,a),finish(h,c)) == finish(h,S.choose(S.bit(b),a,c)) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def stop(h: Header) -> {S.Fault{} == finish(h,S.Fault{}) : S.Value}:
  match h:
    case Params{xs,kind,count,payload,ptr,m,fuel}:
      {==}

def rounds(n: Nat, +h: Header, +i: Nat, +v: Nat) ->
  {loop(n,h,i,v) == finish(h,X.run(n,X.Unsigned{},i,v)) : S.Value}:
  match n:
    case 0n:
      stop(h)
    case 1n+j:
      +j = j
      +q = B.high(7n,v)
      +next = X.run(j,X.Unsigned{},1n+i,q)
      +b = X.more(X.Unsigned{},v)
      +a = S.word(i)
      +result = X.run(1n+j,X.Unsigned{},i,v)
      %Equal.sym(S.Value,result,S.choose(S.bit(b),next,a),X.step(j,X.Unsigned{},i,v)) :
        {loop(1n+j,h,i,v) == finish(h,_) : S.Value}
      %Equal.sym(S.Value,loop(j,h,1n+i,q),finish(h,next),rounds(j,h,1n+i,q)) :
        {M.cases(X.Unsigned{},v,finish(h,a),_) == finish(h,S.choose(S.bit(b),next,a)) : S.Value}
      Equal.trans(S.Value,M.cases(X.Unsigned{},v,finish(h,a),finish(h,next)),
        S.choose(S.bit(b),finish(h,next),finish(h,a)),finish(h,S.choose(S.bit(b),next,a)),
        M.equivalent(X.Unsigned{},v,finish(h,a),finish(h,next)),branch(h,b,next,a))

def distributed(+h: Header, +v: Nat, +a: S.Value, +b: S.Value, +c: S.Value) ->
  {H.select(v,finish(h,a),finish(h,b),finish(h,c)) == finish(h,U.paths(v,a,b,c)) : S.Value}:
  +p = Nat.is_ge(v,128n)
  +q = Z.high(14n,v)
  %H.invert(v,a,b,c) : {H.select(v,finish(h,a),finish(h,b),finish(h,c)) == finish(h,_) : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(q),finish(h,c),finish(h,b)),finish(h,S.choose(S.bit(q),c,b)),
             branch(h,q,c,b)) :
    {S.choose(S.bit(p),_,finish(h,a)) == finish(h,H.select(v,a,b,c)) : S.Value}
  branch(h,p,S.choose(S.bit(q),c,b),a)

def computed(+h: Header, +count: Nat) ->
  {fast(h,S.bits64(count)) == finish(h,S.word(L.width(count))) : S.Value}:
  +v = S.bits64(count)
  +q = B.high(14n,v)
  +slow = X.run(10n,X.Unsigned{},2n,q)
  %X.unsigned_correct(count) : {fast(h,v) == finish(h,_) : S.Value}
  %Equal.sym(S.Value,loop(10n,h,2n,q),finish(h,slow),rounds(10n,h,2n,q)) :
    {H.select(v,finish(h,S.word(1n)),finish(h,S.word(2n)),_) == finish(h,X.unsigned(v)) : S.Value}
  distributed(h,v,S.word(1n),S.word(2n),slow)

def length(count: Nat, payload: Nat) -> Nat:
  S.sum(64n,S.bits64(payload),L.width(count))

def layout(+kind: Nat, +count: Nat, +len: Nat) ->
  {Y.suffix(fields(kind,count,len)) == L.bytes(kind,count,len) : List<&2,Nat>}:
  %User.normalized(64n,count) :
    {Y.suffix(fields(kind,count,len)) ==
     B.low(8n,S.bits64(kind)) <> S.concat(D.encode(10n,B.low(64n,len)),D.encode(10n,_)) : List<&2,Nat>}
  {==}

def wrap(+count: Nat, +payload: Nat, +m: Nat) ->
  {S.calculate(S.Plus{},False{},S.Modulo{m},S.word64(payload),Model.callee2(S.word64(S.bits64(count)))) ==
   S.word(length(count,payload)) : S.Value}:
  %Equal.sym(S.Value,Model.callee2(S.word64(S.bits64(count))),S.word(L.width(count)),User.measured(count)) :
    {S.calculate(S.Plus{},False{},S.Modulo{m},S.word64(payload),_) == S.word(length(count,payload)) : S.Value}
  {==}

def wrapped(+xs: List<&2,Nat>, +kind: Nat, +count: Nat, +payload: Nat, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,kind,count,payload),S.Modulo{m}) ==
   S.Good{S.Buffer{xs,L.bytes(kind,count,length(count,payload))}} : S.Value}:
  +n = length(count,payload)
  +sum = S.calculate(S.Plus{},False{},S.Modulo{m},S.word64(payload),Model.callee2(S.word64(S.bits64(count))))
  %Equal.sym(S.Value,sum,S.word(n),wrap(count,payload,m)) :
    {User.write(xs,kind,count,_) == S.Good{S.Buffer{xs,L.bytes(kind,count,n)}} : S.Value}
  User.emitted(xs,kind,count,n)

def assembled(+fuel: Nat, +xs: List<&2,Nat>, +kind: Nat, +count: Nat, +payload: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_segments(Target.code(),Target.inputs(xs,kind,count,payload,ptr),m,10n,fuel) ==
   Y.run(fields(kind,count,length(count,payload)),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},
         ptr,xs,Nil{},0n,0n,Y.capacity(fields(kind,count,length(count,payload))),m,fuel) : S.Value}:
  +h : Header = Params{xs,kind,count,payload,ptr,m,fuel}
  Equal.trans(S.Value,W.run_segments(Target.code(),Target.inputs(xs,kind,count,payload,ptr),m,10n,fuel),
    fast(h,S.bits64(count)),finish(h,S.word(L.width(count))),
    program(fuel,xs,kind,count,payload,ptr,m),computed(h,count))

# Instantiate both budgets after the caller and callee proofs meet.
def share(+code: W.Code, +ls: W.Locals, +m: Nat, +result: S.Value,
          p: {W.run_segments(code,ls,m,10n,10n) == result : S.Value}) ->
  {W.run_with(code,ls,m,10n) == result : S.Value}:
  p

def Target.execution(xs,kind,count,payload,ptr,m):
  +xs = xs
  +kind = kind
  +count = count
  +payload = payload
  +ptr = ptr
  +m = m
  +n = length(count,payload)
  +fs = fields(kind,count,n)
  +ls = Target.inputs(xs,kind,count,payload,ptr)
  +writer : Y.Writer = Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}}
  Y.certified(fs,Target.code(),ls,writer,
    ptr,xs,m,L.bytes(kind,count,n),G.eval(C.tree(),C.inputs(xs,kind,count,payload),S.Modulo{m}),
    share(Target.code(),ls,m,Y.run(fs,writer,ptr,xs,Nil{},0n,0n,Y.capacity(fs),m,10n),
          assembled(10n,xs,kind,count,payload,ptr,m)),
    F.all(fs,ptr,m),layout(kind,count,n),wrapped(xs,kind,count,payload,m))
