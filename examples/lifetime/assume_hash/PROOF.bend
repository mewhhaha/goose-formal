import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Hash.bend as H
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Product.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def finish(+x: Nat) ->
  {S.word(B.half(B.exclusive(64n,x,B.high(29n,x)))) == S.word(B.half(H.finish(64n,29n,x))) : S.Value}:
  %H.pointwise(64n,x,B.high(29n,x)) :
    {S.word(B.half(B.exclusive(64n,x,B.high(29n,x)))) == S.word(B.half(_)) : S.Value}
  {==}

def hash(frame: Nat,key: S.Value,index: Nat,subject: Nat) -> S.Value:
  a = S.word(S.by_literal(64n,frame,K.first()))
  b = S.binary(S.Multiply{64n},S.Exact{},key,S.Good{S.Flags{K.second()}})
  c = S.word(S.by_literal(64n,index,L.index_key()))
  d = S.word(S.by_literal(64n,subject,L.subject_key()))
  ab = S.binary(S.BitXor{64n},S.Exact{},a,b)
  abc = S.binary(S.BitXor{64n},S.Exact{},ab,c)
  S.bind(S.binary(S.BitXor{64n},S.Exact{},abc,d),+h =>
    S.bind(S.binary(S.BitXor{64n},S.Exact{},h,S.apply(~S.shr,h,S.word(29n))),+v =>
      S.apply(~S.shr,v,S.word(1n))))

def packed(+a: Nat,+x: S.Value,+b: Nat,+c: Nat,+key: Nat,p: {x == S.word(key) : S.Value}) ->
  {hash(a,x,b,c) == S.word(B.half(H.finish(64n,29n,L.mix(a,key,b,c)))) : S.Value}:
  +h = L.mix(a,key,b,c)
  %Equal.sym(S.Value,x,S.word(key),p) :
    {hash(a,_,b,c) == S.word(B.half(H.finish(64n,29n,h))) : S.Value}
  finish(h)

def check(+frame: Nat,+query: Nat,+index: Nat,+subject: Nat,+bit: Nat,
          ok: {P.input(S.product_fits(query,2n),S.multiply(64n,query,2n),bit) == S.bit(True{}) : S.Value}) ->
  {hash(frame,P.term(S.product_fits(query,2n),S.multiply(64n,query,2n),bit),index,subject) ==
   S.word(B.half(H.finish(64n,29n,L.mix(frame,S.sum(64n,S.multiply(64n,query,2n),bit),index,subject)))) : S.Value}:
  +fits = S.product_fits(query,2n)
  +v = S.multiply(64n,query,2n)
  packed(frame,P.term(fits,v,bit),index,subject,S.sum(64n,v,bit),P.affine(fits,v,bit,ok))

def L.bucket_key(frame,query,index,subject,flag,ok):
  match flag:
    case True{}: check(S.bits64(frame),S.bits64(query),S.bits64(index),S.bits64(subject),1n,ok)
    case False{}: check(S.bits64(frame),S.bits64(query),S.bits64(index),S.bits64(subject),0n,ok)

def bounded(+k: Nat,+h: Nat,+v: S.Value,p: {v == S.word(B.half(H.finish(1n+k,29n,h))) : S.Value}) ->
  (&x:Nat -> {v == S.word(x) : S.Value} & Z.Below(x,Z.weight(k))):
  (B.half(H.finish(1n+k,29n,h)),(p,H.reduced(k,29n,h)))

def L.nonnegative(frame,query,index,subject,flag,ok):
  +frame = frame
  +query = query
  +index = index
  +subject = subject
  +flag = flag
  h = L.mix(S.bits64(frame),L.key(query,flag),S.bits64(index),S.bits64(subject))
  bounded(63n,h,Model.run(frame,query,index,subject,flag),L.bucket_key(frame,query,index,subject,flag,ok))

def Safety.total(frame,query,index,subject,flag,ok):
  +frame = frame
  +query = query
  +index = index
  +subject = subject
  +flag = flag
  K.witness(Model.run(frame,query,index,subject,flag),L.hash(frame,query,index,subject,flag),
    L.bucket_key(frame,query,index,subject,flag,ok))

def Safety.satisfiable():
  (0n,(0n,(0n,(0n,(False{},{==})))))
