import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Capture.bend as C
import ./Goose.bend as G
import ./Hash.bend as H
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

def index_key() -> List<&2,Bool>:
  B.expand([121n,115n,93n,113n,25n,118n,25n,43n,22n],64n)

def subject_key() -> List<&2,Bool>:
  B.expand([99n,92n,74n,21n,124n,78n,114n,117n,5n,1n],64n)

def mix(frame: Nat,key: Nat,index: Nat,subject: Nat) -> Nat:
  a = S.by_literal(64n,frame,K.first())
  b = S.by_literal(64n,key,K.second())
  c = S.by_literal(64n,index,index_key())
  d = S.by_literal(64n,subject,subject_key())
  B.exclusive(64n,B.exclusive(64n,B.exclusive(64n,a,b),c),d)

def key(query: Nat,flag: Bool) -> Nat:
  S.sum(64n,S.multiply(64n,S.bits64(query),2n),Bool.pick(Nat,flag,1n,0n))

def hash(frame: Nat,query: Nat,index: Nat,subject: Nat,flag: Bool) -> Nat:
  h = mix(S.bits64(frame),key(query,flag),S.bits64(index),S.bits64(subject))
  B.half(H.finish(64n,29n,h))

law bucket_key:
  for +frame: Nat
  for +query: Nat
  for +index: Nat
  for +subject: Nat
  for +flag: Bool
  for ok: {G.eval(Requires.entry(),C.inputs(frame,query,index,subject,flag),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(frame,query,index,subject,flag) == S.word(hash(frame,query,index,subject,flag)) : S.Value}

law nonnegative:
  for +frame: Nat
  for +query: Nat
  for +index: Nat
  for +subject: Nat
  for +flag: Bool
  for ok: {G.eval(Requires.entry(),C.inputs(frame,query,index,subject,flag),S.Exact{}) == S.bit(True{}) : S.Value}
  (&v:Nat -> {Model.run(frame,query,index,subject,flag) == S.word(v) : S.Value} & Z.Below(v,Z.weight(63n)))
