import Base
import ./Bits.bend as B
import ./Capture.bend as Q
import ./Goose.bend as G
import ./HashWords.bend as H
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeText.bend as T
import ./SpongeWindow.bend as V
import ./Token.bend as K

# The four lanes and the word count of the caller's hash.
def sponge(h: H.State) -> T.Sponge:
  match h:
    case H.Hash{a,b,c,d,k}: T.Lanes{a,b,c,d,k}

# The compared program keeps its hash in the first field of a record.
def owner(s: T.Sponge) -> S.Value:
  S.put(0n,S.Good{T.record(s)},S.blank())

def wide(+x: Nat) -> Nat: B.extend(31n,32n,x)

# The bytes of the text that a token spans.
def piece(+text: List<&2,Nat>,+r: List<&2,Nat>) -> List<&2,Nat>:
  V.cut(K.start(r),Nat.sub(K.stop(r),K.start(r)),text)

# A field with a canonical number is only that number. A negative number
# has no field of its own, so the bytes of the field's name follow it.
def spelled(+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+h: H.State,+ord: Nat,+token: Nat) -> T.Sponge:
  Bool.pick(T.Sponge,Cmp.is_ge(Z.compare(ord,0n)),sponge(h),
    Bool.pick(T.Sponge,K.missing(token,S.rows(tokens)),sponge(h),T.bytes(piece(text,S.row_at(tokens,token)),sponge(h))))

# A field node outside the table absorbs the marker -1.
def hashed(+nodes: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+text: List<&2,Nat>,+canon: List<&2,List<&2,Nat>>,
    +h: H.State,+i: Nat) -> T.Sponge:
  +ord = wide(S.cell(S.row_at(canon,i),0n))
  Bool.pick(T.Sponge,K.missing(i,S.rows(canon)),sponge(H.absorb(h,H.Ones{})),
    spelled(tokens,text,H.absorb(h,H.Cell{ord}),ord,wide(S.cell(S.row_at(nodes,i),3n))))

law field_ord:
  for +nodes: List<&2,List<&2,Nat>>
  for +tokens: List<&2,List<&2,Nat>>
  for +text: List<&2,Nat>
  for +canon: List<&2,List<&2,Nat>>
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for +count: Nat
  for +field: Nat
  for allowed: {G.eval(Requires.entry(),Q.inputs(nodes,tokens,text,canon,a,b,c,d,count,field),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(nodes,tokens,text,canon,a,b,c,d,count,field) ==
    owner(hashed(nodes,tokens,text,canon,H.Hash{a,b,c,d,count},S.bits64(field))) : S.Value}
