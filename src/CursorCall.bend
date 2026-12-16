import Base
import ./Bits.bend as B
import ./Cursor.bend as C
import ./CursorFrame.bend as F
import ./Loan.bend as L
import ./Summary.bend as Q
import ./Signed.bend as Z

# The cursor is packed, so unaligned addresses use exactly the same bytes.
def chunk(+n: Nat) -> Q.Quartet:
  Q.Octets{B.low(8n,n),B.low(8n,B.high(8n,n)),B.low(8n,B.high(16n,n)),B.low(8n,B.high(24n,n))}

def pack(+n: Nat) -> F.Wide:
  F.Octets64{chunk(n),chunk(B.high(32n,n))}

def bit(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def writes(again: Bool, tmp: F.Wide, tag: Nat, pos: C.Position) -> L.Effect:
  match again pos:
    case False{} C.At{i,k}: F.stores(8n,32n,37n,False{},pack(i),k,tmp,tag)
    case True{} C.At{i,k}: F.stores(8n,32n,37n,True{},tmp,tag,pack(i),k)

def bytes(f: F.Fixed, pos: C.Position) -> List<&2,Nat>:
  match pos:
    case C.At{i,k}: F.image(f,pack(i),k,0n)

def publish(+f: F.Fixed, +again: Bool, +tmp: F.Wide, +tag: Nat, +pos: C.Position,
            +a: F.Wide, +kind: Nat, +old: Nat) ->
  L.Frame(writes(again,tmp,tag,pos),F.image(f,a,kind,old),bytes(f,pos)):
  match again pos:
    case False{} C.At{i,k}: F.checked()(f,False{},a,kind,old,pack(i),k,tmp,tag)
    case True{} C.At{i,k}: F.checked()(f,True{},a,kind,old,tmp,tag,pack(i),k)

def Returns(+hit: Bool, +bad: Nat, +i: Nat, +rows: List<&2,Nat>, +kind: Nat, +half: Bool,
            +f: F.Fixed, +again: Bool, +tmp: F.Wide, +tag: Nat) -> Type:
  L.Frame(Bool.pick(L.Effect,hit,writes(again,tmp,tag,C.next(bad,i,rows)),L.Observe{}),
    F.image(f,pack(i),kind,bit(half)),
    Bool.pick(List<&2,Nat>,hit,bytes(f,C.advance(bad,i,rows)),F.image(f,pack(i),kind,bit(half))))

def result(+hit: Bool, +bad: Nat, +i: Nat, +rows: List<&2,Nat>, +kind: Nat, +half: Bool,
           +f: F.Fixed, +again: Bool, +tmp: F.Wide, +tag: Nat) ->
  Returns(hit,bad,i,rows,kind,half,f,again,tmp,tag):
  match hit:
    case False{}: L.read(F.image(f,pack(i),kind,bit(half)))
    case True{}:
      %C.moves(bad,i,rows) :
        L.Frame(writes(again,tmp,tag,C.next(bad,i,rows)),F.image(f,pack(i),kind,bit(half)),bytes(f,_))
      publish(f,again,tmp,tag,C.next(bad,i,rows),pack(i),kind,bit(half))

def Call(+gt: Nat, +bad: Nat) -> Type:
  @+half:Bool -> @+kind:Nat -> @+i:Nat -> @+wanted:Z.Signed -> @+rows:List<&2,Nat> ->
  @+f:F.Fixed -> @+again:Bool -> @+tmp:F.Wide -> @+tag:Nat ->
    Returns(C.choice(gt,kind,half,wanted),bad,i,rows,kind,half,f,again,tmp,tag)

def checked(+gt: Nat, +bad: Nat) -> Call(gt,bad):
  +half => +kind => +i => +wanted => +rows => +f => +again => +tmp => +tag =>
    result(C.choice(gt,kind,half,wanted),bad,i,rows,kind,half,f,again,tmp,tag)
