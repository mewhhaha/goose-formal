import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SlotBits.bend as I
import ./Target.bend as Target

def Target.execution(xs,last,ys,symbol,live,record,bits,slots,header,m):
  +ys = ys
  +i = symbol
  I.compiled(Z.compare(i,0n),Z.compare(i,S.rows(ys)),Nat.cmp(i,S.rows(ys)),live,xs,ys,i,m)
