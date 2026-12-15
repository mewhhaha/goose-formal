import Base
import ./Access.bend as A
import ./Update.bend as U
import ./Memory.bend as M
import ./Store.bend as T
import ./Semantics.bend as S

# The source supplies the representation and index inputs. Only the
# machine path is used to calculate the actual store address.
def Store(+src: A.Place, +dst: A.Place) -> Type:
  @+x:A.Selection -> @+mem:List<&2,Nat> -> @+root:Nat -> @+data:List<&2,Nat> ->
  A.Represents(src,x,mem,A.skip(root,mem)) -> U.present(A.value(x)) ->
  {True{} == Nat.is_eq(S.count(data),S.count(A.value(x))) : Bool} ->
  {T.put_block(U.address(dst,mem,A.skip(root,mem),root,A.indices(x)),data,mem) ==
   Some{S.concat(A.take(U.address(src,mem,A.skip(root,mem),root,A.indices(x)),mem),M.append(data,U.suffix(x)))} :
   Maybe<&2,List<&2,Nat>>}

def Load(+src: A.Place, +dst: A.Place) -> Type:
  @+x:A.Selection -> @+mem:List<&2,Nat> -> @+root:Nat ->
  A.Represents(src,x,mem,A.skip(root,mem)) ->
  {Some{A.value(x)} == A.read(dst,mem,A.skip(root,mem),A.indices(x)) : Maybe<&2,List<&2,Nat>>}

def store(+path: A.Place) -> Store(path,path):
  U.certify(path)

def load(+path: A.Place) -> Load(path,path):
  A.certify(path)
