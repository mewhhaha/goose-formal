import Base
import ./FlatScanMemo.bend as M
import ./LayoutSchedule.bend as L
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./TailRule.bend as Y
import ./Wasm.bend as W

# The memo prefix binds only ordinary locals. Check this on all arms
# of the quoted prefix before selecting the branch of the cache miss.
def empty(l: W.Locals) -> Bool:
  match l:
    case W.BaseLocals{}: True{}
    case _: False{}

def barred(+l: W.Locals,no: {False{} == True{} : Bool}) ->
  {l == W.BaseLocals{} : W.Locals}:
  Empty.absurd({l == W.BaseLocals{} : W.Locals},L.impossible(no))

def base(+l: W.Locals,ok: {empty(l) == True{} : Bool}) ->
  {l == W.BaseLocals{} : W.Locals}:
  match l:
    case W.BaseLocals{}: {==}
    case W.EmptyPages{}: barred(W.EmptyPages{},ok)
    case W.GlobalView{a,b,c,x,l}: barred(W.GlobalView{a,b,c,x,l},ok)
    case W.ImageAt{a,b,c,p,x,l}: barred(W.ImageAt{a,b,c,p,x,l},ok)
    case W.FlagAt{a,b,c,f,l}: barred(W.FlagAt{a,b,c,f,l},ok)
    case W.VariablesAt{p,r,l}: barred(W.VariablesAt{p,r,l},ok)
    case W.AnswersAt{s,a,l}: barred(W.AnswersAt{s,a,l},ok)
    case W.SetAt{i,v,l}: barred(W.SetAt{i,v,l},ok)

def bare(f: W.Flow) -> Bool:
  match f:
    case W.Fork{_,l,r}: Bool.and(bare(l),bare(r))
    case W.Run{ls,_,_}: empty(W.shared(ls))
    case _: True{}

def left(+a: Bool,b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def right(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({b == True{} : Bool},L.impossible(ok))

def selected(+f: W.Flow,ok: {bare(f) == True{} : Bool}) ->
  {bare(F.path(f)) == True{} : Bool}:
  match f:
    case W.Fork{True{},+l,+r}: selected(l,left(bare(l),bare(r),ok))
    case W.Fork{False{},+l,+r}: selected(r,right(bare(l),bare(r),ok))
    case W.Jump{d,ls,st}: {==}
    case W.Run{ls,s,st}: ok
    case W.Exited{v,st}: {==}
    case W.Trap{}: {==}

def live(+f: W.Flow,+ls: W.Locals,+ys: Y.Rows(),
         same: {f == R.start(ls,ys) : W.Flow},ok: {bare(f) == True{} : Bool}) ->
  {W.shared(ls) == W.BaseLocals{} : W.Locals}:
  base(W.shared(ls),
    %same : {bare(_) == True{} : Bool}
    ok)

def arms(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code) ->
  {bare(M.read(a,xs,id,m,child,tail)) == True{} : Bool}:
  {==}

def local(+a: R.ABI,+xs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+tail: W.Code) ->
  {bare(F.path(M.read(a,xs,id,m,child,tail))) == True{} : Bool}:
  selected(M.read(a,xs,id,m,child,tail),arms(a,xs,id,m,child,tail))
