import Base
import ./DecimalSite.bend as D
import ./InlineAppend.bend as A
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./StorageRoute.bend as Route
import ./StorageTypeText.bend as Text
import ./Wasm.bend as W

# The two format sites use disjoint 32-byte regions of one frame.
def site() -> D.Site:
  D.Site{70n,43n,64n}

def closing() -> W.Code:
  W.Step{W.Get{5n},W.Step{W.WriteFrame{},W.End{}}}

def skip() -> W.Code:
  W.Step{W.Br{0n},W.End{}}

def next() -> D.Rest:
  D.Later{skip(),D.Later{closing(),D.Returns{}}}

def later() -> D.Rest:
  D.Later{W.End{},next()}

# The empty continuation of the inner block leaves two labels
# before continuing with the final branch and frame release.
def leaving(f: W.Flow,+m: Nat) -> S.Value:
  D.settle(site(),next(),W.leave(f),m,10n)

def resume(+f: W.Flow,+m: Nat) ->
  {leaving(f,m) == D.settle(site(),later(),f,m,10n) : S.Value}:
  %Equal.sym(W.Flow,D.proceed(site(),W.End{},W.leave(f),m,10n),W.leave(f),D.ended(site(),W.leave(f),m,10n)) :
    {leaving(f,m) == D.settle(site(),next(),_,m,10n) : S.Value}
  {==}

def row_slot(data: Nat,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{data,180n,W.Column{0n,0n,W.Word{},W.Column{88n,11n,W.Word{},W.Unknown{}}},xs}

def record(ptr: Nat,header: W.Slot) -> W.Slot:
  W.Record{ptr,0n,W.Cell{20n,header,W.Unknown{}}}

def start(ls: W.Locals,+rec: W.Slot,+i: Nat) -> W.Locals:
  +framed : W.Locals = W.SetAt{6n,W.Frame{64n},W.SetAt{5n,W.Frame{0n},ls}}
  +saved : W.Locals = W.SetAt{7n,W.Flag{False{}},W.SetAt{13n,W.Long{i},W.SetAt{6n,rec,framed}}}
  W.SetAt{9n,W.Flag{False{}},W.SetAt{14n,W.Long{i},W.SetAt{8n,rec,saved}}}

def restart(ls: W.Locals,+rec: W.Slot,+i: Nat) -> W.Locals:
  +saved : W.Locals = W.SetAt{6n,W.Flag{False{}},W.SetAt{11n,W.Long{i},W.SetAt{3n,rec,ls}}}
  W.SetAt{8n,W.Flag{False{}},W.SetAt{13n,W.Long{i},W.SetAt{7n,rec,saved}}}

# The registers left by the two copies of cc_kind and cc_relative_cell.
def first_false(ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Flag{False{}},W.SetAt{11n,W.Long{0n},ls}}

def first_kind(ls: W.Locals,+h: W.Slot,row: W.Slot,k: Nat) -> W.Locals:
  W.SetAt{11n,W.Long{k},W.SetAt{15n,row,W.SetAt{8n,h,W.SetAt{10n,h,ls}}}}

def first_width(ls: W.Locals,h: W.Slot,row: W.Slot,n: Nat) -> W.Locals:
  W.SetAt{3n,W.Flag{Cmp.is_ge(Z.compare(n,0n))},W.SetAt{11n,row,W.SetAt{6n,h,ls}}}

def second_false(ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Flag{False{}},W.SetAt{12n,W.Long{0n},ls}}

def second_kind(ls: W.Locals,+h: W.Slot,row: W.Slot,k: Nat) -> W.Locals:
  W.SetAt{12n,W.Long{k},W.SetAt{14n,row,W.SetAt{7n,h,W.SetAt{9n,h,ls}}}}

def second_width(ls: W.Locals,h: W.Slot,row: W.Slot,n: Nat) -> W.Locals:
  W.SetAt{4n,W.Flag{Cmp.is_ge(Z.compare(n,0n))},W.SetAt{12n,row,W.SetAt{3n,h,ls}}}

def plain() -> List<&2,Nat>:
  [103n,95n,116n]

def sized() -> List<&2,Nat>:
  [117n,105n,110n,116n]

def literal(ls: W.Locals,ptr: Nat,pre: List<&2,Nat>,+image: Nat,+bytes: List<&2,Nat>,+len: Nat) -> W.Locals:
  +out : W.Locals = W.SetAt{3n,A.out(ptr,pre,70n),ls}
  +view : W.Locals = W.SetAt{11n,W.Packed{image,len,bytes},out}
  W.SetAt{6n,W.Offset{len},W.SetAt{4n,W.Pointer{image,bytes},view}}

def ready(ls: W.Locals,a: Nat,x: Nat) -> W.Locals:
  W.SetAt{6n,W.Flag{False{}},W.SetAt{4n,W.Frame{a},W.SetAt{11n,W.Long{x},ls}}}

def id_field(code: W.Code,ls: W.Locals,ptr: Nat,+pre: List<&2,Nat>,image: Nat,i: Nat,+m: Nat) -> S.Value:
  +ns = ready(literal(ls,ptr,pre,image,plain(),3n),32n,i)
  leaving(D.proceed(site(),code,T.run(ns,A.complete(W.Saved{},pre,plain(),70n,64n,W.BaseLocals{})),m,10n),m)

def width_field(code: W.Code,fall: W.Code,ls: W.Locals,ptr: Nat,+pre: List<&2,Nat>,image: Nat,
                h: W.Slot,row: W.Slot,n: Nat,+m: Nat) -> S.Value:
  +out = literal(ls,ptr,pre,image,sized(),4n)
  +ns = ready(W.SetAt{11n,row,W.SetAt{4n,h,out}},0n,S.multiply(64n,n,8n))
  +begin = T.run(ns,A.complete(W.Saved{},pre,sized(),70n,64n,W.BaseLocals{}))
  leaving(D.proceed(site(),fall,W.leave(D.proceed(site(),code,begin,m,10n)),m,10n),m)

# The repeated check restores the forwarded record and recomputes
# its header. The two formatting loops are still arbitrary code.
type Context is Data:
  Inputs{quantity: W.Code, generic: W.Code, fall: W.Code, ptr: Nat, pre: List<&2,Nat>,
         rec: W.Slot, h: W.Slot, row: W.Slot, image0: Nat, image1: Nat,
         id: Nat, kind: Nat, width: Nat, m: Nat}

def paths(c: Context,ls: W.Locals) -> Route.Paths:
  match c:
    case Inputs{quantity,+generic,fall,+ptr,+pre,rec,+h,+row,+image0,image1,+i,k,+n,+m}:
      +base = restart(ls,rec,i)
      +kind = second_kind(base,h,row,k)
      +test = second_width(kind,h,row,n)
      Route.From{
        id_field(generic,second_false(base),ptr,pre,image0,i,m),
        id_field(generic,test,ptr,pre,image0,i,m),
        width_field(quantity,fall,test,ptr,pre,image1,h,row,n,m),
        id_field(generic,W.SetAt{4n,W.Flag{False{}},kind},ptr,pre,image0,i,m),
        id_field(generic,second_false(W.SetAt{9n,h,base}),ptr,pre,image0,i,m)}

def arrive(+c: Context,+base: W.Locals,+len: Nat) -> S.Value:
  match c:
    case Inputs{+q,+g,+f,+ptr,+pre,+rec,+h,+row,+image0,+image1,+i,+k,+n,+m}:
      +ctx : Context = Inputs{q,g,f,ptr,pre,rec,h,row,image0,image1,i,k,n,m}
      +ls = start(base,rec,i)
      +kind = first_kind(ls,h,row,k)
      +test = first_width(kind,h,row,n)
      Route.run(Z.compare(i,0n),Z.compare(i,len),Nat.cmp(i,len),Nat.is_eq(k,7n),Cmp.is_ge(Z.compare(n,0n)),Nat.is_eq(n,0n),
        paths(ctx,first_false(ls)),paths(ctx,W.SetAt{11n,row,W.SetAt{3n,h,test}}),
        paths(ctx,test),paths(ctx,W.SetAt{3n,W.Flag{False{}},kind}),paths(ctx,first_false(W.SetAt{10n,h,ls})),
        S.Good{S.Buffer{pre,Text.variable()}})
