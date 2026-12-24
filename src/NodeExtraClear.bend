import Base
import ./Enlarge.bend as E
import ./Laps.bend as Laps
import ./NodeExtraChunk.bend as C
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtras.bend as X
import ./NodeExtraSteps.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncResult.bend as Y
import ./Wasm.bend as W

# The first loop of a rebuild. It stores a zero in every old slot.

# What the call works on. The loops change the slots only.
type Site is Data:
  Site{nodes: List<&2,List<&2,Nat>>, slots: List<&2,List<&2,Nat>>, direct: List<&2,List<&2,Nat>>, extras: List<&2,List<&2,Nat>>, count: Nat, id: Nat, place: N.Place}

def fields(o: Site, +slots: List<&2,List<&2,Nat>>) -> W.Slot:
  match o:
    case Site{nodes,first,direct,extras,count,id,p}: N.fields(nodes,slots,direct,extras,count,p)

def scope(+size: W.Slot, +length: W.Slot, o: Site) -> W.Locals:
  match o:
    case Site{+nodes,+slots,+direct,+extras,+count,+id,+p}: L.fixed(size,length,id,p,N.fields(nodes,slots,direct,extras,count,p))

def before(+z: Nat, +h: Nat, +o: Site, +g: List<&2,List<&2,Nat>>, +i: Nat) -> W.Flow:
  W.Run{W.SetAt{6n,W.Long{i},scope(W.Long{z},W.Long{h},o)},W.EmptyStack{},L.working(fields(o,g))}

def behind(+z: Nat, +h: Nat, +o: Site, +g: List<&2,List<&2,Nat>>, +i: Nat) -> W.Flow:
  W.Jump{0n,W.SetAt{6n,W.Long{i},scope(W.Long{z},W.Long{h},o)},L.working(fields(o,g))}

def visit(+z: Nat, +h: Nat, +o: Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat) -> W.Lap:
  W.note_lap(Laps.visit(~W.note_inner,L.clear(),before(z,h,o,g,i),m,8288n))

def laps(+k: Nat, +l: W.Lap, +z: Nat, +h: Nat, +o: Site, +m: Nat) -> W.Flow:
  W.note_laps(~W.note_inner,k,l,L.clear(),[6n],scope(W.Long{z},W.Long{h},o),m,8288n)

def stores(+z: Nat, +h: Nat, o: Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat,
           +more: {Cmp.is_ge(Z.order(Z.high(63n,i),Z.high(63n,h),i,h)) == False{} : Bool}, +inside: {Nat.is_lt(i,S.rows(g)) == True{} : Bool}) ->
  Laps.Goes(visit(z,h,o,g,i,m),[6n],scope(W.Long{z},W.Long{h},o),before(z,h,o,S.replaced(g,i,0n,0n),S.sum(64n,i,1n))):
  match o:
    case Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      +o : Site = Site{nodes,slots,direct,extras,count,id,p}
      Laps.onto(~W.note_inner,L.clear(),K.Turn{0n,False{},K.Turn{6n,True{},K.Turn{1n,True{},K.Ahead{}}}},before(z,h,o,g,i),m,8288n,[6n],scope(W.Long{z},W.Long{h},o),
        before(z,h,o,S.replaced(g,i,0n,0n),S.sum(64n,i,1n)),(more,(inside,(inside,{==}))))

def leaves(+z: Nat, +h: Nat, o: Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat, +none: {Cmp.is_ge(Z.order(Z.high(63n,i),Z.high(63n,h),i,h)) == True{} : Bool}) ->
  {visit(z,h,o,g,i,m) == W.Off{behind(z,h,o,g,i)} : W.Lap}:
  match o:
    case Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      +o : Site = Site{nodes,slots,direct,extras,count,id,p}
      Laps.out(~W.note_inner,L.clear(),K.Turn{0n,True{},K.Ahead{}},before(z,h,o,g,i),m,8288n,behind(z,h,o,g,i),(none,{==}))

# The first i slots are clear and the rest is as it was.
def table(i: Nat, +rest: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  S.join_rows(X.zeros(i),rest)

def one_row(row: List<&2,Nat>, ok: {S.one_cell(row) == True{} : Bool}) -> {S.set_cell(row,0n,0n) == [0n] : List<&2,Nat>}:
  match row:
    case Nil{}: {==}
    case x <> Nil{}: {==}
    case +x <> +y <> +t: Empty.absurd({S.set_cell(x <> y <> t,0n,0n) == [0n] : List<&2,Nat>},E.conflict(ok))

def cleared(i: Nat, +row: List<&2,Nat>, +rest: List<&2,List<&2,Nat>>, +ok: {S.one_cell(row) == True{} : Bool}) ->
  {S.replaced(table(i,row <> rest),i,0n,0n) == table(1n+i,rest) : List<&2,List<&2,Nat>>}:
  match i:
    case 0n:
      %Equal.sym(List<&2,Nat>,S.set_cell(row,0n,0n),[0n],one_row(row,ok)) : {_ <> rest == [0n] <> rest : List<&2,List<&2,Nat>>}
      {==}
    case 1n+ +j:
      %Equal.sym(List<&2,List<&2,Nat>>,S.replaced(table(j,row <> rest),j,0n,0n),table(1n+j,rest),cleared(j,row,rest,ok)) : {[0n] <> _ == [0n] <> table(1n+j,rest) : List<&2,List<&2,Nat>>}
      {==}

def size(+i: Nat, +rest: List<&2,List<&2,Nat>>) -> {S.rows(table(i,rest)) == Nat.add(i,S.rows(rest)) : Nat}:
  %Equal.sym(Nat,S.rows(table(i,rest)),Nat.add(S.rows(X.zeros(i)),S.rows(rest)),E.joined(X.zeros(i),rest)) : {_ == Nat.add(i,S.rows(rest)) : Nat}
  %Equal.sym(Nat,S.rows(X.zeros(i)),i,E.repeated(i,[S.Scalar{0n}])) : {Nat.add(_,S.rows(rest)) == Nat.add(i,S.rows(rest)) : Nat}
  {==}

def one(i: Nat) -> {Nat.add(i,1n) == 1n+i : Nat}:
  match i:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Nat,Nat.add(j,1n),1n+j,one(j)) : {1n+_ == 2n+j : Nat}
      {==}

def slid(i: Nat, +r: Nat) -> {Nat.add(i,1n+r) == Nat.add(1n+i,r) : Nat}:
  match i:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Nat,Nat.add(j,1n+r),Nat.add(1n+j,r),slid(j,r)) : {1n+_ == 1n+Nat.add(1n+j,r) : Nat}
      {==}

# The next index does not wrap.
def next(+i: Nat, +h: Nat, +low: {Z.high(63n,h) == False{} : Bool}, +less: {Nat.is_lt(i,h) == True{} : Bool}) -> {S.sum(64n,i,1n) == 1n+i : Nat}:
  +sum : {Nat.add(i,1n) == 1n+i : Nat} = one(i)
  Equal.trans(Nat,S.sum(64n,i,1n),Nat.add(i,1n),1n+i,
    C.total(64n,i,1n,%Equal.sym(Nat,Nat.add(i,1n),1n+i,sum) : {Z.high(64n,_) == False{} : Bool} Y.shrunk(64n,1n+i,1n+h,less,P.successor(63n,h,low))),sum)

def compared(+i: Nat, +h: Nat, +b: Bool, +one: {Z.high(63n,i) == False{} : Bool}, +two: {Z.high(63n,h) == False{} : Bool}, same: {Nat.is_ge(i,h) == b : Bool}) ->
  {Cmp.is_ge(Z.order(Z.high(63n,i),Z.high(63n,h),i,h)) == b : Bool}:
  %Equal.sym(Bool,Z.high(63n,i),False{},one) : {Cmp.is_ge(Z.order(_,Z.high(63n,h),i,h)) == b : Bool}
  %Equal.sym(Bool,Z.high(63n,h),False{},two) : {Cmp.is_ge(Z.order(False{},_,i,h)) == b : Bool}
  same

def least(n: Nat) -> {Nat.is_ge(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +k: least(k)

def under(+i: Nat, +h: Nat, +low: {Z.high(63n,h) == False{} : Bool}, +less: {Nat.is_lt(i,h) == True{} : Bool}) ->
  {Cmp.is_ge(Z.order(Z.high(63n,i),Z.high(63n,h),i,h)) == False{} : Bool}:
  compared(i,h,False{},Y.shrunk(63n,i,h,less,low),low,R.reversed(Nat.cmp(i,h),less))

def head(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},E.conflict(ok))

def tail(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({b == True{} : Bool},E.conflict(ok))

def Cleared(+k: Nat, +z: Nat, +h: Nat, +o: Site, +m: Nat, +g: List<&2,List<&2,Nat>>, +i: Nat) -> Type:
  {laps(k,visit(z,h,o,g,i,m),z,h,o,m) == behind(z,h,o,X.zeros(h),h) : W.Flow}

def ended(+k: Nat, +z: Nat, +h: Nat, +o: Site, +m: Nat, +low: {Z.high(63n,h) == False{} : Bool}) -> Cleared(k,z,h,o,m,table(h,Nil{}),h):
  +all : {table(h,Nil{}) == X.zeros(h) : List<&2,List<&2,Nat>>} = C.whole(X.zeros(h))
  %Equal.sym(List<&2,List<&2,Nat>>,table(h,Nil{}),X.zeros(h),all) : Cleared(k,z,h,o,m,_,h)
  Laps.off(~W.note_inner,visit(z,h,o,X.zeros(h),h,m),k,L.clear(),[6n],scope(W.Long{z},W.Long{h},o),m,8288n,behind(z,h,o,X.zeros(h),h),
    leaves(z,h,o,X.zeros(h),h,m,compared(h,h,True{},low,low,least(h))))

def turn(+k: Nat, +z: Nat, +h: Nat, +o: Site, +m: Nat, +i: Nat, +row: List<&2,Nat>, +rest: List<&2,List<&2,Nat>>, +low: {Z.high(63n,h) == False{} : Bool},
         +less: {Nat.is_lt(i,h) == True{} : Bool}, +inside: {Nat.is_lt(i,S.rows(table(i,row <> rest))) == True{} : Bool}, +cell: {S.one_cell(row) == True{} : Bool}, ih: Cleared(k,z,h,o,m,table(1n+i,rest),1n+i)) ->
  Cleared(1n+k,z,h,o,m,table(i,row <> rest),i):
  +g = table(i,row <> rest)
  +new = table(1n+i,rest)
  +start = before(z,h,o,new,1n+i)
  ok : Laps.Goes(visit(z,h,o,g,i,m),[6n],scope(W.Long{z},W.Long{h},o),start) =
    %next(i,h,low,less) : Laps.Goes(visit(z,h,o,g,i,m),[6n],scope(W.Long{z},W.Long{h},o),before(z,h,o,new,_))
    %cleared(i,row,rest,cell) : Laps.Goes(visit(z,h,o,g,i,m),[6n],scope(W.Long{z},W.Long{h},o),before(z,h,o,_,S.sum(64n,i,1n)))
    stores(z,h,o,g,i,m,under(i,h,low,less),inside)
  Equal.trans(W.Flow,laps(1n+k,visit(z,h,o,g,i,m),z,h,o,m),laps(k,visit(z,h,o,new,1n+i,m),z,h,o,m),behind(z,h,o,X.zeros(h),h),
    Laps.again(~W.note_inner,visit(z,h,o,g,i,m),k,L.clear(),[6n],scope(W.Long{z},W.Long{h},o),m,8288n,start,ok),ih)

def clears(k: Nat, +z: Nat, +h: Nat, +o: Site, +m: Nat, +i: Nat, rest: List<&2,List<&2,Nat>>, +low: {Z.high(63n,h) == False{} : Bool},
           +sum: {Nat.add(i,S.rows(rest)) == h : Nat}, +cells: {S.single_rows(rest) == True{} : Bool}, +room: {Nat.is_le(S.rows(rest),k) == True{} : Bool}) -> Cleared(k,z,h,o,m,table(i,rest),i):
  match k rest:
    case +k Nil{}:
      +same : {i == h : Nat} = %C.right_zero(i) : {_ == h : Nat} sum
      %Equal.sym(Nat,i,h,same) : Cleared(k,z,h,o,m,table(_,Nil{}),_)
      ended(k,z,h,o,m,low)
    case 0n +row <> +rest: Empty.absurd(Cleared(0n,z,h,o,m,table(i,row <> rest),i),E.conflict(room))
    case 1n+ +k +row <> +rest:
      turn(k,z,h,o,m,i,row,rest,low,%sum : {Nat.is_lt(i,_) == True{} : Bool} C.ahead(i,S.rows(rest)),
        %Equal.sym(Nat,S.rows(table(i,row <> rest)),Nat.add(i,1n+S.rows(rest)),size(i,row <> rest)) : {Nat.is_lt(i,_) == True{} : Bool} C.ahead(i,S.rows(rest)),
        head(S.one_cell(row),S.single_rows(rest),cells),clears(k,z,h,o,m,1n+i,rest,low,%slid(i,S.rows(rest)) : {_ == h : Nat} sum,tail(S.one_cell(row),S.single_rows(rest),cells),room))
