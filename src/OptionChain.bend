import Base
import ./Bounds.bend as A
import ./RecordCompare.bend as R
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./StaticCompare.bend as C
import ./StaticViews.bend as V
import ./Wasm.bend as W

# A command-line option setter compares its text with several static
# names. The first arm with a matching name assigns its number to one
# field. The code below is the shape chosen by the optimizer, built
# from the names and numbers alone. Each use compares it with the
# entire decoded body.
type Name is Data:
  Name{view: V.Address, address: Nat, bytes: List<&2,Nat>}

type Arm is Data:
  Arm{value: Nat, first: Name, others: List<&2,Name>}

def phase(n: Nat) -> R.Phase:
  match n:
    case 0n: R.First{}
    case 1n: R.Second{}
    case 2n+k: R.Later{k}

def site(w: R.Width, n: Nat) -> R.Site:
  R.At{w,phase(n)}

def compare(+w: R.Width, +n: Nat, x: Name, tail: W.Code) -> W.Code:
  match x:
    case Name{z,p,bytes}: R.code(site(w,n),V.literal(z),tail)

def last(depth: Nat) -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{depth},W.End{}}}

# A block for several names. A match exits it, and a final mismatch
# exits the enclosing arm.
def names(others: List<&2,Name>, +w: R.Width, +n: Nat, x: Name) -> W.Code:
  match others:
    case Nil{}: compare(w,n,x,last(1n))
    case y <> rest: compare(w,n,x,W.Step{W.BrIf{0n},names(rest,w,1n+n,y)})

def test(+w: R.Width, +n: Nat, x: Name, others: List<&2,Name>, store: W.Code) -> W.Code:
  match others:
    case Nil{}: compare(w,n,x,R.unless(store))
    case y <> rest: W.Block{names(y <> rest,w,n,x),store}

# The record size, and the offset past byte 100 and declaration number
# of the field with the option.
type Shape is Data:
  Shape{width: R.Width, size: Nat, more: Nat, ordinal: Nat}

def store(k: Shape, value: Nat) -> W.Code:
  match k:
    case Shape{w,size,more,key}: R.assignment(w,size,R.field_at(more),value)

def width(k: Shape) -> R.Width:
  match k:
    case Shape{w,size,more,key}: w

def total(others: List<&2,Name>, n: Nat) -> Nat:
  match others:
    case Nil{}: 1n+n
    case x <> rest: total(rest,1n+n)

def follow(rest: List<&2,Arm>, code: W.Code) -> W.Code:
  match rest:
    case Nil{}: code
    case x <> more: W.Block{code,W.End{}}

def chain(arms: List<&2,Arm>, +k: Shape, +n: Nat, +error: W.Code) -> W.Code:
  match arms:
    case Nil{}: error
    case Arm{v,x,+others} <> +rest:
      W.Block{test(width(k),n,x,others,store(k,v)),follow(rest,chain(rest,k,total(others,n),error))}

def equal(+text: List<&2,Nat>, x: Name) -> Bool:
  match x:
    case Name{z,p,bytes}: Q.equal(text,bytes)

def member(others: List<&2,Name>, +text: List<&2,Nat>, x: Name) -> Bool:
  match others:
    case Nil{}: equal(text,x)
    case y <> rest: Bool.or(equal(text,x),member(rest,text,y))

def choose(arms: List<&2,Arm>, +text: List<&2,Nat>) -> Maybe<&2,Nat>:
  match arms:
    case Nil{}: None{}
    case Arm{v,x,others} <> rest: Bool.pick(Maybe<&2,Nat>,member(others,text,x),Some{v},choose(rest,text))

# The option is the first observed field.
def number(k: Shape, value: Nat, rest: W.Slot) -> W.Slot:
  match k:
    case Shape{w,size,more,key}: W.Entry{R.field_at(more),key,W.Long{value},rest}

def outcome(k: Shape, choice: Maybe<&2,Nat>, rest: W.Slot, other: W.Slot) -> W.Slot:
  match choice:
    case Some{v}: number(k,v,rest)
    case None{}: other

# Every name is initialized module data of a small length.
def Bound(+images: W.Locals, x: Name) -> Type:
  match x:
    case Name{z,p,+bytes}:
      {V.read(z,images) == C.key(C.Inputs{Nil{},bytes,0n,p}) : W.Slot} & A.Truth(R.exact(S.count(bytes),0n))

def AllBound(others: List<&2,Name>, +images: W.Locals, x: Name) -> Type:
  match others:
    case Nil{}: Bound(images,x)
    case y <> rest: Bound(images,x) & AllBound(rest,images,y)

def ArmsBound(+images: W.Locals, arms: List<&2,Arm>) -> Type:
  match arms:
    case Nil{}: Unit
    case Arm{v,x,others} <> rest: AllBound(others,images,x) & ArmsBound(images,rest)

type Entry is Data:
  Entry{owner: R.Owner, address: Nat, text: List<&2,Nat>, images: W.Locals, fields: W.Slot}

def owner(e: Entry) -> R.Owner:
  match e:
    case Entry{o,p,text,images,fields}: o

def args(e: Entry) -> C.Args:
  match e:
    case Entry{o,p,text,images,fields}: C.Inputs{text,Nil{},p,0n}

def text(e: Entry) -> List<&2,Nat>:
  match e:
    case Entry{o,p,text,images,fields}: text

def images(e: Entry) -> W.Locals:
  match e:
    case Entry{o,p,text,images,fields}: images

def fields(e: Entry) -> W.Slot:
  match e:
    case Entry{o,p,text,images,fields}: fields

def Frame(+e: Entry, ls: W.Locals) -> Type:
  R.Frame(owner(e),args(e),images(e),ls)

def begin(+e: Entry, code: W.Code, ls: W.Locals, m: Nat) -> W.Flow:
  W.exec(code,R.run(ls,fields(e)),m)

def Suffix(+e: Entry, b: Bool, tail: W.Code, m: Nat, f: W.Flow) -> Type:
  R.Suffix(owner(e),args(e),images(e),fields(e),b,tail,m,f)

def compared(+w: R.Width, +n: Nat, +x: Name, +e: Entry, +tail: W.Code, +ls: W.Locals, +m: Nat,
             bound: Bound(images(e),x), frame: Frame(e,ls)) ->
  Suffix(e,equal(text(e),x),tail,m,begin(e,compare(w,n,x,tail),ls,m)):
  match x e:
    case Name{+z,+q,+bytes} Entry{+o,+p,+text,+images,+fields}:
      (read,size) = bound
      R.execute(site(w,n),o,C.Inputs{text,bytes,p,q},images,fields,ls,z,tail,m,read,size,frame)

# The result of the block around several names.
def Group(+e: Entry, b: Bool, f: W.Flow) -> Type:
  match b:
    case True{}: &ls: W.Locals -> {P.path(f) == R.run(ls,fields(e)) : W.Flow} & Frame(e,ls)
    case False{}: &ls: W.Locals -> {P.path(f) == W.Jump{0n,ls,R.state(fields(e))} : W.Flow} & Frame(e,ls)

def grouped(+e: Entry, +b: Bool, +f: W.Flow, +ls: W.Locals, +m: Nat,
            eq: {P.path(f) == P.path(W.exec(last(1n),R.flag(b,ls,fields(e)),m)) : W.Flow}, frame: Frame(e,ls)) ->
  Group(e,b,W.leave(f)):
  match b:
    case True{}: (ls,P.leave(f,R.run(ls,fields(e)),eq),frame)
    case False{}: (ls,P.leave(f,W.Jump{1n,ls,R.state(fields(e))},eq),frame)

def settle_last(+e: Entry, +b: Bool, +f: W.Flow, +m: Nat, proof: Suffix(e,b,last(1n),m,f)) ->
  Group(e,b,W.leave(f)):
  (+ls,eq,frame) = proof
  grouped(e,b,f,ls,m,eq,frame)

def hit(+e: Entry, +rest: W.Code, +f: W.Flow, +ls: W.Locals, +m: Nat,
        eq: {P.path(f) == P.path(W.exec(W.Step{W.BrIf{0n},rest},R.flag(True{},ls,fields(e)),m)) : W.Flow}) ->
  {P.path(W.leave(f)) == R.run(ls,fields(e)) : W.Flow}:
  +exit : W.Flow = W.Jump{0n,ls,R.state(fields(e))}
  +split : W.Flow = W.Fork{True{},exit,R.run(ls,fields(e))}
  P.leave(f,exit,Equal.trans(W.Flow,P.path(f),P.path(W.exec(rest,split,m)),exit,eq,
    %R.jump(rest,0n,ls,R.state(fields(e)),m) : {P.path(W.exec(rest,split,m)) == P.path(_) : W.Flow}
    P.exec(rest,split,m,exit,{==})))

def same_exit(+f: W.Flow, +g: W.Flow, eq: {P.path(f) == P.path(g) : W.Flow}) ->
  {P.path(W.leave(f)) == P.path(W.leave(g)) : W.Flow}:
  Equal.trans(W.Flow,P.path(W.leave(f)),P.path(W.leave(P.path(f))),P.path(W.leave(g)),P.leaving(f),
    %Equal.sym(W.Flow,P.path(f),P.path(g),eq) : {P.path(W.leave(_)) == P.path(W.leave(g)) : W.Flow}
    Equal.sym(W.Flow,P.path(W.leave(g)),P.path(W.leave(P.path(g))),P.leaving(g)))

def transfer(+e: Entry, +b: Bool, +f: W.Flow, +g: W.Flow, eq: {P.path(f) == P.path(g) : W.Flow},
             proof: Group(e,b,W.leave(g))) -> Group(e,b,W.leave(f)):
  match b:
    case True{}:
      (+ls,done,frame) = proof
      (ls,Equal.trans(W.Flow,P.path(W.leave(f)),P.path(W.leave(g)),R.run(ls,fields(e)),same_exit(f,g,eq),done),frame)
    case False{}:
      (+ls,done,frame) = proof
      (ls,Equal.trans(W.Flow,P.path(W.leave(f)),P.path(W.leave(g)),W.Jump{0n,ls,R.state(fields(e))},same_exit(f,g,eq),done),frame)

def missed(+e: Entry, +rest: W.Code, +f: W.Flow, +ls: W.Locals, +m: Nat,
           eq: {P.path(f) == P.path(W.exec(W.Step{W.BrIf{0n},rest},R.flag(False{},ls,fields(e)),m)) : W.Flow}) ->
  {P.path(f) == P.path(begin(e,rest,ls,m)) : W.Flow}:
  +start = R.run(ls,fields(e))
  +split : W.Flow = W.Fork{False{},W.Jump{0n,ls,R.state(fields(e))},start}
  Equal.trans(W.Flow,P.path(f),P.path(W.exec(rest,split,m)),P.path(begin(e,rest,ls,m)),eq,
    P.exec(rest,split,m,start,{==}))

def either(+e: Entry, +a: Bool, +b: Bool, +rest: W.Code, +f: W.Flow, +ls: W.Locals, +m: Nat,
           eq: {P.path(f) == P.path(W.exec(W.Step{W.BrIf{0n},rest},R.flag(a,ls,fields(e)),m)) : W.Flow},
           frame: Frame(e,ls), later: Frame(e,ls) -> Group(e,b,W.leave(begin(e,rest,ls,m)))) ->
  Group(e,Bool.or(a,b),W.leave(f)):
  match a:
    case True{}: (ls,hit(e,rest,f,ls,m,eq),frame)
    case False{}: transfer(e,b,f,begin(e,rest,ls,m),missed(e,rest,f,ls,m,eq),later(frame))

def settle_first(+e: Entry, +a: Bool, +b: Bool, +rest: W.Code, +f: W.Flow, +m: Nat,
                 proof: Suffix(e,a,W.Step{W.BrIf{0n},rest},m,f),
                 later: @+ls: W.Locals -> Frame(e,ls) -> Group(e,b,W.leave(begin(e,rest,ls,m)))) ->
  Group(e,Bool.or(a,b),W.leave(f)):
  (+ls,eq,frame) = proof
  either(e,a,b,rest,f,ls,m,eq,frame,later(ls))

def chain_step(+w: R.Width, +n: Nat, +x: Name, +y: Name, +rest: List<&2,Name>, +e: Entry, +ls: W.Locals, +m: Nat,
               bound: Bound(images(e),x) & AllBound(rest,images(e),y), frame: Frame(e,ls),
               later: AllBound(rest,images(e),y) -> @+at: W.Locals -> Frame(e,at) ->
                 Group(e,member(rest,text(e),y),W.leave(begin(e,names(rest,w,1n+n,y),at,m)))) ->
  Group(e,member(y <> rest,text(e),x),W.leave(begin(e,names(y <> rest,w,n,x),ls,m))):
  (here,there) = bound
  +tail = names(rest,w,1n+n,y)
  settle_first(e,equal(text(e),x),member(rest,text(e),y),tail,begin(e,names(y <> rest,w,n,x),ls,m),m,
    compared(w,n,x,e,W.Step{W.BrIf{0n},tail},ls,m,here,frame),later(there))

def group(others: List<&2,Name>, +w: R.Width, +n: Nat, +x: Name, +e: Entry, +ls: W.Locals, +m: Nat,
          bound: AllBound(others,images(e),x), frame: Frame(e,ls)) ->
  Group(e,member(others,text(e),x),W.leave(begin(e,names(others,w,n,x),ls,m))):
  match others:
    case Nil{}:
      settle_last(e,equal(text(e),x),begin(e,names(Nil{},w,n,x),ls,m),m,compared(w,n,x,e,last(1n),ls,m,bound,frame))
    case +y <> +rest:
      chain_step(w,n,x,y,rest,e,ls,m,bound,frame,
        there => +at => ok => group(rest,w,1n+n,y,e,at,m,there,ok))

def Arm_result(+e: Entry, out: W.Slot, b: Bool, f: W.Flow) -> Type:
  R.Arm(owner(e),args(e),images(e),fields(e),out,b,f)

def Stores(+e: Entry, +body: W.Code, +out: W.Slot, +m: Nat) -> Type:
  R.Store(owner(e),args(e),images(e),fields(e),body,out,m)

def after_group(+e: Entry, +b: Bool, +f: W.Flow, +body: W.Code, +out: W.Slot, +m: Nat,
                store: Stores(e,body,out,m), proof: Group(e,b,f)) ->
  Arm_result(e,out,b,W.leave(W.exec(body,f,m))):
  match b:
    case True{}:
      (+ls,eq,frame) = proof
      R.follow(W.exec(body,f,m),begin(e,body,ls,m),out,P.exec(body,f,m,R.run(ls,fields(e)),eq),store(ls,frame))
    case False{}:
      (+ls,eq,frame) = proof
      +exit : W.Flow = W.Jump{0n,ls,R.state(fields(e))}
      (ls,P.leave(W.exec(body,f,m),exit,
        %R.jump(body,0n,ls,R.state(fields(e)),m) : {P.path(W.exec(body,f,m)) == P.path(_) : W.Flow}
        P.exec(body,f,m,exit,eq)),frame)

def alone(+w: R.Width, +n: Nat, +x: Name, +e: Entry, +body: W.Code, +out: W.Slot, +ls: W.Locals, +m: Nat,
          store: Stores(e,body,out,m), bound: Bound(images(e),x), frame: Frame(e,ls)) ->
  Arm_result(e,out,equal(text(e),x),W.leave(begin(e,compare(w,n,x,R.unless(body)),ls,m))):
  +tail = R.unless(body)
  R.settle(owner(e),args(e),images(e),fields(e),out,body,m,equal(text(e),x),begin(e,compare(w,n,x,tail),ls,m),
    store,compared(w,n,x,e,tail,ls,m,bound,frame))

def tested(+others: List<&2,Name>, +w: R.Width, +n: Nat, +x: Name, +e: Entry, +body: W.Code, +out: W.Slot,
           +ls: W.Locals, +m: Nat, store: Stores(e,body,out,m), bound: AllBound(others,images(e),x), frame: Frame(e,ls)) ->
  Arm_result(e,out,member(others,text(e),x),W.leave(begin(e,test(w,n,x,others,body),ls,m))):
  match others:
    case Nil{}: alone(w,n,x,e,body,out,ls,m,store,bound,frame)
    case +y <> +rest:
      after_group(e,member(y <> rest,text(e),x),W.leave(begin(e,names(y <> rest,w,n,x),ls,m)),body,out,m,store,
        group(y <> rest,w,n,x,e,ls,m,bound,frame))

def entry(+k: Shape, +o: R.Owner, +p: Nat, +text: List<&2,Nat>, +images: W.Locals, +old: Nat, +rest: W.Slot) -> Entry:
  Entry{o,p,text,images,number(k,old,rest)}

def writes(+more: Nat, +key: Nat, +old: Nat, +value: Nat, +rest: W.Slot, +ls: W.Locals) ->
  {W.write_current(R.field_at(more),W.Long{value},True{},ls,W.EmptyStack{},
    R.state(W.Entry{R.field_at(more),key,W.Long{old},rest})) == R.run(ls,W.Entry{R.field_at(more),key,W.Long{value},rest}) : W.Flow}:
  +at = R.field_at(more)
  +new : W.Slot = W.Entry{at,key,W.Long{value},rest}
  %Equal.sym(Bool,Nat.is_eq(at,at),True{},Q.reflexive(at)) :
    {W.stored(Bool.pick(W.Slot,_,new,
       W.keep_field(at,key,W.Long{old},W.overwrite(rest,at,W.Long{value},True{}))),W.Saved{},ls,W.EmptyStack{}) == R.run(ls,new) : W.Flow}
  {==}

def stores(+k: Shape, +o: R.Owner, +p: Nat, +text: List<&2,Nat>, +images: W.Locals, +old: Nat, +rest: W.Slot,
           +value: Nat, +m: Nat) ->
  Stores(entry(k,o,p,text,images,old,rest),store(k,value),number(k,value,rest),m):
  match k:
    case Shape{+w,+size,+more,+key}:
      +ls => frame =>
        R.store(w,o,C.Inputs{text,Nil{},p,0n},images,size,more,value,ls,W.Entry{R.field_at(more),key,W.Long{old},rest},
          W.Entry{R.field_at(more),key,W.Long{value},rest},m,+at => writes(more,key,old,value,rest,at),frame)

def selected(+k: Shape, +b: Bool, +v: Nat, +choice: Maybe<&2,Nat>, +rest: W.Slot, +other: W.Slot, +f: W.Flow,
             proof: R.Ends(f,Bool.pick(W.Slot,b,number(k,v,rest),outcome(k,choice,rest,other)))) ->
  R.Ends(f,outcome(k,Bool.pick(Maybe<&2,Nat>,b,Some{v},choice),rest,other)):
  match b:
    case True{}: proof
    case False{}: proof

def Fails(+e: Entry, +error: W.Code, +other: W.Slot, +m: Nat) -> Type:
  @+ls: W.Locals -> Frame(e,ls) -> R.Ends(W.leave(begin(e,error,ls,m)),other)

def followed(+rest: List<&2,Arm>, +code: W.Code, +e: Entry, +ls: W.Locals, +out: W.Slot, +m: Nat,
             proof: R.Ends(W.leave(begin(e,code,ls,m)),out)) ->
  R.Ends(W.leave(begin(e,follow(rest,code),ls,m)),out):
  match rest:
    case Nil{}: proof
    case x <> more: R.nested(code,ls,fields(e),out,m,proof)

def advance(+k: Shape, +e: Entry, +old: Nat, +rest: W.Slot, +other: W.Slot, +n: Nat, +ls: W.Locals, +m: Nat,
            +v: Nat, +x: Name, +others: List<&2,Name>, +more: List<&2,Arm>, +error: W.Code,
            saves: Stores(e,store(k,v),number(k,v,rest),m),
            bound: AllBound(others,images(e),x) & ArmsBound(images(e),more), frame: Frame(e,ls),
            later: ArmsBound(images(e),more) -> @+at: W.Locals -> Frame(e,at) ->
              R.Ends(W.leave(begin(e,chain(more,k,total(others,n),error),at,m)),outcome(k,choose(more,text(e)),rest,other))) ->
  R.Ends(W.leave(begin(e,chain(Arm{v,x,others} <> more,k,n,error),ls,m)),
    outcome(k,choose(Arm{v,x,others} <> more,text(e)),rest,other)):
  (here,there) = bound
  +b = member(others,text(e),x)
  +tail = chain(more,k,total(others,n),error)
  +body = test(width(k),n,x,others,store(k,v))
  +next = outcome(k,choose(more,text(e)),rest,other)
  selected(k,b,v,choose(more,text(e)),rest,other,W.leave(begin(e,W.Block{body,follow(more,tail)},ls,m)),
    R.ladder(owner(e),args(e),images(e),fields(e),number(k,v,rest),next,follow(more,tail),m,b,
      W.leave(begin(e,body,ls,m)),tested(others,width(k),n,x,e,store(k,v),number(k,v,rest),ls,m,saves,here,frame),
      +at => ok => followed(more,tail,e,at,next,m,later(there,at,ok))))

def execute(arms: List<&2,Arm>, +k: Shape, +n: Nat, +error: W.Code, +o: R.Owner, +p: Nat, +text: List<&2,Nat>,
            +images: W.Locals, +old: Nat, +rest: W.Slot, +other: W.Slot, +ls: W.Locals, +m: Nat,
            fails: Fails(entry(k,o,p,text,images,old,rest),error,other,m),
            bound: ArmsBound(images,arms), frame: Frame(entry(k,o,p,text,images,old,rest),ls)) ->
  R.Ends(W.leave(begin(entry(k,o,p,text,images,old,rest),chain(arms,k,n,error),ls,m)),
    outcome(k,choose(arms,text),rest,other)):
  match arms:
    case Nil{}: fails(ls,frame)
    case Arm{+v,+x,+others} <> +more:
      advance(k,entry(k,o,p,text,images,old,rest),old,rest,other,n,ls,m,v,x,others,more,error,
        stores(k,o,p,text,images,old,rest,v,m),bound,frame,
        there => +at => ok => execute(more,k,total(others,n),error,o,p,text,images,old,rest,other,at,m,fails,there,ok))
