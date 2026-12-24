import Base
import ./Target.bend as T
import ./Wasm.bend as W

# The optimized search in the words of its few recurring pieces: read a
# table header, test an index, form the address of a row and load one cell.
# Each piece ends in the code that follows it. The local that keeps the
# header differs from place to place.
type Spot is Data:
  Four{}
  Seven{}
  Eight{}
  Nine{}
  Ten{}

def at(s: Spot) -> Nat:
  match s:
    case Four{}: 4n
    case Seven{}: 7n
    case Eight{}: 8n
    case Nine{}: 9n
    case Ten{}: 10n

type Table is Data:
  Nodes{}
  Types{}

def get(x: Nat,t: W.Code) -> W.Code:
  W.Step{W.Get{x},t}

def set(x: Nat,t: W.Code) -> W.Code:
  W.Step{W.Set{x},t}

def tee(x: Nat,t: W.Code) -> W.Code:
  W.Step{W.Tee{x},t}

def small(x: Nat,t: W.Code) -> W.Code:
  W.Step{W.Small32{x},t}

def number(n: Nat,t: W.Code) -> W.Code:
  W.Step{W.Const64{n},t}

# Every address passes the same small function, which returns its first
# operand.
def checked(t: W.Code) -> W.Code:
  W.Call{W.Groups{125n,23n},2n,T.callee3069(),t}

def offset(b: Table) -> Nat:
  match b:
    case Nodes{}: 16n
    case Types{}: 20n

def table(b: Table,s: Spot,line: W.Immediate,t: W.Code) -> W.Code:
  +x = at(s)
  get(0n,W.Step{W.Large32{W.Groups{118n,2n}},checked(small(offset(b),W.Step{W.Add32{},small(4n,checked(small(4n,checked(W.Step{W.Load32{0n},small(24n,checked(tee(x,
    W.Step{W.Load32{20n},W.Step{W.Eqz32{},W.If64{get(x,W.Step{W.Load64{},W.End{}}),get(x,W.Step{W.Large32{line},W.Step{W.DeadCall{W.Groups{127n,23n}},W.End{}}}),
    t}}})))}))))}))})

def bound(x: Nat,line: W.Immediate,t: W.Code) -> W.Code:
  get(x,W.Step{W.Count64{},W.Step{W.Shr64{},W.Step{W.Ge64{},W.IfVoid{W.Step{W.Large32{line},W.Step{W.Abort{W.Groups{4n,24n}},W.End{}}},t}}}})

def scale(b: Table,t: W.Code) -> W.Code:
  match b:
    case Nodes{}: small(6n,W.Step{W.Shl32{},t})
    case Types{}: small(180n,W.Step{W.Mul32{},t})

def row(b: Table,x: Nat,k: Nat,t: W.Code) -> W.Code:
  get(x,W.Step{W.Wrap64{},get(k,W.Step{W.Wrap64{},scale(b,W.Step{W.Add32{},t})})})

# The key is on the stack for the test and in local k for the address.
def index(b: Table,+x: Nat,k: Nat,line: W.Immediate,t: W.Code) -> W.Code:
  bound(x,line,row(b,x,k,t))

def width(b: Table) -> Nat:
  match b:
    case Nodes{}: 64n
    case Types{}: 180n

def skip(off: Nat,t: W.Code) -> W.Code:
  match off:
    case 0n: t
    case 1n+n: small(1n+n,W.Step{W.Add32{},t})

def word(b: Table,off: Nat,t: W.Code) -> W.Code:
  small(width(b),checked(skip(off,small(8n,checked(small(8n,checked(W.Step{W.Load64{},t})))))))

def half(b: Table,off: Nat,t: W.Code) -> W.Code:
  small(width(b),checked(skip(off,small(4n,checked(small(4n,checked(W.Step{W.Load32{0n},t})))))))

def widen(t: W.Code) -> W.Code:
  W.Step{W.ExtendS32{},t}

# A signed link in local c becomes the key of its row.
def linked(b: Table,x: Nat,+k: Nat,c: Nat,line: W.Immediate,t: W.Code) -> W.Code:
  get(c,widen(tee(k,index(b,x,k,line,t))))

def out(d: Nat) -> W.Code:
  W.Step{W.Br{d},W.End{}}

def unless(t: W.Code) -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{0n},t}}

def ask(i: W.Immediate,body: W.Code,t: W.Code) -> W.Code:
  W.Call{i,2n,body,t}

def add(t: W.Code) -> W.Code:
  W.Step{W.Add64{},t}

def keep() -> W.Code:
  add(set(3n,W.End{}))

# The links of a root, a record and an enum are tested as 32-bit words.
def ended(t: W.Code) -> W.Code:
  get(8n,W.Step{W.False32{},W.Step{W.LtS32{},W.Step{W.BrIf{1n},t}}})

def flagged(t: W.Code) -> W.Code:
  W.Step{W.Power64{19n},W.Step{W.And64{},number(0n,t)}}

# One field of a root: the helper gives its size in the frame.
def asks(help: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{61n,2n}
  get(3n,get(0n,table(Nodes{},Nine{},line,set(4n,linked(Nodes{},4n,5n,8n,line,half(Nodes{},48n,widen(ask(T.cc_root_component_size_index(),help,keep()))))))))

def owned(help: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{61n,2n}
  table(Nodes{},Nine{},line,set(4n,linked(Nodes{},4n,5n,8n,line,word(Nodes{},8n,flagged(W.Step{W.Eq64{},unless(asks(help))})))))

def after_owned(t: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{61n,2n}
  table(Nodes{},Nine{},line,set(4n,linked(Nodes{},4n,5n,8n,line,half(Nodes{},32n,set(8n,t)))))

def owner_turn(help: W.Code,t: W.Code) -> W.Code:
  ended(W.Block{owned(help),after_owned(t)})

# One field of a record trades its size for its frame.
def minus() -> W.Code:
  +line : W.Immediate = W.Groups{68n,2n}
  table(Types{},Ten{},line,set(4n,get(9n,half(Nodes{},48n,widen(tee(5n,index(Types{},4n,5n,line,word(Types{},56n,W.Step{W.Sub64{},keep()}))))))))

def trades(child: W.Code) -> W.Code:
  get(3n,get(0n,get(9n,half(Nodes{},48n,widen(ask(T.cc_frame_size_index(),child,minus()))))))

def traded(child: W.Code) -> W.Code:
  get(9n,word(Nodes{},8n,flagged(W.Step{W.Ne64{},W.Step{W.BrIf{0n},trades(child)}})))

def after_traded(t: W.Code) -> W.Code:
  get(9n,half(Nodes{},32n,set(8n,t)))

def record_field(child: W.Code,t: W.Code) -> W.Code:
  W.Block{traded(child),after_traded(t)}

def record_turn(child: W.Code,t: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{67n,2n}
  ended(table(Nodes{},Nine{},line,set(4n,linked(Nodes{},4n,5n,8n,line,set(9n,record_field(child,t))))))

# One item of a tuple. Its type is read up to three times.
def typed(off: Nat,t: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{75n,2n}
  table(Types{},Nine{},line,set(5n,linked(Types{},5n,6n,8n,line,word(Types{},off,t))))

def stored() -> W.Code:
  typed(80n,number(0n,W.Step{W.Ne64{},W.End{}}))

def no() -> W.Code:
  W.Step{W.False32{},W.End{}}

def yes() -> W.Code:
  W.Step{W.True32{},W.End{}}

def integer() -> W.Code:
  typed(0n,number(3n,W.Step{W.Eq64{},W.If32{stored(),no(),W.End{}}}))

def eight() -> W.Code:
  unless(get(3n,number(8n,add(set(3n,out(1n))))))

def pointed() -> W.Code:
  typed(0n,number(7n,W.Step{W.Eq64{},W.If32{yes(),integer(),eight()}}))

def summed(child: W.Code) -> W.Code:
  get(3n,get(0n,get(8n,widen(ask(T.cc_frame_size_index(),child,keep())))))

def after_item(t: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{76n,2n}
  table(Nodes{},Eight{},line,set(5n,get(4n,index(Nodes{},5n,4n,line,half(Nodes{},32n,widen(set(4n,t)))))))

def item_field(child: W.Code,t: W.Code) -> W.Code:
  W.Block{W.Block{pointed(),summed(child)},after_item(t)}

def item_turn(child: W.Code,t: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{74n,2n}
  get(4n,number(0n,W.Step{W.LtS64{},W.Step{W.BrIf{1n},table(Nodes{},Eight{},line,set(5n,get(4n,index(Nodes{},5n,4n,line,half(Nodes{},48n,set(8n,
    item_field(child,t)))))))}}))

# One variant of an enum.
def larger() -> W.Code:
  get(5n,get(4n,W.Step{W.LeS64{},W.Step{W.BrIf{0n},get(5n,set(4n,W.End{}))}}))

def after_variant(t: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{82n,2n}
  table(Nodes{},Nine{},line,set(5n,linked(Nodes{},5n,6n,8n,line,half(Nodes{},32n,set(8n,t)))))

def variant_field(t: W.Code) -> W.Code:
  W.Block{larger(),after_variant(t)}

def variant_turn(child: W.Code,t: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{81n,2n}
  ended(get(0n,table(Nodes{},Nine{},line,set(5n,linked(Nodes{},5n,6n,8n,line,half(Nodes{},48n,widen(ask(T.cc_frame_size_index(),child,
    set(5n,variant_field(t))))))))))

# Three loops start at the first node of the declaration in local 7.
def first(x: Nat,k: Nat,line: W.Immediate,t: W.Code) -> W.Code:
  +x = x
  +k = k
  +line = line
  table(Nodes{},Eight{},line,set(x,get(7n,word(Types{},24n,tee(k,index(Nodes{},x,k,line,half(Nodes{},24n,set(8n,t))))))))

def looped(loop: W.Code,t: W.Code) -> W.Code:
  W.Block{loop,t}

# A loop of the optimized program, and what the linker makes of it.
def cycle(turn: W.Code) -> W.Code:
  W.Loop{turn,W.End{}}

def unwound(turns: W.Code) -> W.Code:
  W.Block{turns,W.End{}}

def back() -> W.Code:
  out(0n)

def onward(next: W.Code) -> W.Code:
  W.Loop{W.End{},next}

def tested(i: W.Immediate,body: W.Code,t: W.Code) -> W.Code:
  get(0n,get(1n,ask(i,body,unless(t))))

def owner(loop: W.Code) -> W.Code:
  tested(T.root_struct_type_index(),T.root_struct_type_body(),first(4n,5n,W.Groups{60n,2n},looped(loop,out(1n))))

def ending(tail: W.Code,child: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{63n,2n}
  tested(T.cc_relative_tail_struct_index(),tail,number(8n,get(0n,table(Nodes{},Eight{},line,set(4n,get(7n,word(Types{},128n,tee(5n,index(Nodes{},4n,5n,line,
    half(Nodes{},48n,widen(ask(T.cc_frame_size_index(),child,add(set(3n,out(1n)))))))))))))))

def kind(n: Nat,t: W.Code) -> W.Code:
  get(7n,word(Types{},0n,number(n,W.Step{W.Ne64{},W.Step{W.BrIf{0n},t}})))

def declared(t: W.Code) -> W.Code:
  get(7n,word(Types{},24n,number(0n,W.Step{W.LtS64{},W.Step{W.BrIf{0n},t}})))

def sized(t: W.Code) -> W.Code:
  get(7n,word(Types{},56n,set(3n,t)))

def record(loop: W.Code) -> W.Code:
  kind(8n,declared(sized(first(4n,5n,W.Groups{65n,2n},looped(loop,out(1n))))))

def tuple(loop: W.Code) -> W.Code:
  kind(13n,get(7n,word(Types{},32n,set(4n,looped(loop,out(1n))))))

def region(code: W.Code) -> W.Code:
  get(0n,get(1n,ask(T.cc_region_width_index(),code,number(0n,W.Step{W.LeS64{},W.Step{W.BrIf{0n},get(3n,number(8n,keep()))}}))))

def payload(code: W.Code) -> W.Code:
  get(7n,word(Types{},88n,get(4n,add(set(3n,W.Block{region(code),out(1n)})))))

def enum(loop: W.Code,code: W.Code) -> W.Code:
  kind(9n,declared(number(0n,set(4n,first(5n,6n,W.Groups{79n,2n},looped(loop,payload(code)))))))

# Everything the search runs besides its own steps: the nested searches,
# the search below, the helper around it and the four loops.
type Parts is Data:
  Parts{image: W.Code,self: W.Code,tail: W.Code,region: W.Code,child: W.Code,
        owners: W.Code,records: W.Code,items: W.Code,variants: W.Code}

def others(d: W.Code,r: W.Code) -> W.Code:
  W.Block{W.Block{enum(d,r),sized(W.End{})},W.End{}}

def aggregate(b: W.Code,c: W.Code,d: W.Code,r: W.Code) -> W.Code:
  W.Block{W.Block{record(b),W.Block{W.Block{tuple(c),others(d,r)},W.End{}}},W.End{}}

def relative(t: W.Code,x: W.Code,b: W.Code,c: W.Code,d: W.Code,r: W.Code) -> W.Code:
  W.Block{W.Block{ending(t,x),aggregate(b,c,d,r)},W.End{}}

def addressed(t: W.Code) -> W.Code:
  +line : W.Immediate = W.Groups{56n,2n}
  table(Types{},Seven{},line,set(4n,get(1n,index(Types{},4n,1n,line,set(7n,t)))))

def after_self(p: Parts) -> W.Code:
  match p:
    case Parts{_,_,t,r,x,a,b,c,d}: addressed(W.Block{W.Block{owner(a),relative(t,x,b,c,d,r)},W.End{}})

def fixed(n: W.Instr) -> W.Code:
  W.Step{n,set(3n,out(1n))}

def image(p: Parts) -> W.Code:
  match p:
    case Parts{q,_,_,_,_,_,_,_,_}: tested(T.cc_image_type_index(),q,fixed(W.Const64{24n}))

def self(p: Parts) -> W.Code:
  match p:
    case Parts{_,s,_,_,_,_,_,_,_}: tested(T.cc_self_run_index(),s,fixed(W.Count64{}))

def search(+p: Parts) -> W.Code:
  W.Block{image(p),W.Block{W.Block{self(p),after_self(p)},W.End{}}}

# The helper answers for an encoded integer and else asks the search.
def field(off: Nat,n: Nat) -> W.Code:
  +line : W.Immediate = W.Groups{99n,2n}
  table(Types{},Four{},line,set(3n,get(1n,index(Types{},3n,1n,line,word(Types{},off,number(n,W.Step{W.Eq64{},W.End{}}))))))

def component() -> W.Code:
  get(1n,number(0n,W.Step{W.GeS64{},W.If32{field(0n,3n),no(),W.If32{field(80n,1n),no(),unless(number(10n,set(2n,out(1n))))}}}))

def helper(child: W.Code) -> W.Code:
  W.Block{W.Block{component(),get(0n,get(1n,ask(T.cc_frame_size_index(),child,set(2n,out(0n)))))},get(2n,W.End{})}
