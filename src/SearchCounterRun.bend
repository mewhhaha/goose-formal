import Base
import ./CountedMachine.bend as Y
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./FixedMachine.bend as M
import ./SearchCounter.bend as Q
import ./SelectedFlow.bend as Path
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The compiled writes after a search, one append at a time.
def columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}

def cells(+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Cell{0n,W.Header{header,W.Packed{data,S.count(xs),xs}},W.Cell{25n,W.Long{n},
    W.Cell{106n,W.Header{rows,W.Rows{first,24n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}},t}},W.Unknown{}}}}

def receiver(+record: Nat,+cs: W.Slot) -> W.Slot:
  W.Record{record,0n,cs}

def args(+r: W.Slot,+x: Nat,+statics: W.Locals) -> W.Locals:
  W.SetAt{1n,W.Long{x},W.SetAt{0n,r,statics}}

def cut(c: W.Searched) -> W.Code:
  match c:
    case W.Searched{search,found,frame,writes}: search
    case _: W.End{}

def writes(c: W.Searched) -> W.Code:
  match c:
    case W.Searched{search,found,frame,writes}: writes
    case _: W.End{}

def statics(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat) -> W.Locals:
  W.ImageAt{8n,87n,5n,e,Q.front(),W.ImageAt{68n,69n,5n,d,Q.address(),W.ImageAt{66n,68n,5n,c,Q.equals(),
    W.ImageAt{110n,63n,5n,b,Q.value(),W.ImageAt{90n,63n,5n,a,Q.closing(),W.BaseLocals{}}}}}}

# The two ends of the writes: a declared reference, or nothing at all.
def calls(+n: Nat,+x: Nat,+header: Nat) -> F.Calls:
  F.Pending{x,header,S.concat(Q.equals(),S.concat(Q.address(),Q.value())),F.Pending{n,header,Q.front(),F.NoneLeft{}}}

def lent(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>) -> W.Slot:
  receiver(record,W.Cell{0n,W.Output{header,Nil{},151n,W.Unknown{}},W.Cell{25n,W.Long{n},
    W.Cell{106n,W.Header{rows,W.Rows{first,24n,columns(),t}},W.Unknown{}}}})

def ending(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> W.Counted:
  W.Counted{S.word(n),lent(record,header,rows,first,S.sum(64n,n,1n),t),
    W.Ended{F.slots(T.writer0(),calls(n,x,header)),P.result(Nil{},Q.closing())}}

def leaving(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+y: Nat) -> W.Counted:
  W.Counted{S.word(y),lent(record,header,rows,first,n,t),W.Ended{W.Unknown{},P.result(Nil{},Nil{})}}

def inside(c: W.Code) -> W.Code:
  match c:
    case W.Block{b,_}: b
    case _: W.End{}

def beyond(c: W.Code) -> W.Code:
  match c:
    case W.Block{_,b}: b
    case _: W.End{}

def body() -> W.Code:
  inside(writes(W.search_parts(T.code())))

def room() -> Nat:
  W.reservation(writes(W.search_parts(T.code())))

# The state of the machine between two appends. The locals below the
# first one stay as the search left them.
def state(+zs: List<&2,Nat>,+k: Nat,+cap: Nat,+calls: W.Slot) -> W.State:
  W.Writing{W.Saved{},Nil{},zs,k,k,cap,W.Area{0n,W.BaseLocals{},calls}}

def none(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Locals:
  W.SetAt{3n,w,W.SetAt{8n,W.Frame{0n},W.SetAt{0n,lent(record,header,rows,first,n,t),
    args(receiver(record,cells(header,data,rows,first,n,xs,t)),x,statics(a,b,c,d,e))}}}

# After the inner writer has printed "GRef g_v", the number and "=".
def locals1(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Locals:
  W.SetAt{3n,W.Long{n},W.SetAt{0n,lent(record,header,rows,first,S.sum(64n,n,1n),t),
    W.SetAt{3n,w,W.SetAt{8n,W.Frame{0n},W.SetAt{0n,W.Unknown{},W.SetAt{1n,W.Long{x},W.SetAt{0n,W.Unknown{},statics(a,b,c,d,e)}}}}}}}

# After "g_ref(&", which joins the "=" in one text.
def locals2(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Locals:
  W.SetAt{14n,W.Frontier{8n,78n},W.SetAt{13n,W.Frontier{1n,78n},W.SetAt{12n,W.Pool{},W.SetAt{5n,W.Long{7n},
    W.SetAt{11n,W.Used{8n,78n},W.SetAt{5n,W.Used64{8n,78n},W.SetAt{10n,W.Offset{7n},W.SetAt{9n,W.Output{header,Nil{},151n,W.Unknown{}},
      W.SetAt{4n,W.Packed{d,7n,Q.address()},W.SetAt{9n,W.Output{header,Nil{},151n,W.Unknown{}},
        locals1(record,header,rows,first,n,t,x,a,b,c,d,e,w)}}}}}}}}}}

def joined() -> List<&2,Nat>:
  S.concat(Q.equals(),Q.address())

def one(+n: Nat,+header: Nat) -> F.Calls:
  F.Pending{n,header,Q.front(),F.NoneLeft{}}

# After "g_v" and the printed value. This call has cleared the locals that
# hold positions in the buffer.
def locals3(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Locals:
  W.SetAt{15n,W.Unknown{},W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{6n,W.Long{3n},W.SetAt{12n,W.Unknown{},W.SetAt{6n,W.Unknown{},W.SetAt{11n,W.Unknown{},W.SetAt{10n,W.Output{header,Nil{},151n,W.Unknown{}},W.SetAt{10n,W.Output{header,Nil{},151n,W.Unknown{}},W.SetAt{5n,W.Long{x},W.SetAt{4n,W.Packed{b,3n,Q.value()},W.SetAt{9n,W.Output{header,Nil{},151n,W.Unknown{}},
    W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{12n,W.Unknown{},W.SetAt{5n,W.Long{7n},W.SetAt{11n,W.Unknown{},W.SetAt{5n,W.Unknown{},W.SetAt{10n,W.Unknown{},W.SetAt{9n,W.Output{header,Nil{},151n,W.Unknown{}},W.SetAt{4n,W.Packed{d,7n,Q.address()},W.SetAt{9n,W.Output{header,Nil{},151n,W.Unknown{}},
      locals1(record,header,rows,first,n,t,x,a,b,c,d,e,w)}}}}}}}}}}}}}}}}}}}}}}

# After ");" and the line break.
def locals4(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Locals:
  W.SetAt{14n,W.Frontier{3n,3n},W.SetAt{13n,W.Frontier{0n,3n},W.SetAt{12n,W.Pool{},W.SetAt{5n,W.Long{3n},W.SetAt{11n,W.Used{3n,3n},W.SetAt{5n,W.Used64{3n,3n},W.SetAt{10n,W.Offset{3n},W.SetAt{9n,W.Output{header,Nil{},151n,W.Unknown{}},W.SetAt{4n,W.Packed{a,3n,Q.closing()},W.SetAt{9n,W.Output{header,Nil{},151n,W.Unknown{}},
    locals3(record,header,rows,first,n,t,x,a,b,c,d,e,w)}}}}}}}}}}

# The code before each stage.
def rest0() -> W.Code:
  Y.drop(1n,body())

def rest1() -> W.Code:
  Y.drop(3n,rest0())

def rest2() -> W.Code:
  Y.drop(12n,rest1())

def rest3() -> W.Code:
  Y.drop(14n,rest2())

def rest4() -> W.Code:
  Y.drop(12n,rest3())

def flow1(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Flow:
  W.Run{locals1(record,header,rows,first,n,t,x,a,b,c,d,e,w),W.EmptyStack{},state(Q.equals(),1n,78n,F.slots(T.writer0(),one(n,header)))}

def flow2(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Flow:
  W.Run{locals2(record,header,rows,first,n,t,x,a,b,c,d,e,w),W.EmptyStack{},state(joined(),8n,78n,F.slots(T.writer0(),one(n,header)))}

def flow3(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Flow:
  W.Run{locals3(record,header,rows,first,n,t,x,a,b,c,d,e,w),W.EmptyStack{},state(Nil{},0n,3n,F.slots(T.writer0(),calls(n,x,header)))}

def flow4(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Flow:
  W.Run{locals4(record,header,rows,first,n,t,x,a,b,c,d,e,w),W.EmptyStack{},state(Q.closing(),3n,3n,F.slots(T.writer0(),calls(n,x,header)))}

# The writer jumps out of its block with the number of the new reference.
def last(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> W.Flow:
  W.Jump{0n,W.SetAt{2n,W.Long{n},locals4(record,header,rows,first,n,t,x,a,b,c,d,e,w)},state(Q.closing(),3n,3n,F.slots(T.writer0(),calls(n,x,header)))}

# Each stage runs with only its own instructions.
def stage1(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(3n,rest0()),W.End{}),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Limit{True{},0n}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},m,room())) == flow1(record,header,rows,first,n,t,x,a,b,c,d,e,W.Unknown{}) : W.Flow}:
  {==}

def stage1_hit(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+y: Nat,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(3n,rest0()),W.End{}),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},m,room())) == flow1(record,header,rows,first,n,t,x,a,b,c,d,e,W.Long{y}) : W.Flow}:
  {==}

def stage2(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(12n,rest1()),W.End{}),flow1(record,header,rows,first,n,t,x,a,b,c,d,e,w),m,room())) == flow2(record,header,rows,first,n,t,x,a,b,c,d,e,w) : W.Flow}:
  {==}

def stage3(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(14n,rest2()),W.End{}),flow2(record,header,rows,first,n,t,x,a,b,c,d,e,w),m,room())) == flow3(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w)) : W.Flow}:
  {==}

def stage4(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(12n,rest3()),W.End{}),flow3(record,header,rows,first,n,t,x,a,b,c,d,e,w),m,room())) == flow4(record,header,rows,first,n,t,x,a,b,c,d,e,w) : W.Flow}:
  {==}

def stage5(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot,+m: Nat) ->
  {Path.path(Y.run(rest4(),flow4(record,header,rows,first,n,t,x,a,b,c,d,e,w),m,room())) == last(record,header,rows,first,n,t,x,a,b,c,d,e,w) : W.Flow}:
  {==}

# The stages in order. The code of the later ones stays closed.
def runs(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot,+m: Nat) ->
  {Path.path(Y.run(rest1(),flow1(record,header,rows,first,n,t,x,a,b,c,d,e,w),m,room())) == last(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w)) : W.Flow}:
  Y.advance(Y.take(12n,rest1()),rest2(),rest1(),flow1(record,header,rows,first,n,t,x,a,b,c,d,e,w),flow2(record,header,rows,first,n,t,x,a,b,c,d,e,w),last(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w)),m,room(),
    Y.rejoined(12n,rest1()),stage2(record,header,rows,first,n,t,x,a,b,c,d,e,w,m),
    Y.advance(Y.take(14n,rest2()),rest3(),rest2(),flow2(record,header,rows,first,n,t,x,a,b,c,d,e,w),flow3(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w)),last(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w)),m,room(),
      Y.rejoined(14n,rest2()),stage3(record,header,rows,first,n,t,x,a,b,c,d,e,w,m),
      Y.advance(Y.take(12n,rest3()),rest4(),rest3(),flow3(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w)),flow4(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w)),last(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w)),m,room(),
        Y.rejoined(12n,rest3()),stage4(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w),m),stage5(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(w),m))))

# The whole body ends like the path that it takes.
def observed(f: W.Flow) -> {W.counter_end(Path.path(f)) == W.counter_end(f) : W.Counted}:
  match f:
    case W.Fork{True{},+yes,+no}: observed(yes)
    case W.Fork{False{},+yes,+no}: observed(no)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}
    case W.Trap{}: {==}

def blocked(c: W.Code) -> Bool:
  match c:
    case W.Block{b,e}: True{}
    case _: False{}

def joins(+c: W.Code,ok: {blocked(c) == True{} : Bool}) -> {W.Block{inside(c),beyond(c)} == c : W.Code}:
  match c:
    case W.Block{b,e}: {==}
    case W.End{}:
      %ok : {W.Block{W.End{},W.End{}} == Bool.pick(W.Code,_,W.End{},W.Block{W.End{},W.End{}}) : W.Code}
      {==}
    case W.Step{+a,+b}:
      %ok : {W.Block{W.End{},W.End{}} == Bool.pick(W.Code,_,W.Step{a,b},W.Block{W.End{},W.End{}}) : W.Code}
      {==}
    case W.Loop{+a,+b}:
      %ok : {W.Block{W.End{},W.End{}} == Bool.pick(W.Code,_,W.Loop{a,b},W.Block{W.End{},W.End{}}) : W.Code}
      {==}
    case W.IfVoid{+a,+b}:
      %ok : {W.Block{W.End{},W.End{}} == Bool.pick(W.Code,_,W.IfVoid{a,b},W.Block{W.End{},W.End{}}) : W.Code}
      {==}
    case W.IfElse{+a,+b,+c}:
      %ok : {W.Block{W.End{},W.End{}} == Bool.pick(W.Code,_,W.IfElse{a,b,c},W.Block{W.End{},W.End{}}) : W.Code}
      {==}
    case W.If32{+a,+b,+c}:
      %ok : {W.Block{W.End{},W.End{}} == Bool.pick(W.Code,_,W.If32{a,b,c},W.Block{W.End{},W.End{}}) : W.Code}
      {==}
    case W.If64{+a,+b,+c}:
      %ok : {W.Block{W.End{},W.End{}} == Bool.pick(W.Code,_,W.If64{a,b,c},W.Block{W.End{},W.End{}}) : W.Code}
      {==}
    case W.Call{+a,+b,+c,+d}:
      %ok : {W.Block{W.End{},W.End{}} == Bool.pick(W.Code,_,W.Call{a,b,c,d},W.Block{W.End{},W.End{}}) : W.Code}
      {==}

def release() -> W.Code:
  W.Step{W.Get{8n},W.Step{W.WriteFrame{},W.Step{W.Get{2n},W.End{}}}}

def releases() -> {beyond(writes(W.search_parts(T.code()))) == release() : W.Code}:
  {==}

def frames() -> {room() == W.reservation(writes(W.search_parts(T.code()))) : Nat}:
  {==}

def entry(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) ->
  {W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,w),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})} == W.Run{W.SetAt{3n,w,W.SetAt{8n,W.Frame{0n},W.SetAt{0n,W.field_receiver(W.get(args(receiver(record,cells(header,data,rows,first,n,xs,t)),x,statics(a,b,c,d,e)),0n),151n),args(receiver(record,cells(header,data,rows,first,n,xs,t)),x,statics(a,b,c,d,e))}}},W.EmptyStack{},
    W.Writing{W.Saved{},Nil{},Nil{},0n,0n,150n,W.Area{0n,W.BaseLocals{},W.Unknown{}}}} : W.Flow}:
  {==}

def steady() -> {W.counting(writes(W.search_parts(T.code()))) == True{} : Bool}:
  {==}

def framed() -> {W.Block{body(),release()} == writes(W.search_parts(T.code())) : W.Code}:
  %releases() : {W.Block{body(),_} == writes(W.search_parts(T.code())) : W.Code}
  joins(writes(W.search_parts(T.code())),{==})

def finish(+code: W.Code,+inner: W.Code,+exit: W.Code,+ls: W.Locals,+x: W.Slot,+fl: W.Locals,+fs: W.State,+out: W.Flow,+v: W.Counted,+m: Nat,+budget: Nat,
           steady: {W.counting(code) == True{} : Bool},shape: {W.Block{inner,exit} == code : W.Code},frames: {budget == W.reservation(code) : Nat},
           entry: {W.Run{fl,W.EmptyStack{},fs} == W.Run{W.SetAt{3n,x,W.SetAt{8n,W.Frame{0n},W.SetAt{0n,W.field_receiver(W.get(ls,0n),151n),ls}}},W.EmptyStack{},
             W.Writing{W.Saved{},Nil{},Nil{},0n,0n,150n,W.Area{0n,W.BaseLocals{},W.Unknown{}}}} : W.Flow},
           ok: {Path.path(Y.run(inner,W.Run{fl,W.EmptyStack{},fs},m,budget)) == out : W.Flow},
           result: {W.counter_end(Path.path(Y.run(exit,Path.path(W.leave(out)),m,budget))) == v : W.Counted}) ->
  {W.searched_writes(code,3n,8n,ls,m,150n,x) == v : W.Counted}:
  +f : W.Flow = W.Run{fl,W.EmptyStack{},fs}
  +given : W.Flow = W.Run{W.SetAt{3n,x,W.SetAt{8n,W.Frame{0n},W.SetAt{0n,W.field_receiver(W.get(ls,0n),151n),ls}}},W.EmptyStack{},
    W.Writing{W.Saved{},Nil{},Nil{},0n,0n,150n,W.Area{0n,W.BaseLocals{},W.Unknown{}}}}
  %Equal.sym(Bool,W.counting(code),True{},steady) :
    {Bool.pick(W.Counted,_,W.counter_end(Y.run(code,given,m,W.reservation(code))),W.uncounted()) == v : W.Counted}
  %frames : {W.counter_end(Y.run(code,given,m,_)) == v : W.Counted}
  %entry : {W.counter_end(Y.run(code,_,m,budget)) == v : W.Counted}
  %shape : {W.counter_end(Y.run(_,f,m,budget)) == v : W.Counted}
  %observed(Y.run(W.Block{inner,exit},f,m,budget)) : {_ == v : W.Counted}
  %Equal.sym(W.Flow,Path.path(Y.run(W.Block{inner,exit},f,m,budget)),Path.path(Y.run(exit,Path.path(W.leave(out)),m,budget)),
     Y.block(inner,exit,f,fl,fs,out,m,budget,{==},ok)) : {W.counter_end(_) == v : W.Counted}
  result

# A body that passes its first test with the state s.
def reached(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot,+m: Nat,+s: W.Flow,+out: W.Flow,+v: W.Counted,
            guard: {Path.path(Y.run(M.code(Y.take(1n,body()),W.End{}),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,w),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},m,room())) == s : W.Flow},
            rest: {Path.path(Y.run(rest0(),s,m,room())) == out : W.Flow},result: {W.counter_end(Path.path(Y.run(release(),Path.path(W.leave(out)),m,room()))) == v : W.Counted}) ->
  {W.searched_writes(writes(W.search_parts(T.code())),3n,8n,args(receiver(record,cells(header,data,rows,first,n,xs,t)),x,statics(a,b,c,d,e)),m,150n,w) == v : W.Counted}:
  finish(writes(W.search_parts(T.code())),body(),release(),args(receiver(record,cells(header,data,rows,first,n,xs,t)),x,statics(a,b,c,d,e)),w,none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,w),state(Nil{},0n,150n,W.Unknown{}),out,v,m,room(),
    steady(),framed(),frames(),entry(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,w),Y.advance(Y.take(1n,body()),rest0(),body(),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,w),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},s,out,m,room(),Y.rejoined(1n,body()),guard,rest),result)

def missing(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(1n,body()),W.End{}),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Limit{True{},0n}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},m,room())) == W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Limit{True{},0n}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})} : W.Flow}:
  {==}

def tested(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+y: Nat,+m: Nat) ->
  {Y.run(M.code(Y.take(1n,body()),W.End{}),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},m,room()) == W.Fork{Q.negative(y),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},W.Jump{0n,W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},state(Nil{},0n,150n,W.Unknown{})}} : W.Flow}:
  {==}

# Leave the block, release the frame and observe the result.
def ends(+exit: W.Code,+out: W.Flow,+f: W.Flow,+g: W.Flow,+v: W.Counted,+m: Nat,+budget: Nat,
         left: {Path.path(W.leave(out)) == f : W.Flow},run: {Path.path(Y.run(exit,f,m,budget)) == g : W.Flow},
         end: {W.counter_end(g) == v : W.Counted}) ->
  {W.counter_end(Path.path(Y.run(exit,Path.path(W.leave(out)),m,budget))) == v : W.Counted}:
  %Equal.sym(W.Flow,Path.path(W.leave(out)),f,left) : {W.counter_end(Path.path(Y.run(exit,_,m,budget))) == v : W.Counted}
  %Equal.sym(W.Flow,Path.path(Y.run(exit,f,m,budget)),g,run) : {W.counter_end(_) == v : W.Counted}
  end

# An empty frame can be released under any reservation.
def closed_exit(budget: Nat,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot,+m: Nat) -> {Path.path(Y.run(release(),W.Run{W.SetAt{2n,W.Long{n},locals4(record,header,rows,first,n,t,x,a,b,c,d,e,w)},W.EmptyStack{},state(Q.closing(),3n,3n,F.slots(T.writer0(),calls(n,x,header)))},m,budget)) == W.Run{W.SetAt{2n,W.Long{n},locals4(record,header,rows,first,n,t,x,a,b,c,d,e,w)},W.Push{W.Long{n},W.EmptyStack{}},state(Q.closing(),3n,3n,F.slots(T.writer0(),calls(n,x,header)))} : W.Flow}:
  match budget:
    case 0n: {==}
    case 1n+k: {==}

def closed_end(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot) -> {W.counter_end(W.Run{W.SetAt{2n,W.Long{n},locals4(record,header,rows,first,n,t,x,a,b,c,d,e,w)},W.Push{W.Long{n},W.EmptyStack{}},state(Q.closing(),3n,3n,F.slots(T.writer0(),calls(n,x,header)))}) == ending(record,header,rows,first,n,t,x) : W.Counted}:
  {==}

def closed(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
            +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+w: W.Slot,+m: Nat) -> {W.counter_end(Path.path(Y.run(release(),Path.path(W.leave(last(record,header,rows,first,n,t,x,a,b,c,d,e,w))),m,room()))) == ending(record,header,rows,first,n,t,x) : W.Counted}:
  ends(release(),last(record,header,rows,first,n,t,x,a,b,c,d,e,w),W.Run{W.SetAt{2n,W.Long{n},locals4(record,header,rows,first,n,t,x,a,b,c,d,e,w)},W.EmptyStack{},state(Q.closing(),3n,3n,F.slots(T.writer0(),calls(n,x,header)))},W.Run{W.SetAt{2n,W.Long{n},locals4(record,header,rows,first,n,t,x,a,b,c,d,e,w)},W.Push{W.Long{n},W.EmptyStack{}},state(Q.closing(),3n,3n,F.slots(T.writer0(),calls(n,x,header)))},ending(record,header,rows,first,n,t,x),m,room(),{==},closed_exit(room(),record,header,rows,first,n,t,x,a,b,c,d,e,w,m),closed_end(record,header,rows,first,n,t,x,a,b,c,d,e,w))

def stopped_exit(budget: Nat,+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+y: Nat,+m: Nat) -> {Path.path(Y.run(release(),W.Run{W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},m,budget)) == W.Run{W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},W.Push{W.Long{y},W.EmptyStack{}},state(Nil{},0n,150n,W.Unknown{})} : W.Flow}:
  match budget:
    case 0n: {==}
    case 1n+k: {==}

def stopped_end(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+y: Nat) -> {W.counter_end(W.Run{W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},W.Push{W.Long{y},W.EmptyStack{}},state(Nil{},0n,150n,W.Unknown{})}) == leaving(record,header,rows,first,n,t,y) : W.Counted}:
  {==}

def stopped(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+y: Nat,+m: Nat) -> {W.counter_end(Path.path(Y.run(release(),Path.path(W.leave(W.Jump{0n,W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},state(Nil{},0n,150n,W.Unknown{})})),m,room()))) == leaving(record,header,rows,first,n,t,y) : W.Counted}:
  ends(release(),W.Jump{0n,W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},state(Nil{},0n,150n,W.Unknown{})},W.Run{W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},W.Run{W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},W.Push{W.Long{y},W.EmptyStack{}},state(Nil{},0n,150n,W.Unknown{})},leaving(record,header,rows,first,n,t,y),m,room(),{==},stopped_exit(room(),record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,y,m),stopped_end(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,y))

def misses(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+m: Nat) ->
  {W.searched_writes(writes(W.search_parts(T.code())),3n,8n,args(receiver(record,cells(header,data,rows,first,n,xs,t)),x,statics(a,b,c,d,e)),m,150n,W.Limit{True{},0n}) == ending(record,header,rows,first,n,t,x) : W.Counted}:
  reached(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Limit{True{},0n},m,W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Limit{True{},0n}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},last(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(W.Unknown{})),ending(record,header,rows,first,n,t,x),missing(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,m),
    Y.advance(Y.take(3n,rest0()),rest1(),rest0(),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Limit{True{},0n}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},flow1(record,header,rows,first,n,t,x,a,b,c,d,e,W.Unknown{}),last(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(W.Unknown{})),m,room(),
      Y.rejoined(3n,rest0()),stage1(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,m),runs(record,header,rows,first,n,t,x,a,b,c,d,e,W.Unknown{},m)),
    closed(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(W.Unknown{}),m))

# A number below zero continues, any other one is returned at once.
def forked(hit: Bool,+f: W.Flow,+neg: Bool,+ls: W.Locals,+ks: W.Locals,+st: W.State,same: {neg == hit : Bool},
           ran: {f == W.Fork{neg,W.Run{ls,W.EmptyStack{},st},W.Jump{0n,ks,st}} : W.Flow}) ->
  {Path.path(f) == Bool.pick(W.Flow,hit,W.Run{ls,W.EmptyStack{},st},W.Jump{0n,ks,st}) : W.Flow}:
  match hit:
    case True{}:
      %Equal.sym(W.Flow,f,W.Fork{neg,W.Run{ls,W.EmptyStack{},st},W.Jump{0n,ks,st}},ran) : {Path.path(_) == W.Run{ls,W.EmptyStack{},st} : W.Flow}
      %Equal.sym(Bool,neg,True{},same) : {Path.path(W.Fork{_,W.Run{ls,W.EmptyStack{},st},W.Jump{0n,ks,st}}) == W.Run{ls,W.EmptyStack{},st} : W.Flow}
      {==}
    case False{}:
      %Equal.sym(W.Flow,f,W.Fork{neg,W.Run{ls,W.EmptyStack{},st},W.Jump{0n,ks,st}},ran) : {Path.path(_) == W.Jump{0n,ks,st} : W.Flow}
      %Equal.sym(Bool,neg,False{},same) : {Path.path(W.Fork{_,W.Run{ls,W.EmptyStack{},st},W.Jump{0n,ks,st}}) == W.Jump{0n,ks,st} : W.Flow}
      {==}

def skipped(+code: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+budget: Nat) ->
  {Path.path(Y.run(code,W.Jump{0n,ls,st},m,budget)) == W.Jump{0n,ls,st} : W.Flow}:
  %Equal.sym(W.Flow,Y.run(code,W.Jump{0n,ls,st},m,budget),W.Jump{0n,ls,st},Y.jumped(code,0n,ls,st,m,budget)) :
    {Path.path(_) == W.Jump{0n,ls,st} : W.Flow}
  {==}

def hits_at(hit: Bool,+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+y: Nat,+m: Nat,same: {Q.negative(y) == hit : Bool}) ->
  {W.searched_writes(writes(W.search_parts(T.code())),3n,8n,args(receiver(record,cells(header,data,rows,first,n,xs,t)),x,statics(a,b,c,d,e)),m,150n,W.Long{y}) == Bool.pick(W.Counted,hit,ending(record,header,rows,first,n,t,x),leaving(record,header,rows,first,n,t,y)) : W.Counted}:
  match hit:
    case True{}:
      reached(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y},m,W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},last(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(W.Long{y})),ending(record,header,rows,first,n,t,x),
        forked(True{},Y.run(M.code(Y.take(1n,body()),W.End{}),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},m,room()),Q.negative(y),none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},
          state(Nil{},0n,150n,W.Unknown{}),same,tested(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,y,m)),
        Y.advance(Y.take(3n,rest0()),rest1(),rest0(),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},flow1(record,header,rows,first,n,t,x,a,b,c,d,e,W.Long{y}),last(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(W.Long{y})),m,room(),
          Y.rejoined(3n,rest0()),stage1_hit(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,y,m),runs(record,header,rows,first,n,t,x,a,b,c,d,e,W.Long{y},m)),
        closed(record,header,rows,first,n,t,x,a,b,c,d,e,W.lasting(W.Long{y}),m))
    case False{}:
      reached(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y},m,W.Jump{0n,W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},state(Nil{},0n,150n,W.Unknown{})},W.Jump{0n,W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},state(Nil{},0n,150n,W.Unknown{})},leaving(record,header,rows,first,n,t,y),
        forked(False{},Y.run(M.code(Y.take(1n,body()),W.End{}),W.Run{none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.EmptyStack{},state(Nil{},0n,150n,W.Unknown{})},m,room()),Q.negative(y),none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y}),W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},
          state(Nil{},0n,150n,W.Unknown{}),same,tested(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,y,m)),
        skipped(rest0(),W.SetAt{2n,W.Long{y},none(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,W.Long{y})},state(Nil{},0n,150n,W.Unknown{}),m,room()),
        stopped(record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,y,m))

def hits(+record: Nat,+header: Nat,+data: Nat,+rows: Nat,+first: Nat,+n: Nat,+xs: List<&2,Nat>,+t: List<&2,List<&2,Nat>>,+x: Nat,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+m: Nat,+y: Nat) ->
  {W.searched_writes(writes(W.search_parts(T.code())),3n,8n,args(receiver(record,cells(header,data,rows,first,n,xs,t)),x,statics(a,b,c,d,e)),m,150n,W.Long{y}) == Bool.pick(W.Counted,Q.negative(y),ending(record,header,rows,first,n,t,x),leaving(record,header,rows,first,n,t,y)) : W.Counted}:
  hits_at(Q.negative(y),record,header,data,rows,first,n,xs,t,x,a,b,c,d,e,y,m,{==})
