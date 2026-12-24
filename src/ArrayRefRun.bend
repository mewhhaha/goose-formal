import Base
import ./BINDINGS.bend as N
import ./ArrayRef.bend as A
import ./ArrayRefCode.bend as K
import ./CountedMachine.bend as Y
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./FixedMachine.bend as M
import ./Bits.bend as B
import ./Parts.bend as Parts
import ./SearchCounter.bend as Q
import ./SearchCounterRun.bend as X
import ./SelectedFlow.bend as Path
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The first writer of the compiled caller, a stage for each append. It
# keeps its record in local one, so the model renames that to zero.
def code() -> W.Code:
  W.renamed(W.first_writer(K.chosen(K.cut()),4n))

def body() -> W.Code:
  X.inside(X.inside(code()))

def room() -> Nat:
  W.reservation(code())

def rest0() -> W.Code:
  body()

def rest1() -> W.Code:
  Y.drop(3n,rest0())

def rest2() -> W.Code:
  Y.drop(5n,rest1())

def rest3() -> W.Code:
  Y.drop(12n,rest2())

def rest4() -> W.Code:
  Y.drop(14n,rest3())

def rest5() -> W.Code:
  Y.drop(12n,rest4())

# The record whose text is still empty, with room for the whole writer.
def lent(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>) -> W.Slot:
  X.lent(record,header,rows,first,n,t)

def start(+owner: W.Slot,+receiver: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{0n,lent(record,header,rows,first,n,t),W.SetAt{0n,receiver,K.args(owner,receiver,i,x,pics)}}

def flow0(+receiver: W.Slot,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Flow:
  W.Run{start(W.Record{p,0n,held},receiver,record,header,rows,first,n,t,x,i,pics),W.EmptyStack{},X.state(Nil{},0n,N.room(),W.Unknown{})}

# The calls that the machine has set aside, latest first.
def calls(+n: Nat,+x: Nat,+header: Nat) -> F.Calls:
  F.Pending{x,header,S.concat(Q.equals(),S.concat(A.opening(),Q.value())),F.Pending{n,header,S.concat(A.zero(),Q.value()),F.Pending{n,header,Q.front(),F.NoneLeft{}}}}


# After "GRef g_v", the number and "=0;". A call keeps no position in the buffer.
def locals1(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{5n,W.Long{n},W.SetAt{0n,lent(record,header,rows,first,S.sum(64n,n,1n),t),W.SetAt{0n,W.Unknown{},W.SetAt{0n,W.Unknown{},W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.Long{x},W.SetAt{1n,W.Unknown{},W.SetAt{0n,W.Unknown{},N.statics(pics)}}}}}}}}

def flow1(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Flow:
  W.Run{locals1(p,held,record,header,rows,first,n,t,x,i,pics),W.EmptyStack{},X.state(A.zero(),4n,153n,F.slots(T.writer0(),F.Pending{n,header,Q.front(),F.NoneLeft{}}))}

# After the inlined start of the assignment: "g_v", the number and "=".
def locals2(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{14n,W.Frontier{1n,82n},W.SetAt{13n,W.Frontier{0n,82n},W.SetAt{12n,W.Pool{},W.SetAt{7n,W.Long{1n},W.SetAt{11n,W.Used{1n,82n},
    W.SetAt{7n,W.Used64{1n,82n},W.SetAt{10n,W.Offset{1n},W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},
    W.SetAt{6n,W.Packed{N.equals(pics),1n,Q.equals()},W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{16n,W.Unknown{},W.SetAt{15n,W.Unknown{},
    W.SetAt{14n,W.Unknown{},W.SetAt{8n,W.Long{3n},W.SetAt{13n,W.Unknown{},W.SetAt{8n,W.Unknown{},W.SetAt{12n,W.Unknown{},
    W.SetAt{11n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{11n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{7n,W.Packed{N.value(pics),3n,Q.value()},
    W.SetAt{10n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{6n,W.Long{n},
    W.SetAt{9n,lent(record,header,rows,first,S.sum(64n,n,1n),t),locals1(p,held,record,header,rows,first,n,t,x,i,pics)}}}}}}}}}}}}}}}}}}}}}}}

def flow2(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Flow:
  W.Run{locals2(p,held,record,header,rows,first,n,t,x,i,pics),W.EmptyStack{},X.state(Q.equals(),1n,82n,F.slots(T.writer0(),F.Pending{n,header,S.concat(A.zero(),Q.value()),F.Pending{n,header,Q.front(),F.NoneLeft{}}}))}

# After "g_ref(".
def locals3(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{14n,W.Frontier{7n,82n},W.SetAt{13n,W.Frontier{1n,82n},W.SetAt{12n,W.Pool{},W.SetAt{7n,W.Long{6n},W.SetAt{11n,W.Used{7n,82n},
    W.SetAt{7n,W.Used64{7n,82n},W.SetAt{10n,W.Offset{6n},W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},
    W.SetAt{6n,W.Packed{N.opening(pics),6n,A.opening()},
    W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},locals2(p,held,record,header,rows,first,n,t,x,i,pics)}}}}}}}}}}

def flow3(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Flow:
  W.Run{locals3(p,held,record,header,rows,first,n,t,x,i,pics),W.EmptyStack{},X.state(S.concat(Q.equals(),A.opening()),7n,82n,F.slots(T.writer0(),F.Pending{n,header,S.concat(A.zero(),Q.value()),F.Pending{n,header,Q.front(),F.NoneLeft{}}}))}

# After "g_v" and the value, which clears the positions again.
def locals4(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{15n,W.Unknown{},W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{8n,W.Long{3n},W.SetAt{12n,W.Unknown{},W.SetAt{8n,W.Unknown{},
    W.SetAt{11n,W.Unknown{},W.SetAt{10n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{10n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{7n,W.Long{x},
    W.SetAt{6n,W.Packed{N.value(pics),3n,Q.value()},W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},
    W.SetAt{12n,W.Unknown{},W.SetAt{7n,W.Long{6n},W.SetAt{11n,W.Unknown{},W.SetAt{7n,W.Unknown{},W.SetAt{10n,W.Unknown{},
    W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{6n,W.Packed{N.opening(pics),6n,A.opening()},
    W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{12n,W.Unknown{},W.SetAt{7n,W.Long{1n},
    W.SetAt{11n,W.Unknown{},W.SetAt{7n,W.Unknown{},W.SetAt{10n,W.Unknown{},W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},
    W.SetAt{6n,W.Packed{N.equals(pics),1n,Q.equals()},W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{16n,W.Unknown{},W.SetAt{15n,W.Unknown{},
    W.SetAt{14n,W.Unknown{},W.SetAt{8n,W.Long{3n},W.SetAt{13n,W.Unknown{},W.SetAt{8n,W.Unknown{},W.SetAt{12n,W.Unknown{},
    W.SetAt{11n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{11n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{7n,W.Packed{N.value(pics),3n,Q.value()},
    W.SetAt{10n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{6n,W.Long{n},W.SetAt{9n,lent(record,header,rows,first,S.sum(64n,n,1n),t),
    W.SetAt{5n,W.Long{n},W.SetAt{0n,lent(record,header,rows,first,S.sum(64n,n,1n),t),W.SetAt{0n,W.Unknown{},W.SetAt{0n,W.Unknown{},
    W.SetAt{3n,W.Long{i},W.SetAt{2n,W.Long{x},W.SetAt{1n,W.Unknown{},
    W.SetAt{0n,W.Unknown{},N.statics(pics)}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def flow4(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Flow:
  W.Run{locals4(p,held,record,header,rows,first,n,t,x,i,pics),W.EmptyStack{},X.state(Nil{},0n,8n,F.slots(T.writer0(),calls(n,x,header)))}

# After ".base);".
def locals5(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{14n,W.Frontier{8n,8n},W.SetAt{13n,W.Frontier{0n,8n},W.SetAt{12n,W.Pool{},W.SetAt{7n,W.Long{8n},W.SetAt{11n,W.Used{8n,8n},
    W.SetAt{7n,W.Used64{8n,8n},W.SetAt{10n,W.Offset{8n},W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},W.SetAt{6n,W.Packed{N.base(pics),8n,A.base()},
    W.SetAt{9n,W.Output{header,[],226n,W.Unknown{}},locals4(p,held,record,header,rows,first,n,t,x,i,pics)}}}}}}}}}}

def flow5(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Flow:
  W.Run{locals5(p,held,record,header,rows,first,n,t,x,i,pics),W.EmptyStack{},X.state(A.base(),8n,8n,F.slots(T.writer0(),calls(n,x,header)))}

# The compiled writer leaves both blocks with its number in local four.
def gone(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{4n,W.Long{n},locals5(p,held,record,header,rows,first,n,t,x,i,pics)}

def full(+header: Nat,+n: Nat,+x: Nat) -> W.State:
  X.state(A.base(),8n,8n,F.slots(T.writer0(),calls(n,x,header)))

def last(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Flow:
  W.Jump{1n,gone(p,held,record,header,rows,first,n,t,x,i,pics),full(header,n,x)}

def stage1(+data: Nat,+os: List<&2,Nat>,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(3n,rest0()),W.End{}),flow0(X.receiver(record,X.cells(header,data,rows,first,n,os,t)),p,held,record,header,rows,first,n,t,x,i,pics),m,room())) == flow1(p,held,record,header,rows,first,n,t,x,i,pics) : W.Flow}:
  {==}

def stage2(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(5n,rest1()),W.End{}),flow1(p,held,record,header,rows,first,n,t,x,i,pics),m,room())) == flow2(p,held,record,header,rows,first,n,t,x,i,pics) : W.Flow}:
  {==}

def stage3(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(12n,rest2()),W.End{}),flow2(p,held,record,header,rows,first,n,t,x,i,pics),m,room())) == flow3(p,held,record,header,rows,first,n,t,x,i,pics) : W.Flow}:
  {==}

def stage4(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(14n,rest3()),W.End{}),flow3(p,held,record,header,rows,first,n,t,x,i,pics),m,room())) == flow4(p,held,record,header,rows,first,n,t,x,i,pics) : W.Flow}:
  {==}

def stage5(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {Path.path(Y.run(M.code(Y.take(12n,rest4()),W.End{}),flow4(p,held,record,header,rows,first,n,t,x,i,pics),m,room())) == flow5(p,held,record,header,rows,first,n,t,x,i,pics) : W.Flow}:
  {==}

def stage6(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {Path.path(Y.run(rest5(),flow5(p,held,record,header,rows,first,n,t,x,i,pics),m,room())) == last(p,held,record,header,rows,first,n,t,x,i,pics) : W.Flow}:
  {==}

# The stages in order. The code of the later ones stays closed.
def runs(+data: Nat,+os: List<&2,Nat>,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {Path.path(Y.run(body(),flow0(X.receiver(record,X.cells(header,data,rows,first,n,os,t)),p,held,record,header,rows,first,n,t,x,i,pics),m,room())) == last(p,held,record,header,rows,first,n,t,x,i,pics) : W.Flow}:
  Y.advance(Y.take(3n,rest0()),rest1(),rest0(),flow0(X.receiver(record,X.cells(header,data,rows,first,n,os,t)),p,held,record,header,rows,first,n,t,x,i,pics),flow1(p,held,record,header,rows,first,n,t,x,i,pics),last(p,held,record,header,rows,first,n,t,x,i,pics),m,room(),
    Y.rejoined(3n,rest0()),stage1(data,os,p,held,record,header,rows,first,n,t,x,i,pics,m),
    Y.advance(Y.take(5n,rest1()),rest2(),rest1(),flow1(p,held,record,header,rows,first,n,t,x,i,pics),flow2(p,held,record,header,rows,first,n,t,x,i,pics),last(p,held,record,header,rows,first,n,t,x,i,pics),m,room(),
    Y.rejoined(5n,rest1()),stage2(p,held,record,header,rows,first,n,t,x,i,pics,m),
    Y.advance(Y.take(12n,rest2()),rest3(),rest2(),flow2(p,held,record,header,rows,first,n,t,x,i,pics),flow3(p,held,record,header,rows,first,n,t,x,i,pics),last(p,held,record,header,rows,first,n,t,x,i,pics),m,room(),
    Y.rejoined(12n,rest2()),stage3(p,held,record,header,rows,first,n,t,x,i,pics,m),
    Y.advance(Y.take(14n,rest3()),rest4(),rest3(),flow3(p,held,record,header,rows,first,n,t,x,i,pics),flow4(p,held,record,header,rows,first,n,t,x,i,pics),last(p,held,record,header,rows,first,n,t,x,i,pics),m,room(),
    Y.rejoined(14n,rest3()),stage4(p,held,record,header,rows,first,n,t,x,i,pics,m),
    Y.advance(Y.take(12n,rest4()),rest5(),rest4(),flow4(p,held,record,header,rows,first,n,t,x,i,pics),flow5(p,held,record,header,rows,first,n,t,x,i,pics),last(p,held,record,header,rows,first,n,t,x,i,pics),m,room(),
    Y.rejoined(12n,rest4()),stage5(p,held,record,header,rows,first,n,t,x,i,pics,m),
    stage6(p,held,record,header,rows,first,n,t,x,i,pics,m))))))

def skipped(+code: W.Code,+lo: W.Locals,+so: W.State,+m: Nat,+budget: Nat) ->
  {Path.path(Y.run(code,W.Jump{0n,lo,so},m,budget)) == W.Jump{0n,lo,so} : W.Flow}:
  %Equal.sym(W.Flow,Y.run(code,W.Jump{0n,lo,so},m,budget),W.Jump{0n,lo,so},Y.jumped(code,0n,lo,so,m,budget)) :
    {Path.path(_) == W.Jump{0n,lo,so} : W.Flow}
  {==}

# A writer that jumps out of both of its blocks.
def finish(+code: W.Code,+one: W.Code,+two: W.Code,+exit: W.Code,+ls: W.Locals,+fl: W.Locals,+fs: W.State,+lo: W.Locals,+so: W.State,+g: W.Flow,+v: W.Counted,+m: Nat,+budget: Nat,
           steady: {W.counting(code) == True{} : Bool},shape: {W.Block{W.Block{one,two},exit} == code : W.Code},frames: {budget == W.reservation(code) : Nat},
           entry: {W.Run{fl,W.EmptyStack{},fs} == W.Run{W.SetAt{0n,W.field_receiver(W.get(ls,0n),1n+N.room()),ls},W.EmptyStack{},
             W.Writing{W.Saved{},Nil{},Nil{},0n,0n,N.room(),W.Area{0n,W.BaseLocals{},W.Unknown{}}}} : W.Flow},
           ok: {Path.path(Y.run(one,W.Run{fl,W.EmptyStack{},fs},m,budget)) == W.Jump{1n,lo,so} : W.Flow},
           exits: {Path.path(Y.run(exit,W.Run{lo,W.EmptyStack{},so},m,budget)) == g : W.Flow},
           end: {W.counter_end(g) == v : W.Counted}) ->
  {W.lending_counted(code,ls,m,N.room()) == v : W.Counted}:
  +f : W.Flow = W.Run{fl,W.EmptyStack{},fs}
  +given : W.Flow = W.Run{W.SetAt{0n,W.field_receiver(W.get(ls,0n),1n+N.room()),ls},W.EmptyStack{},
    W.Writing{W.Saved{},Nil{},Nil{},0n,0n,N.room(),W.Area{0n,W.BaseLocals{},W.Unknown{}}}}
  %Equal.sym(Bool,W.counting(code),True{},steady) :
    {Bool.pick(W.Counted,_,W.counter_end(Y.run(code,given,m,W.reservation(code))),W.uncounted()) == v : W.Counted}
  %frames : {W.counter_end(Y.run(code,given,m,_)) == v : W.Counted}
  %entry : {W.counter_end(Y.run(code,_,m,budget)) == v : W.Counted}
  %shape : {W.counter_end(Y.run(_,f,m,budget)) == v : W.Counted}
  %X.observed(Y.run(W.Block{W.Block{one,two},exit},f,m,budget)) : {_ == v : W.Counted}
  %Equal.sym(W.Flow,Path.path(Y.run(W.Block{W.Block{one,two},exit},f,m,budget)),Path.path(Y.run(exit,W.Run{lo,W.EmptyStack{},so},m,budget)),
     Y.block(W.Block{one,two},exit,f,fl,fs,W.Jump{0n,lo,so},m,budget,{==},
       Equal.trans(W.Flow,Path.path(Y.run(W.Block{one,two},f,m,budget)),Path.path(Y.run(two,W.Jump{0n,lo,so},m,budget)),W.Jump{0n,lo,so},
         Y.block(one,two,f,fl,fs,W.Jump{1n,lo,so},m,budget,{==},ok),
         skipped(two,lo,so,m,budget)))) : {W.counter_end(_) == v : W.Counted}
  %Equal.sym(W.Flow,Path.path(Y.run(exit,W.Run{lo,W.EmptyStack{},so},m,budget)),g,exits) : {W.counter_end(_) == v : W.Counted}
  end

def around() -> W.Code:
  X.beyond(X.inside(code()))

def answers() -> W.Code:
  W.Step{W.Get{4n},W.End{}}

def steady() -> {W.counting(code()) == True{} : Bool}:
  {==}

def framed() -> {W.Block{W.Block{body(),around()},answers()} == code() : W.Code}:
  {==}

def frames() -> {room() == W.reservation(code()) : Nat}:
  {==}

def given(+data: Nat,+os: List<&2,Nat>,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) -> W.Locals:
  W.SetAt{0n,X.receiver(record,X.cells(header,data,rows,first,n,os,t)),K.args(W.Record{p,0n,held},X.receiver(record,X.cells(header,data,rows,first,n,os,t)),i,x,pics)}

def entry(+data: Nat,+os: List<&2,Nat>,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) ->
  {flow0(X.receiver(record,X.cells(header,data,rows,first,n,os,t)),p,held,record,header,rows,first,n,t,x,i,pics) ==
   W.Run{W.SetAt{0n,W.field_receiver(W.get(given(data,os,p,held,record,header,rows,first,n,t,x,i,pics),0n),1n+N.room()),given(data,os,p,held,record,header,rows,first,n,t,x,i,pics)},W.EmptyStack{},
     W.Writing{W.Saved{},Nil{},Nil{},0n,0n,N.room(),W.Area{0n,W.BaseLocals{},W.Unknown{}}}} : W.Flow}:
  {==}

def ending(+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> W.Counted:
  W.Counted{S.word(n),X.lent(record,header,rows,first,S.sum(64n,n,1n),t),
    W.Ended{F.slots(T.writer0(),calls(n,x,header)),P.result(Nil{},A.base())}}

# The last step reads the number, whatever the budget for frames is.
def reads(budget: Nat,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {Path.path(Y.run(answers(),W.Run{gone(p,held,record,header,rows,first,n,t,x,i,pics),W.EmptyStack{},full(header,n,x)},m,budget)) ==
   W.Run{gone(p,held,record,header,rows,first,n,t,x,i,pics),W.Push{W.Long{n},W.EmptyStack{}},full(header,n,x)} : W.Flow}:
  match budget:
    case 0n: {==}
    case 1n+k: {==}

def ends(+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images) ->
  {W.counter_end(W.Run{gone(p,held,record,header,rows,first,n,t,x,i,pics),W.Push{W.Long{n},W.EmptyStack{}},full(header,n,x)}) == ending(record,header,rows,first,n,t,x) : W.Counted}:
  {==}

def counted(+data: Nat,+os: List<&2,Nat>,+p: Nat,+held: W.Slot,+record: Nat,+header: Nat,+rows: Nat,+first: Nat,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+pics: N.Images,+m: Nat) ->
  {W.lending_counted(code(),given(data,os,p,held,record,header,rows,first,n,t,x,i,pics),m,N.room()) == ending(record,header,rows,first,n,t,x) : W.Counted}:
  finish(code(),body(),around(),answers(),given(data,os,p,held,record,header,rows,first,n,t,x,i,pics),start(W.Record{p,0n,held},X.receiver(record,X.cells(header,data,rows,first,n,os,t)),record,header,rows,first,n,t,x,i,pics),X.state(Nil{},0n,N.room(),W.Unknown{}),
    gone(p,held,record,header,rows,first,n,t,x,i,pics),full(header,n,x),W.Run{gone(p,held,record,header,rows,first,n,t,x,i,pics),W.Push{W.Long{n},W.EmptyStack{}},full(header,n,x)},ending(record,header,rows,first,n,t,x),m,room(),
    steady(),framed(),frames(),entry(data,os,p,held,record,header,rows,first,n,t,x,i,pics),runs(data,os,p,held,record,header,rows,first,n,t,x,i,pics,m),reads(room(),p,held,record,header,rows,first,n,t,x,i,pics,m),ends(p,held,record,header,rows,first,n,t,x,i,pics))
