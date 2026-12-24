import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Sequence.bend as Q
import ./NumberList.bend as N
import ./NumberSource.bend as Source
import ./Wasm.bend as W
import ./Target.bend as Target

# The body of the only loop, outside of any callee.
def either(a: W.Code, b: W.Code) -> W.Code:
  match a:
    case W.End{}: b
    case other: other

def loop_of(code: W.Code) -> W.Code:
  match code:
    case W.End{}: W.End{}
    case W.Loop{body,tail}: body
    case W.Block{body,tail}: either(loop_of(body),loop_of(tail))
    case W.Step{i,tail}: loop_of(tail)
    case W.Call{i,n,body,tail}: loop_of(tail)
    case W.If32{yes,no,tail}: loop_of(tail)
    case W.If64{yes,no,tail}: loop_of(tail)
    case W.IfVoid{yes,tail}: loop_of(tail)
    case W.IfElse{yes,no,tail}: loop_of(tail)

def turn() -> W.Code: loop_of(Target.code())

def nodes(+rows: List<&2,List<&2,Nat>>, +data: Nat, +header: Nat) -> W.Slot:
  W.Header{header,W.Rows{data,64n,W.Column{32n,6n,W.Dword{},W.Column{48n,10n,W.Dword{},W.Unknown{}}},rows}}

def table(+types: List<&2,List<&2,Nat>>, +data: Nat) -> W.Slot:
  W.Rows{data,180n,W.Column{0n,0n,W.Word{},W.Column{32n,4n,W.Word{},W.Unknown{}}},types}

def program(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +record: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat) -> W.Slot:
  W.Record{record,0n,W.Cell{16n,nodes(rows,data0,header0),W.Cell{20n,W.Header{header1,table(types,data1)},W.Unknown{}}}}

def array(+out: List<&2,List<&2,Nat>>, +data: Nat) -> W.Slot:
  W.Entry{0n,0n,W.Inline{W.Rows{data,8n,W.Growable{0n,W.Column{0n,0n,W.Word{},W.Unknown{}}},out}},W.Unknown{}}

def entry(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat,
          +record: Nat, +address: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat) -> W.Locals:
  +p = program(rows,types,record,data0,header0,data1,header1)
  +view = table(types,data1)
  +head : W.Slot = W.Header{header1,view}
  +row = S.row_at(types,id)
  W.SetAt{3n,W.Long{S.cell(row,4n)},W.SetAt{3n,view,W.SetAt{6n,head,W.SetAt{3n,W.Long{S.cell(row,0n)},W.SetAt{5n,view,W.SetAt{6n,head,
  W.SetAt{8n,head,W.SetAt{7n,W.Flag{False{}},W.SetAt{4n,W.Long{id},W.SetAt{6n,p,W.SetAt{2n,W.Mutable{address,0n,array(out,data2)},
  W.SetAt{1n,W.Long{id},W.SetAt{0n,p,W.BaseLocals{}}}}}}}}}}}}}}

def scope(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat,
          +record: Nat, +address: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat) -> W.Locals:
  W.forget(turn(),3n,entry(rows,types,out,id,record,address,data0,header0,data1,header1,data2))

# The space check, the cursor and the length all name the current end.
def current(+same: Bool) -> Bool:
  Bool.and(Bool.and(Bool.and(same,True{}),Bool.and(same,Bool.and(same,True{}))),Bool.and(same,True{}))

def round(+past: Bool, +order: Cmp, +same: Bool, +fields: W.Slot, +next: Nat, +more: W.Slot) -> W.Round:
  Bool.pick(W.Round,past,W.Rest{fields},Bool.pick(W.Round,Cmp.is_ge(order),W.Astray{},Bool.pick(W.Round,Cmp.is_lt(order),
    Bool.pick(W.Round,current(same),Bool.pick(W.Round,same,Bool.pick(W.Round,Cmp.is_lt(order),W.Again{W.Long{next},more},W.Astray{}),W.Astray{}),W.Astray{}),W.Astray{})))

def taken(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat, +at: Nat,
          +record: Nat, +address: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +m: Nat) ->
  {W.gather_round(turn(),3n,W.Long{at},scope(rows,types,first,id,record,address,data0,header0,data1,header1,data2),array(out,data2),m) ==
   round(Cmp.is_lt(Z.compare(at,0n)),Nat.cmp(at,S.rows(rows)),Nat.is_eq(S.rows(out),S.rows(out)),array(out,data2),
     N.cell(rows,at,6n),array(N.with(out,N.cell(rows,at,10n)),data2)) : W.Round}:
  {==}

def stepped(+n: Nat, +ls: W.Locals, +m: Nat, +one: W.Round, +two: W.Round, +goal: S.Value, same: {one == two : W.Round},
            rest: {W.after_round(two,W.gather(n,turn(),3n,W.round_cursor(two),ls,W.round_fields(two),m)) == goal : S.Value}) ->
  {W.after_round(one,W.gather(n,turn(),3n,W.round_cursor(one),ls,W.round_fields(one),m)) == goal : S.Value}:
  %Equal.sym(W.Round,one,two,same) : {W.after_round(_,W.gather(n,turn(),3n,W.round_cursor(_),ls,W.round_fields(_),m)) == goal : S.Value}
    rest

def visited(+past: Bool, +order: Cmp, +same: Bool, +ls: W.Locals, +n: Nat, +m: Nat, +out: List<&2,List<&2,Nat>>, +next: Nat, +new: List<&2,List<&2,Nat>>, +data: Nat, +later: S.Value,
            known: {same == True{} : Bool},
            rest: {W.gather(n,turn(),3n,W.Long{next},ls,array(new,data),m) == later : S.Value}) ->
  {W.after_round(round(past,order,same,array(out,data),next,array(new,data)),
     W.gather(n,turn(),3n,W.round_cursor(round(past,order,same,array(out,data),next,array(new,data))),ls,W.round_fields(round(past,order,same,array(out,data),next,array(new,data))),m)) ==
   S.choose(S.bit(past),N.numbers(out),S.choose(S.bit(Cmp.is_lt(order)),later,S.Fault{})) : S.Value}:
  match past order same:
    case True{} _ _: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} _: {==}
    case False{} LT{} True{}: rest
    case False{} LT{} False{}: N.impossible(S.Fault{},later,known)

def walk(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat, +at: Nat,
         +record: Nat, +address: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +m: Nat) ->
  {W.gather(fuel,turn(),3n,W.Long{at},scope(rows,types,first,id,record,address,data0,header0,data1,header1,data2),array(out,data2),m) ==
   N.collect(fuel,rows,10n,6n,at,out) : S.Value}:
  match fuel:
    case 0n: {==}
    case 1n+ +n:
      +ls = scope(rows,types,first,id,record,address,data0,header0,data1,header1,data2)
      +new = N.with(out,N.cell(rows,at,10n))
      +next = N.cell(rows,at,6n)
      +past = Cmp.is_lt(Z.compare(at,0n))
      +order = Nat.cmp(at,S.rows(rows))
      +same = Nat.is_eq(S.rows(out),S.rows(out))
      stepped(n,ls,m,W.gather_round(turn(),3n,W.Long{at},ls,array(out,data2),m),round(past,order,same,array(out,data2),next,array(new,data2)),
        N.collect(1n+n,rows,10n,6n,at,out),taken(rows,types,first,out,id,at,record,address,data0,header0,data1,header1,data2,m),
        visited(past,order,same,ls,n,m,out,next,new,data2,N.collect(n,rows,10n,6n,next,new),Q.reflexive(S.rows(out)),
          walk(n,rows,types,first,new,id,next,record,address,data0,header0,data1,header1,data2,m)))

# The caller reads back the array that the walk leaves behind.
def settled(+value: S.Value) -> S.Value:
  S.choose(S.bit(W.completes(value)),N.numbers(W.table_rows(S.member(value,0n))),S.Fault{})

def chosen(+past: Bool, +inside: Bool, +one: S.Value, +two: S.Value, a: {settled(one) == one : S.Value}, b: {settled(two) == two : S.Value}) ->
  {settled(S.choose(S.bit(past),one,S.choose(S.bit(inside),two,S.Fault{}))) == S.choose(S.bit(past),one,S.choose(S.bit(inside),two,S.Fault{})) : S.Value}:
  match past inside:
    case True{} _: a
    case False{} True{}: b
    case False{} False{}: {==}

def kept(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +at: Nat, +out: List<&2,List<&2,Nat>>) ->
  {settled(N.collect(fuel,rows,10n,6n,at,out)) == N.collect(fuel,rows,10n,6n,at,out) : S.Value}:
  match fuel:
    case 0n: {==}
    case 1n+ +n:
      +next = N.cell(rows,at,6n)
      +new = N.with(out,N.cell(rows,at,10n))
      chosen(Cmp.is_lt(Z.compare(at,0n)),Cmp.is_lt(Nat.cmp(at,S.rows(rows))),N.numbers(out),N.collect(n,rows,10n,6n,next,new),{==},kept(n,rows,next,new))

def appended(+same: Bool, +scalar: S.Value) -> S.Value:
  S.choose(S.bit(current(same)),S.choose(S.bit(same),scalar,S.Fault{}),S.Fault{})

def paths(+negative: Bool, +past: Bool, +order: Cmp, +void: Bool, +tuple: Bool, +same: Bool, +empty: S.Value, +list: S.Value, +scalar: S.Value) -> S.Value:
  S.choose(S.bit(negative),appended(same,scalar),S.choose(S.bit(Bool.not(past)),S.choose(S.bit(Cmp.is_lt(order)),
    S.choose(S.bit(Bool.not(void)),S.choose(S.bit(Bool.not(tuple)),appended(same,scalar),
      S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),settled(list),S.Fault{}))),empty),S.Fault{}),appended(same,scalar)))

def compiled(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat,
             +record: Nat, +address: Nat, +data0: Nat, +header0: Nat, +data1: Nat, +header1: Nat, +data2: Nat, +m: Nat) ->
  {W.run_collect(Target.code(),Target.inputs(rows,types,out,id,record,address,data0,header0,data1,header1,data2),m,2n,1n+S.rows(rows)) ==
   paths(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.cmp(id,S.rows(types)),
     Cmp.is_eq(Nat.cmp(S.cell(S.row_at(types,id),0n),1n)),Cmp.is_eq(Nat.cmp(S.cell(S.row_at(types,id),0n),13n)),Nat.is_eq(S.rows(out),S.rows(out)),
     N.numbers(out),W.gather(1n+S.rows(rows),turn(),3n,W.Long{S.cell(S.row_at(types,id),4n)},
       scope(rows,types,out,id,record,address,data0,header0,data1,header1,data2),array(out,data2),m),N.numbers(N.with(out,id))) : S.Value}:
  {==}

def settles(+negative: Bool, +past: Bool, +order: Cmp, +void: Bool, +tuple: Bool, +empty: S.Value, +list: S.Value, +scalar: S.Value,
            whole: {settled(list) == list : S.Value}) ->
  {paths(negative,past,order,void,tuple,True{},empty,list,scalar) == Source.shape(negative,past,Cmp.is_lt(order),void,tuple,empty,list,scalar) : S.Value}:
  match negative past order void tuple:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} EQ{} _ _: {==}
    case False{} False{} GT{} _ _: {==}
    case False{} False{} LT{} True{} _: {==}
    case False{} False{} LT{} False{} False{}: {==}
    case False{} False{} LT{} False{} True{}: whole

def agreed(+negative: Bool, +past: Bool, +order: Cmp, +void: Bool, +tuple: Bool, +same: Bool, +empty: S.Value, +one: S.Value, +two: S.Value, +scalar: S.Value,
           known: {same == True{} : Bool}, equal: {one == two : S.Value}, whole: {settled(two) == two : S.Value}) ->
  {paths(negative,past,order,void,tuple,same,empty,one,scalar) ==
   Source.shape(negative,past,Cmp.is_lt(order),void,tuple,empty,two,scalar) : S.Value}:
  %Equal.sym(Bool,same,True{},known) : {paths(negative,past,order,void,tuple,_,empty,one,scalar) == Source.shape(negative,past,Cmp.is_lt(order),void,tuple,empty,two,scalar) : S.Value}
  %Equal.sym(S.Value,one,two,equal) : {paths(negative,past,order,void,tuple,True{},empty,_,scalar) == Source.shape(negative,past,Cmp.is_lt(order),void,tuple,empty,two,scalar) : S.Value}
    settles(negative,past,order,void,tuple,empty,two,scalar,whole)

def Target.execution(rows,types,out,id,record,address,data0,header0,data1,header1,data2,m):
  +rows = rows
  +types = types
  +out = out
  +id = id
  +record = record
  +address = address
  +data0 = data0
  +header0 = header0
  +data1 = data1
  +header1 = header1
  +data2 = data2
  +m = m
  +size = S.rows(types)
  +row = S.row_at(types,id)
  +head = S.cell(row,4n)
  +fuel : Nat = 1n+S.rows(rows)
  +negative = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,size))
  +void = Cmp.is_eq(Nat.cmp(S.cell(row,0n),1n))
  +tuple = Cmp.is_eq(Nat.cmp(S.cell(row,0n),13n))
  +same = Nat.is_eq(S.rows(out),S.rows(out))
  +one = W.gather(fuel,turn(),3n,W.Long{head},scope(rows,types,out,id,record,address,data0,header0,data1,header1,data2),array(out,data2),m)
  +run = W.run_collect(Target.code(),Target.inputs(rows,types,out,id,record,address,data0,header0,data1,header1,data2),m,2n,fuel)
  +middle = paths(negative,past,Nat.cmp(id,size),void,tuple,same,N.numbers(out),one,N.numbers(N.with(out,id)))
  N.joined(run,Source.result(rows,types,out,id),G.eval(C.tree(),C.inputs(rows,types,out,id),S.Modulo{m}),
    N.joined(run,middle,Source.result(rows,types,out,id),compiled(rows,types,out,id,record,address,data0,header0,data1,header1,data2,m),
      agreed(negative,past,Nat.cmp(id,size),void,tuple,same,N.numbers(out),one,N.collect(fuel,rows,10n,6n,head,out),N.numbers(N.with(out,id)),
        Q.reflexive(S.rows(out)),walk(fuel,rows,types,out,out,id,head,record,address,data0,header0,data1,header1,data2,m),kept(fuel,rows,head,out))),
    Equal.sym(S.Value,G.eval(C.tree(),Source.inputs(rows,types,out,id),S.Modulo{m}),Source.result(rows,types,out,id),Source.meaning(rows,types,out,id,S.Modulo{m})))
