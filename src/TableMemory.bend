import Base
import ./Bits.bend as B
import ./FlatMemory.bend as F
import ./RecordMemory.bend as M
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Write.bend as T

# The columns of a packed row: byte offset, position in the row's values
# and width.
type Columns is Data:
  Last{}
  Column{at: Nat, key: Nat, width: W.Width, rest: Columns}

def schema(cs: Columns) -> W.Slot:
  match cs:
    case Last{}: W.Unknown{}
    case Column{at,key,w,rest}: W.Column{at,key,w,schema(rest)}

def value(w: W.Width, v: Nat) -> M.Value:
  match w:
    case W.Boolean{}: M.Number{M.Flag{Nat.is_ne(v,0n)}}
    case W.Byte{}: M.Number{M.Small{v}}
    case W.Halfword{}: M.Part{M.Signed{v}}
    case W.Unsigned16{}: M.Part{M.Unsigned{v}}
    case W.Dword{}: M.Part{M.Word{v}}
    case W.Word{}: M.Number{M.Long{v}}

# A row as a constant record.
def row(cs: Columns, +values: List<&2,Nat>) -> M.Record:
  match cs:
    case Last{}: M.End{}
    case Column{at,+key,w,rest}: M.Field{at,key,value(w,S.cell(values,key)),row(rest,values)}

def valued(w: W.Width, +v: Nat) -> {W.column_value(w,v) == M.slot(value(w,v)) : W.Slot}:
  match w:
    case W.Boolean{}: {==}
    case W.Byte{}: {==}
    case W.Halfword{}: {==}
    case W.Unsigned16{}: {==}
    case W.Dword{}: {==}
    case W.Word{}: {==}

def projected(cs: Columns, +values: List<&2,Nat>) ->
  {W.project(schema(cs),values) == M.readonly(row(cs,values)) : W.Slot}:
  match cs:
    case Last{}: {==}
    case Column{+at,+key,+w,+rest}:
      +v = S.cell(values,key)
      %projected(rest,values) :
        {W.Cell{at,W.column_value(w,v),W.project(schema(rest),values)} == W.Cell{at,M.slot(value(w,v)),_} : W.Slot}
      %valued(w,v) :
        {W.Cell{at,W.column_value(w,v),W.project(schema(rest),values)} == W.Cell{at,_,W.project(schema(rest),values)} : W.Slot}
      {==}

# The rows of a table lie one stride apart. Only the given columns are
# described, so the other bytes can have any value.
def Rows(rows: List<&2,List<&2,Nat>>, +cs: Columns, +stride: Nat, +base: Nat, +memory: List<&2,Nat>) -> Type:
  match rows:
    case Nil{}: Unit
    case +r <> rest: M.Placed(row(cs,r),base,memory) & Rows(rest,cs,stride,Nat.add(base,stride),memory)

def none(n: Nat) -> {Nat.add(n,0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Nat,Nat.add(k,0n),k,none(k)) : {1n+_ == 1n+k : Nat}
      {==}

# An index below the length finds its row at the address that the model
# gives to it.
def select(rows: List<&2,List<&2,Nat>>, i: Nat, +cs: Columns, +stride: Nat, +base: Nat, +memory: List<&2,Nat>,
           ok: {Nat.is_lt(i,S.rows(rows)) == True{} : Bool}, all: Rows(rows,cs,stride,base,memory)) ->
  M.Placed(row(cs,S.row_at(rows,i)),Nat.add(base,Nat.mul(i,stride)),memory):
  match rows i:
    case Nil{} 0n: Empty.absurd(M.Placed(row(cs,[]),Nat.add(base,0n),memory),F.no(ok))
    case Nil{} 1n+ +j: Empty.absurd(M.Placed(row(cs,[]),Nat.add(base,Nat.mul(1n+j,stride)),memory),F.no(ok))
    case +r <> +rest 0n:
      (here,there) = all
      %Equal.sym(Nat,Nat.add(base,0n),base,none(base)) : M.Placed(row(cs,r),_,memory)
      here
    case +r <> +rest 1n+ +j:
      (here,there) = all
      %B.associate(base,stride,Nat.mul(j,stride)) : M.Placed(row(cs,S.row_at(rest,j)),_,memory)
      select(rest,j,cs,stride,Nat.add(base,stride),memory,ok,there)

def loaded(+cs: Columns, +values: List<&2,Nat>, +at: Nat, +wide: Bool, +ls: W.Locals, +s: W.Stack, +state: W.State) ->
  {W.load_field(W.field(W.project(schema(cs),values),at),wide,ls,s,state) ==
   M.taken(M.get(row(cs,values),at),wide,ls,s,state) : W.Flow}:
  %Equal.sym(W.Slot,W.project(schema(cs),values),M.readonly(row(cs,values)),projected(cs,values)) :
    {W.load_field(W.field(_,at),wide,ls,s,state) == M.taken(M.get(row(cs,values),at),wide,ls,s,state) : W.Flow}
  M.immutable(row(cs,values),at,wide,ls,s,state)

def loaded_part(+cs: Columns, +values: List<&2,Nat>, +at: Nat, +i: M.Half, +ls: W.Locals, +s: W.Stack, +state: W.State) ->
  {W.push(M.sent(i,W.field(W.project(schema(cs),values),at)),ls,s,state) ==
   M.got(M.get(row(cs,values),at),i,ls,s,state) : W.Flow}:
  %Equal.sym(W.Slot,W.project(schema(cs),values),M.readonly(row(cs,values)),projected(cs,values)) :
    {W.push(M.sent(i,W.field(_,at)),ls,s,state) == M.got(M.get(row(cs,values),at),i,ls,s,state) : W.Flow}
  M.immutable_part(row(cs,values),at,i,ls,s,state)

# The model's pointer to a column of a row. Its address is the first
# number plus the offset.
def pointer(+address: Nat, +at: Nat, +stride: Nat, +cs: Columns, +values: List<&2,Nat>) -> W.Slot:
  W.Record{address,at,W.RowData{stride,W.project(schema(cs),values)}}

# The actual steps of the model for loads from a row. By select and
# RecordMemory.find, memory holds the same number.
def column(+cs: Columns, +values: List<&2,Nat>, wide: Bool, +address: Nat, +at: Nat, +stride: Nat, +ls: W.Locals,
           +s: W.Stack, +state: W.State, +m: Nat) ->
  {W.step(M.read(wide),W.Push{pointer(address,at,stride,cs,values),s},ls,state,m) ==
   M.taken(M.get(row(cs,values),at),wide,ls,s,state) : W.Flow}:
  match wide:
    case True{}: loaded(cs,values,at,True{},ls,s,state)
    case False{}: loaded(cs,values,at,False{},ls,s,state)

def column_field(+cs: Columns, +values: List<&2,Nat>, +wide: Bool, +off: W.Immediate, +address: Nat, +at: Nat, +stride: Nat,
                 +ls: W.Locals, +s: W.Stack, +state: W.State, +m: Nat) ->
  {W.step(W.LoadField{wide,off},W.Push{pointer(address,at,stride,cs,values),s},ls,state,m) ==
   M.taken(M.get(row(cs,values),Nat.add(at,W.number(off))),wide,ls,s,state) : W.Flow}:
  loaded(cs,values,Nat.add(at,W.number(off)),wide,ls,s,state)

def column_part(+cs: Columns, +values: List<&2,Nat>, i: M.Half, +address: Nat, +at: Nat, +stride: Nat, +ls: W.Locals,
                +s: W.Stack, +state: W.State, +m: Nat) ->
  {W.step(M.fetch(i),W.Push{pointer(address,at,stride,cs,values),s},ls,state,m) ==
   M.got(M.get(row(cs,values),at),i,ls,s,state) : W.Flow}:
  match i:
    case M.Load32{}: loaded_part(cs,values,at,M.Load32{},ls,s,state)
    case M.LoadS16{}: loaded_part(cs,values,at,M.LoadS16{},ls,s,state)
    case M.LoadU16{}: loaded_part(cs,values,at,M.LoadU16{},ls,s,state)

def column_part_field(+cs: Columns, +values: List<&2,Nat>, k: M.Stride, c: M.Calm, +address: Nat, +at: Nat, +stride: Nat,
                      +ls: W.Locals, +s: W.Stack, +m: Nat) ->
  {W.step(W.Load32{M.step_size(k)},W.Push{pointer(address,at,stride,cs,values),s},ls,M.calm(c),m) ==
   M.got(M.get(row(cs,values),Nat.add(at,M.step_size(k))),M.Load32{},ls,s,M.calm(c)) : W.Flow}:
  match k c:
    case M.By4{} M.Idle{+sp}: loaded_part(cs,values,Nat.add(at,4n),M.Load32{},ls,s,W.Plain{sp})
    case M.By4{} M.Busy{+sp,+fs}: loaded_part(cs,values,Nat.add(at,4n),M.Load32{},ls,s,W.Editing{sp,fs})
    case M.By8{} M.Idle{+sp}: loaded_part(cs,values,Nat.add(at,8n),M.Load32{},ls,s,W.Plain{sp})
    case M.By8{} M.Busy{+sp,+fs}: loaded_part(cs,values,Nat.add(at,8n),M.Load32{},ls,s,W.Editing{sp,fs})
    case M.By12{} M.Idle{+sp}: loaded_part(cs,values,Nat.add(at,12n),M.Load32{},ls,s,W.Plain{sp})
    case M.By12{} M.Busy{+sp,+fs}: loaded_part(cs,values,Nat.add(at,12n),M.Load32{},ls,s,W.Editing{sp,fs})
    case M.By16{} M.Idle{+sp}: loaded_part(cs,values,Nat.add(at,16n),M.Load32{},ls,s,W.Plain{sp})
    case M.By16{} M.Busy{+sp,+fs}: loaded_part(cs,values,Nat.add(at,16n),M.Load32{},ls,s,W.Editing{sp,fs})

# The step that adds a scaled index to the base of a table. It gives the
# row's address if the scale is the stride and the index is in range. This
# is for a table without a mark for writing, while the function writes
# nothing or updates a record.
def indexed(+i: Nat, +scale: Nat, +base: Nat, +stride: Nat, cs: Columns, +rows: List<&2,List<&2,Nat>>, +ls: W.Locals,
            +s: W.Stack, c: M.Calm, +m: Nat) ->
  {W.step(W.Add32{},W.Push{W.Scaled{i,scale},W.Push{W.RowBase{base,stride,schema(cs),rows},s}},ls,M.calm(c),m) ==
   W.Fork{Nat.is_eq(stride,scale),
     W.Fork{Nat.is_lt(i,S.rows(rows)),
       W.Run{ls,W.Push{pointer(Nat.add(base,Nat.mul(i,stride)),0n,stride,cs,S.row_at(rows,i)),s},M.calm(c)},
       W.Trap{}},W.Trap{}} : W.Flow}:
  match cs c:
    case Last{} M.Idle{_}: {==}
    case Last{} M.Busy{_,_}: {==}
    case Column{_,_,_,_} M.Idle{_}: {==}
    case Column{_,_,_,_} M.Busy{_,_}: {==}

# The same for rows of one byte, whose index is not scaled.
def indexed_byte(+i: Nat, +base: Nat, +stride: Nat, cs: Columns, +rows: List<&2,List<&2,Nat>>, +ls: W.Locals,
                 +s: W.Stack, c: M.Calm, +m: Nat) ->
  {W.step(W.Add32{},W.Push{W.Offset{i},W.Push{W.RowBase{base,stride,schema(cs),rows},s}},ls,M.calm(c),m) ==
   W.Fork{Nat.is_eq(stride,1n),
     W.Fork{Nat.is_lt(i,S.rows(rows)),
       W.Run{ls,W.Push{pointer(Nat.add(base,Nat.mul(i,stride)),0n,stride,cs,S.row_at(rows,i)),s},M.calm(c)},
       W.Trap{}},W.Trap{}} : W.Flow}:
  match cs c:
    case Last{} M.Idle{_}: {==}
    case Last{} M.Busy{_,_}: {==}
    case Column{_,_,_,_} M.Idle{_}: {==}
    case Column{_,_,_,_} M.Busy{_,_}: {==}

# The bytes of a slice, one after the other.
def Text(xs: List<&2,Nat>, +base: Nat, +memory: List<&2,Nat>) -> Type:
  match xs:
    case Nil{}: Unit
    case +x <> rest: M.Reads(T.One{},x,base,memory) & Text(rest,1n+base,memory)

def after(base: Nat, +at: Nat) -> {Nat.add(base,1n+at) == Nat.add(1n+base,at) : Nat}:
  match base:
    case 0n: {==}
    case 1n+ +k:
      %after(k,at) : {1n+Nat.add(k,1n+at) == 1n+_ : Nat}
      {==}

def never(i: Nat, ok: {Nat.is_lt(i,0n) == True{} : Bool}) -> Empty:
  match i:
    case 0n: F.no(ok)
    case 1n+_: F.no(ok)

def character(xs: List<&2,Nat>, i: Nat, +base: Nat, +memory: List<&2,Nat>,
              ok: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}, all: Text(xs,base,memory)) ->
  M.Reads(T.One{},W.byte(xs,i),Nat.add(base,i),memory):
  match xs i:
    case Nil{} +i: Empty.absurd(M.Reads(T.One{},0n,Nat.add(base,i),memory),never(i,ok))
    case +x <> +rest 0n:
      (here,there) = all
      %Equal.sym(Nat,Nat.add(base,0n),base,none(base)) : M.Reads(T.One{},x,_,memory)
      here
    case +x <> +rest 1n+ +j:
      (here,there) = all
      %Equal.sym(Nat,Nat.add(base,1n+j),Nat.add(1n+base,j),after(base,j)) : M.Reads(T.One{},W.byte(rest,j),_,memory)
      character(rest,j,1n+base,memory,ok,there)

# The steps that load a byte of a slice. By character, memory holds it.
def byte(+base: Nat, +i: Nat, +xs: List<&2,Nat>, +ls: W.Locals, +s: W.Stack, +state: W.State, +m: Nat) ->
  {W.step(W.Load8{},W.Push{W.Address{base,i,xs},s},ls,state,m) ==
   W.Fork{Nat.is_lt(i,S.count(xs)),W.Run{ls,W.Push{W.Small{W.byte(xs,i)},s},state},W.Trap{}} : W.Flow}:
  {==}

def byte_first(+base: Nat, +xs: List<&2,Nat>, +ls: W.Locals, +s: W.Stack, +state: W.State, +m: Nat) ->
  {W.step(W.Load8{},W.Push{W.Pointer{base,xs},s},ls,state,m) ==
   W.Fork{Nat.is_lt(0n,S.count(xs)),W.Run{ls,W.Push{W.Small{W.byte(xs,0n)},s},state},W.Trap{}} : W.Flow}:
  {==}
