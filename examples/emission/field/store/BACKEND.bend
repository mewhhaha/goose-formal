import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Parts.bend as Parts
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

# The name can have any length n. Its append leaves no closed count, so
# each later space test compares against these totals.
def Room(+n: Nat,+all: Nat,+left: Nat) -> Type:
  {Nat.is_le(n,all) == True{} : Bool} & {Nat.is_le(Nat.add(n,64n),all) == True{} : Bool} & {Nat.sub(all,Nat.add(n,64n)) == left : Nat}

def packed_room(+i: Nat,+j: Nat) -> Room(i,300n+Nat.add(i,j),236n+j):
  match i:
    case 0n: ({==},{==},{==})
    case 1n+k: packed_room(k,j)

def covered(+i: Nat,+j: Nat) -> {Nat.is_le(i,300n+Nat.add(i,j)) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+k: covered(k,j)

def copied_room(+i: Nat,+j: Nat) -> Room(i,276n+Nat.add(i,j),212n+j):
  match i:
    case 0n: ({==},{==},{==})
    case 1n+k: copied_room(k,j)

def called(+same: Bool,+wide: Bool) -> Bool:
  Bool.and(same,Bool.and(same,wide))

def member_tail(+free: Nat) -> List<&2,Bool>:
  +next = Nat.sub(free,66n)
  F.spaced(6n,2n,free,F.spaced(1n,66n,free,
    F.spaced(6n,1n,next,F.spaced(1n,3n,next,F.spaced(1n,4n,next,F.spaced(1n,3n,next,F.spaced(3n,4n,next,F.spaced(1n,68n,next,
      F.spaced(6n,2n,Nat.sub(next,68n),Nil{})))))))))

def member_tests(+fits: Bool,+same: Bool,+wide: Bool,+free: Nat) -> List<&2,Bool>:
  fits <> fits <> fits <> fits <> fits <> same <> fits <> called(same,wide) <> member_tail(free)

def copied_tail(+free: Nat) -> List<&2,Bool>:
  +next = Nat.sub(free,69n)
  F.spaced(6n,2n,free,F.spaced(1n,3n,free,F.spaced(1n,5n,free,F.spaced(1n,3n,free,F.spaced(3n,5n,free,F.spaced(1n,69n,free,
    F.spaced(6n,8n,next,F.spaced(1n,3n,next,F.spaced(1n,11n,next,F.spaced(1n,3n,next,F.spaced(3n,11n,next,F.spaced(1n,75n,next,
      F.spaced(6n,3n,Nat.sub(next,75n),Nil{})))))))))))))

def offset_tail(+free: Nat) -> List<&2,Bool>:
  F.spaced(6n,1n,free,F.spaced(1n,65n,free,copied_tail(Nat.sub(free,65n))))

def copied_tests(+all: Bool,+fits: Bool,+same: Bool,+wide: Bool,+rest: List<&2,Bool>) -> List<&2,Bool>:
  all <> fits <> all <> fits <> fits <> same <> fits <> called(same,wide) <> rest

def member_calls(+name: List<&2,Nat>,+object: Nat,+field: Nat,+value: Nat,+header: Nat) -> F.Calls:
  F.Pending{value,header,61n <> L.local(),F.Pending{field,header,[46n,102n],F.Pending{object,header,name,F.NoneLeft{}}}}

def last_calls(+value: Nat,+header: Nat,+earlier: F.Calls) -> F.Calls:
  F.Pending{value,header,S.concat(L.size(),L.local()),F.Pending{value,header,44n <> 38n <> L.local(),earlier}}

def first_call(+name: List<&2,Nat>,+object: Nat,+header: Nat) -> F.Calls:
  F.Pending{object,header,S.concat(L.copy(),name),F.NoneLeft{}}

def copied_calls(+name: List<&2,Nat>,+object: Nat,+more: Bool,+offset: Nat,+value: Nat,+header: Nat) -> F.Calls:
  last_calls(value,header,Bool.pick(F.Calls,more,F.Pending{offset,header,[43n],first_call(name,object,header)},first_call(name,object,header)))

def ending(+calls: F.Calls,+last: List<&2,Nat>) -> W.Ended:
  W.Ended{F.slots(Target.writer0(),calls),P.result(Nil{},last)}

def locals(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+packed: Bool,+field: Nat,+offset: Nat,+value: Nat,
           +ptr: Nat,+record: Nat,+data: Nat,+header: Nat,+images: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{value},W.SetAt{5n,W.Long{offset},W.SetAt{4n,W.Long{field},W.SetAt{3n,W.Flag{packed},W.SetAt{2n,W.Long{object},
    W.SetAt{1n,W.Packed{ptr,S.count(name),name},
    W.SetAt{0n,W.Record{record,0n,W.Cell{0n,W.Header{header,W.Packed{data,S.count(xs),xs}},W.Unknown{}}},images}}}}}}}

def images(+i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+i4: Nat,+i5: Nat,+i6: Nat,+i7: Nat,+i8: Nat) -> W.Locals:
  W.ImageAt{80n,47n,6n,i8,L.size(),W.ImageAt{56n,47n,6n,i7,L.copy(),W.ImageAt{4n,105n,5n,i6,[44n,38n],
    W.ImageAt{28n,104n,5n,i5,[43n],W.ImageAt{75n,69n,5n,i4,[46n,102n],W.ImageAt{66n,68n,5n,i3,[61n],
      W.ImageAt{110n,63n,5n,i2,L.local(),W.ImageAt{90n,63n,5n,i1,[41n,59n,10n],W.ImageAt{126n,9n,2n,i0,[59n,10n],W.BaseLocals{}}}}}}}}}}

def total(+n: Nat) -> Nat:
  300n+Nat.add(n,n)

def part(+n: Nat) -> Nat:
  276n+Nat.add(n,n)

def member_ran(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,+ptr: Nat,+record: Nat,+data: Nat,+header: Nat,
               +i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+i4: Nat,+i5: Nat,+i6: Nat,+i7: Nat,+i8: Nat,+m: Nat) ->
  {W.field_ended(Target.code(),locals(xs,name,object,True{},field,offset,value,ptr,record,data,header,images(i0,i1,i2,i3,i4,i5,i6,i7,i8)),m,total(S.count(name))) ==
   F.guarded(member_tests(Nat.is_le(S.count(name),total(S.count(name))),Nat.is_eq(S.count(name),S.count(name)),
       Nat.is_le(Nat.add(S.count(name),64n),total(S.count(name))),Nat.sub(total(S.count(name)),Nat.add(S.count(name),64n))),
     ending(member_calls(name,object,field,value,header),[59n,10n])) : W.Ended}:
  {==}

# The emitted test asks whether the offset is not positive.
def copied_end(+none: Bool,+free: Nat,+name: List<&2,Nat>,+object: Nat,+offset: Nat,+value: Nat,+header: Nat) -> W.Ended:
  Bool.pick(W.Ended,none,F.guarded(copied_tail(free),ending(copied_calls(name,object,False{},offset,value,header),[41n,59n,10n])),
    F.guarded(offset_tail(free),ending(copied_calls(name,object,True{},offset,value,header),[41n,59n,10n])))

def copied_ran(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,+ptr: Nat,+record: Nat,+data: Nat,+header: Nat,
               +i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+i4: Nat,+i5: Nat,+i6: Nat,+i7: Nat,+i8: Nat,+m: Nat) ->
  {W.field_ended(Target.code(),locals(xs,name,object,False{},field,offset,value,ptr,record,data,header,images(i0,i1,i2,i3,i4,i5,i6,i7,i8)),m,total(S.count(name))) ==
   F.guarded(copied_tests(Nat.is_le(S.count(name),total(S.count(name))),Nat.is_le(S.count(name),part(S.count(name))),Nat.is_eq(S.count(name),S.count(name)),
       Nat.is_le(Nat.add(S.count(name),64n),part(S.count(name))),Nil{}),
     copied_end(Cmp.is_le(Z.compare(offset,0n)),Nat.sub(part(S.count(name)),Nat.add(S.count(name),64n)),name,object,offset,value,header)) : W.Ended}:
  {==}

# With the totals known, every space test succeeds.
def member_clear(+fits: Bool,+same: Bool,+wide: Bool,+free: Nat,+j: Nat,+end: W.Ended,
                 room: {fits == True{} : Bool} & {wide == True{} : Bool} & {free == 236n+j : Nat},two: {True{} == same : Bool}) ->
  {F.guarded(member_tests(fits,same,wide,free),end) == end : W.Ended}:
  (one,three,four) = room
  %Equal.sym(Bool,fits,True{},one) : {F.guarded(member_tests(_,same,wide,free),end) == end : W.Ended}
  %two : {F.guarded(member_tests(True{},_,wide,free),end) == end : W.Ended}
  %Equal.sym(Bool,wide,True{},three) : {F.guarded(member_tests(True{},True{},_,free),end) == end : W.Ended}
  %Equal.sym(Nat,free,236n+j,four) : {F.guarded(member_tests(True{},True{},True{},_),end) == end : W.Ended}
  {==}

# The last test can leave no spare byte, so a zero total is a case.
def tail_clear(+free: Nat,+j: Nat,+name: List<&2,Nat>,+object: Nat,+none: Bool,+offset: Nat,+value: Nat,+header: Nat,four: {free == 212n+j : Nat}) ->
  {copied_end(none,free,name,object,offset,value,header) ==
   ending(copied_calls(name,object,Bool.not(none),offset,value,header),[41n,59n,10n]) : W.Ended}:
  match j none:
    case 0n True{}:
      %Equal.sym(Nat,free,212n,four) : {copied_end(True{},_,name,object,offset,value,header) ==
        ending(copied_calls(name,object,False{},offset,value,header),[41n,59n,10n]) : W.Ended}
      {==}
    case 0n False{}:
      %Equal.sym(Nat,free,212n,four) : {copied_end(False{},_,name,object,offset,value,header) ==
        ending(copied_calls(name,object,True{},offset,value,header),[41n,59n,10n]) : W.Ended}
      {==}
    case 1n++k True{}:
      %Equal.sym(Nat,free,213n+k,four) : {copied_end(True{},_,name,object,offset,value,header) ==
        ending(copied_calls(name,object,False{},offset,value,header),[41n,59n,10n]) : W.Ended}
      {==}
    case 1n++k False{}:
      %Equal.sym(Nat,free,213n+k,four) : {copied_end(False{},_,name,object,offset,value,header) ==
        ending(copied_calls(name,object,True{},offset,value,header),[41n,59n,10n]) : W.Ended}
      {==}

def copied_clear(+all: Bool,+fits: Bool,+same: Bool,+wide: Bool,+free: Nat,+j: Nat,+none: Bool,
                 +name: List<&2,Nat>,+object: Nat,+offset: Nat,+value: Nat,+header: Nat,
                 zero: {all == True{} : Bool},
                 room: {fits == True{} : Bool} & {wide == True{} : Bool} & {free == 212n+j : Nat},two: {True{} == same : Bool}) ->
  {F.guarded(copied_tests(all,fits,same,wide,Nil{}),copied_end(none,free,name,object,offset,value,header)) ==
   ending(copied_calls(name,object,Bool.not(none),offset,value,header),[41n,59n,10n]) : W.Ended}:
  (one,three,four) = room
  +end = copied_end(none,free,name,object,offset,value,header)
  +last = ending(copied_calls(name,object,Bool.not(none),offset,value,header),[41n,59n,10n])
  %Equal.sym(Bool,all,True{},zero) : {F.guarded(copied_tests(_,fits,same,wide,Nil{}),end) == last : W.Ended}
  %Equal.sym(Bool,fits,True{},one) : {F.guarded(copied_tests(True{},_,same,wide,Nil{}),end) == last : W.Ended}
  %two : {F.guarded(copied_tests(True{},True{},_,wide,Nil{}),end) == last : W.Ended}
  %Equal.sym(Bool,wide,True{},three) : {F.guarded(copied_tests(True{},True{},True{},_,Nil{}),end) == last : W.Ended}
  tail_clear(free,j,name,object,none,offset,value,header,four)

# Each word that is passed is already its own 64-bit pattern.
def Reduced(x: Nat) -> Type:
  +x = x
  {S.bits64(x) == x : Nat}

def member_text(+name: List<&2,Nat>,+object: Nat,+field: Nat,+value: Nat,+header: Nat,o: Reduced(object),f: Reduced(field),v: Reduced(value)) ->
  {S.concat(F.text(member_calls(name,object,field,value,header)),[59n,10n]) == P.text(L.member(name,object,field,value)) : List<&2,Nat>}:
  +calls = member_calls(name,object,field,value,header)
  +last : P.Parts = P.ClosingBytes{[59n,10n]}
  +left = P.text(L.member(name,S.bits64(object),S.bits64(field),S.bits64(value)))
  %Equal.sym(List<&2,Nat>,S.concat(F.text(calls),[59n,10n]),P.text(F.ordered(calls,last)),F.in_order(calls,last)) :
    {_ == P.text(L.member(name,object,field,value)) : List<&2,Nat>}
  %o : {left == P.text(L.member(name,_,field,value)) : List<&2,Nat>}
  %f : {left == P.text(L.member(name,S.bits64(object),_,value)) : List<&2,Nat>}
  %v : {left == P.text(L.member(name,S.bits64(object),S.bits64(field),_)) : List<&2,Nat>}
  {==}

def copied_order(+name: List<&2,Nat>,+object: Nat,+more: Bool,+offset: Nat,+value: Nat,+header: Nat) ->
  {P.text(F.ordered(copied_calls(name,object,more,offset,value,header),P.ClosingBytes{[41n,59n,10n]})) ==
   P.text(L.copied(name,S.bits64(object),more,S.bits64(offset),S.bits64(value))) : List<&2,Nat>}:
  match more:
    case True{}: {==}
    case False{}: {==}

def copied_text(+name: List<&2,Nat>,+object: Nat,+more: Bool,+offset: Nat,+value: Nat,+header: Nat,o: Reduced(object),d: Reduced(offset),v: Reduced(value)) ->
  {S.concat(F.text(copied_calls(name,object,more,offset,value,header)),[41n,59n,10n]) == P.text(L.copied(name,object,more,offset,value)) : List<&2,Nat>}:
  +calls = copied_calls(name,object,more,offset,value,header)
  +last : P.Parts = P.ClosingBytes{[41n,59n,10n]}
  +left = P.text(L.copied(name,S.bits64(object),more,S.bits64(offset),S.bits64(value)))
  %Equal.sym(List<&2,Nat>,S.concat(F.text(calls),[41n,59n,10n]),P.text(F.ordered(calls,last)),F.in_order(calls,last)) :
    {_ == P.text(L.copied(name,object,more,offset,value)) : List<&2,Nat>}
  %Equal.sym(List<&2,Nat>,P.text(F.ordered(calls,last)),left,copied_order(name,object,more,offset,value,header)) :
    {_ == P.text(L.copied(name,object,more,offset,value)) : List<&2,Nat>}
  %o : {left == P.text(L.copied(name,_,more,offset,value)) : List<&2,Nat>}
  %d : {left == P.text(L.copied(name,S.bits64(object),more,_,value)) : List<&2,Nat>}
  %v : {left == P.text(L.copied(name,S.bits64(object),more,S.bits64(offset),_)) : List<&2,Nat>}
  {==}

def finished(+end: W.Ended,+calls: F.Calls,+last: List<&2,Nat>,+bytes: List<&2,Nat>,+xs: List<&2,Nat>,+m: Nat,
             same: {end == ending(calls,last) : W.Ended},means: {S.concat(F.text(calls),last) == bytes : List<&2,Nat>}) ->
  {W.field_result_of(end,xs,m) == P.result(xs,bytes) : S.Value}:
  %means : {W.field_result_of(end,xs,m) == P.result(xs,_) : S.Value}
  F.finished(end,calls,Target.writer0(),last,xs,m,same,Caller.written(calls,m))

def opposite(c: Cmp) -> {Bool.not(Cmp.is_le(c)) == Cmp.is_gt(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def emitted(+packed: Bool,+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat,+ptr: Nat,+record: Nat,+data: Nat,+header: Nat,
            +i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+i4: Nat,+i5: Nat,+i6: Nat,+i7: Nat,+i8: Nat,+m: Nat,
            words: Reduced(object) & Reduced(field) & Reduced(offset) & Reduced(value)) ->
  {W.field_writer(Target.code(),locals(xs,name,object,packed,field,offset,value,ptr,record,data,header,
      images(i0,i1,i2,i3,i4,i5,i6,i7,i8)),m,total(S.count(name))) == P.result(xs,P.text(L.store(packed,name,object,field,offset,value))) : S.Value}:
  match packed:
    case True{}:
      (o,f,d,v) = words
      +n = S.count(name)
      +calls = member_calls(name,object,field,value,header)
      +end = W.field_ended(Target.code(),locals(xs,name,object,True{},field,offset,value,ptr,record,data,header,images(i0,i1,i2,i3,i4,i5,i6,i7,i8)),m,total(n))
      +tests = member_tests(Nat.is_le(n,total(n)),Nat.is_eq(n,n),Nat.is_le(Nat.add(n,64n),total(n)),Nat.sub(total(n),Nat.add(n,64n)))
      +last = ending(calls,[59n,10n])
      finished(end,calls,[59n,10n],P.text(L.member(name,object,field,value)),xs,m,
        Equal.trans(W.Ended,end,F.guarded(tests,last),last,
          member_ran(xs,name,object,field,offset,value,ptr,record,data,header,i0,i1,i2,i3,i4,i5,i6,i7,i8,m),
          member_clear(Nat.is_le(n,total(n)),Nat.is_eq(n,n),Nat.is_le(Nat.add(n,64n),total(n)),Nat.sub(total(n),Nat.add(n,64n)),n,last,
            packed_room(n,n),Parts.valid(n))),
        member_text(name,object,field,value,header,o,f,v))
    case False{}:
      (o,f,d,v) = words
      +n = S.count(name)
      +none = Cmp.is_le(Z.compare(offset,0n))
      +more = Cmp.is_gt(Z.compare(offset,0n))
      +left = Nat.sub(part(n),Nat.add(n,64n))
      +end = W.field_ended(Target.code(),locals(xs,name,object,False{},field,offset,value,ptr,record,data,header,images(i0,i1,i2,i3,i4,i5,i6,i7,i8)),m,total(n))
      +tests = copied_tests(Nat.is_le(n,total(n)),Nat.is_le(n,part(n)),Nat.is_eq(n,n),Nat.is_le(Nat.add(n,64n),part(n)),Nil{})
      +rest = copied_end(none,left,name,object,offset,value,header)
      +calls = copied_calls(name,object,more,offset,value,header)
      finished(end,calls,[41n,59n,10n],P.text(L.copied(name,object,more,offset,value)),xs,m,
        Equal.trans(W.Ended,end,F.guarded(tests,rest),ending(calls,[41n,59n,10n]),
          copied_ran(xs,name,object,field,offset,value,ptr,record,data,header,i0,i1,i2,i3,i4,i5,i6,i7,i8,m),
          %opposite(Z.compare(offset,0n)) :
            {F.guarded(tests,rest) == ending(copied_calls(name,object,_,offset,value,header),[41n,59n,10n]) : W.Ended}
          copied_clear(Nat.is_le(n,total(n)),Nat.is_le(n,part(n)),Nat.is_eq(n,n),Nat.is_le(Nat.add(n,64n),part(n)),left,n,none,
            name,object,offset,value,header,covered(n,n),copied_room(n,n),Parts.valid(n))),
        copied_text(name,object,more,offset,value,header,o,d,v))

def source(+xs: List<&2,Nat>,+name: List<&2,Nat>,+object: Nat,+packed: Bool,+field: Nat,+offset: Nat,+value: Nat,+m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,name,object,packed,field,offset,value),S.Modulo{m}) ==
   P.result(xs,P.text(User.parts(name,object,packed,field,offset,value))) : S.Value}:
  R.returned(C.tree(),C.inputs(xs,name,object,packed,field,offset,value),m,
    S.Buffer{xs,P.text(User.parts(name,object,packed,field,offset,value))},User.captured(xs,name,object,packed,field,offset,value))

def Target.execution(xs,name,object,packed,field,offset,value,ptr,record,data,header,i0,i1,i2,i3,i4,i5,i6,i7,i8,m):
  +xs = xs
  +name = name
  +object = object
  +packed = packed
  +field = field
  +offset = offset
  +value = value
  +ptr = ptr
  +record = record
  +data = data
  +header = header
  +i0 = i0
  +i1 = i1
  +i2 = i2
  +i3 = i3
  +i4 = i4
  +i5 = i5
  +i6 = i6
  +i7 = i7
  +i8 = i8
  +m = m
  +o = B.low(64n,object)
  +f = B.low(64n,field)
  +d = B.low(64n,offset)
  +v = B.low(64n,value)
  +out = P.result(xs,P.text(L.store(packed,name,o,f,d,v)))
  +room = total(S.count(name))
  +original = G.eval(C.tree(),C.inputs(xs,name,object,packed,field,offset,value),S.Modulo{m})
  +ls = Target.inputs(xs,name,object,packed,field,offset,value,ptr,record,data,header,i0,i1,i2,i3,i4,i5,i6,i7,i8)
  Equal.trans(S.Value,W.field_writer(Target.code(),ls,m,room),out,original,
    Caller.moved(Target.code(),locals(xs,name,o,packed,f,d,v,ptr,record,data,header,images(i0,i1,i2,i3,i4,i5,i6,i7,i8)),ls,m,room,out,{==},
      emitted(packed,xs,name,o,f,d,v,ptr,record,data,header,i0,i1,i2,i3,i4,i5,i6,i7,i8,m,
        (P.masked(64n,object),P.masked(64n,field),P.masked(64n,offset),P.masked(64n,value)))),
    Equal.sym(S.Value,original,out,source(xs,name,object,packed,field,offset,value,m)))
