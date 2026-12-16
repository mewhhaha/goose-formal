import Base
import ./Signed.bend as Signed
import ./Bits.bend as B
import ./EventAllocation.bend as A
import ./EventMachine.bend as E
import ./Fields.bend as Y
import ./Immediate.bend as U
import ./LebMachine.bend as H
import ./Parts.bend as P
import ./Semantics.bend as S
import ./Wasm.bend as W

def finish(local: S.Value, events: S.Value, out: S.Value) -> S.Value:
  S.apply(~S.pair,local,S.apply(~S.pair,events,out))

# The slow path publishes the opcode, then invokes the linked wb_u.
# Its frame restoration and publication checks precede the slot return.
def slow(local: S.Value, events: S.Value, code: List<&2,Nat>, tag: Nat, +result: S.Value) -> S.Value:
  +bytes = S.concat([B.low(8n,tag)],W.emitted(result))
  +len = S.count(bytes)
  Y.guard(W.intact(result),finish(local,events,H.returned(code,bytes,len,len)))

def paths(+local: S.Value, +events: S.Value, +code: List<&2,Nat>, +tag: Nat, +slot: Nat, result: S.Value) -> S.Value:
  a = P.buffer(code,[B.low(8n,tag),H.low(slot)])
  b = P.buffer(code,[B.low(8n,tag),H.leading(slot),H.low(S.signed_shift(slot,7n))])
  H.select(slot,finish(local,events,a),finish(local,events,b),slow(local,events,code,tag,result))

def machine(+events: List<&2,List<&2,Nat>>, enabled: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>,
            ty: Nat, +slot: Nat, +tag: Nat, writer: Y.Writer, fuel: Nat, ptr: Nat, m: Nat) -> S.Value:
  +local : S.Value = S.Good{A.added(locals,ty,slot)}
  logged = E.logged(events,code,B.low(8n,tag),slot)
  +result = Y.call(writer,ptr,Nil{},slot,m,fuel)
  S.choose(S.bit(Bool.not(enabled)),paths(local,S.table(events),code,tag,slot,result),
    paths(local,logged,code,tag,slot,result))

def transfer(+p: Bool, +q: Bool, +local: S.Value, +events: S.Value, +a: S.Value, +b: S.Value, +c: S.Value) ->
  {S.choose(S.bit(p),S.choose(S.bit(q),finish(local,events,c),finish(local,events,b)),finish(local,events,a)) ==
   finish(local,events,S.choose(S.bit(p),S.choose(S.bit(q),c,b),a)) : S.Value}:
  match p q:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def guard(+ok: Bool, +local: S.Atom, +events: S.Atom, +bytes: S.Value) ->
  {Y.guard(ok,finish(S.Good{local},S.Good{events},bytes)) == finish(S.Good{local},S.Good{events},Y.guard(ok,bytes)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def carry(+local: S.Atom, +events: S.Atom, +code: List<&2,Nat>, +tag: Nat, +slot: Nat, +result: S.Value) ->
  {paths(S.Good{local},S.Good{events},code,tag,slot,result) ==
   finish(S.Good{local},S.Good{events},
     E.paths(code,B.low(8n,tag),slot,Y.guard(W.intact(result),
       H.returned(code,S.concat([B.low(8n,tag)],W.emitted(result)),S.count(S.concat([B.low(8n,tag)],W.emitted(result))),
                  S.count(S.concat([B.low(8n,tag)],W.emitted(result))))))) : S.Value}:
  +xs = S.concat([B.low(8n,tag)],W.emitted(result))
  +out = H.returned(code,xs,S.count(xs),S.count(xs))
  +ok = W.intact(result)
  +a = P.buffer(code,[B.low(8n,tag),H.low(slot)])
  +b = P.buffer(code,[B.low(8n,tag),H.leading(slot),H.low(S.signed_shift(slot,7n))])
  +c = Y.guard(ok,out)
  +l : S.Value = S.Good{local}
  +e : S.Value = S.Good{events}
  %Equal.sym(S.Value,Y.guard(ok,finish(l,e,out)),finish(l,e,c),guard(ok,local,events,out)) :
    {H.select(slot,finish(l,e,a),finish(l,e,b),_) == finish(l,e,H.select(slot,a,b,c)) : S.Value}
  transfer(Nat.is_ge(slot,128n),Signed.high(14n,slot),l,e,a,b,c)

def done(+local: S.Atom, +events: S.Atom, +code: List<&2,Nat>, +tag: Nat, +slot: Nat,
         +writer: Y.Writer, +ptr: Nat, +m: Nat, +goose: S.Value,
         checked: {E.paths(code,B.low(8n,tag),slot,E.slow(writer,10n,code,tag,slot,ptr,m)) == goose : S.Value}) ->
  {paths(S.Good{local},S.Good{events},code,tag,slot,Y.call(writer,ptr,Nil{},slot,m,10n)) ==
   finish(S.Good{local},S.Good{events},goose) : S.Value}:
  +result = Y.call(writer,ptr,Nil{},slot,m,10n)
  %checked : {paths(S.Good{local},S.Good{events},code,tag,slot,result) ==
              finish(S.Good{local},S.Good{events},_) : S.Value}
  carry(local,events,code,tag,slot,result)

def result(+events: List<&2,List<&2,Nat>>, enabled: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>,
           ty: Nat, +slot: Nat, tag: Nat, goose: S.Value) -> S.Value:
  row = E.logged(events,code,B.low(8n,tag),slot)
  finish(S.Good{A.added(locals,ty,slot)},S.choose(S.bit(enabled),row,S.table(events)),goose)

def branch(+enabled: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>,
           +ty: Nat, +slot: Nat, +tag: Nat, +writer: Y.Writer, +ptr: Nat, +m: Nat, +goose: S.Value,
           same: {E.paths(code,B.low(8n,tag),slot,E.slow(writer,10n,code,tag,slot,ptr,m)) == goose : S.Value}) ->
  {machine(events,enabled,code,locals,ty,slot,tag,writer,10n,ptr,m) ==
   result(events,enabled,code,locals,ty,slot,tag,goose) : S.Value}:
  match enabled:
    case False{}:
      done(A.added(locals,ty,slot),S.Table{events},code,tag,slot,writer,ptr,m,goose,same)
    case True{}:
      row : List<&2,S.Cell> = [S.Scalar{B.low(32n,S.count(code))},S.Scalar{B.low(32n,slot)},S.Scalar{B.low(8n,tag)}]
      done(A.added(locals,ty,slot),S.Table{S.extend_cells(events,row)},code,tag,slot,writer,ptr,m,goose,same)

def source(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>,
           +ty: Nat, +slot: Nat, +tag: Nat) -> S.Value:
  result(events,enabled,code,locals,ty,slot,tag,U.op(code,S.word(B.low(8n,tag)),slot))

def completed(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>,
              +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat, +tag: Nat, +writer: Y.Writer, +ptr: Nat, +m: Nat,
              calls: Y.Calls(E.fields(tag,slot),writer,ptr,m)) ->
  {machine(events,enabled,code,locals,ty,slot,tag,writer,10n,ptr,m) ==
   source(events,enabled,code,locals,ty,slot,tag) : S.Value}:
  +out = E.paths(code,B.low(8n,tag),slot,E.slow(writer,10n,code,tag,slot,ptr,m))
  +want = P.buffer(code,B.low(8n,tag) <> P.unsigned(slot))
  +goose = U.op(code,S.word(B.low(8n,tag)),slot)
  same = Equal.trans(S.Value,out,want,goose,E.written(writer,code,tag,slot,ptr,m,calls),
    Equal.sym(S.Value,goose,want,U.opcode(code,B.low(8n,tag),slot)))
  branch(enabled,events,code,locals,ty,slot,tag,writer,ptr,m,goose,same)
