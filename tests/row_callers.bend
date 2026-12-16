import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Model.bend as New
import ./LAWS.bend as L
import ./PROOF.bend as NodeProof
import ./IntegerNode.bend as I
import ./BooleanNode.bend as F

# Replace only the leading i64 of the row returned by new_node. Keep
# every old row and all other columns, including symbolic i32 defaults.
def replace(+xs: List<&2,List<&2,Nat>>, +tail: List<&2,S.Cell>, +v: Nat) ->
  {S.set_row(S.extend_cells(xs,S.Scalar{0n} <> tail),S.rows(xs),0n,v) ==
   S.table(S.extend_cells(xs,S.Scalar{v} <> tail)) : S.Value}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      %replace(t,tail,v) :
        {S.prepend_row(h,S.set_row(S.extend_cells(t,S.Scalar{0n} <> tail),S.rows(t),0n,v)) ==
         S.prepend_row(h,_) : S.Value}
      {==}

def fields(k: Nat, t: Nat) -> List<&2,S.Cell>:
  +none : S.Cell = S.Ones{32n}
  [S.Scalar{0n},S.Scalar{k},S.Scalar{B.low(32n,t)},none,none,none,none,none,none,none,none,none,none]

def result(+xs: List<&2,List<&2,Nat>>, k: Nat, t: Nat, v: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(xs,S.Scalar{v} <> fields(k,t))}}}

def finish(+i: S.Value, owner: S.Value, table: S.Value, strict: Bool) -> S.Value:
  S.stage(strict,S.update(table,owner,4n),+p => S.apply(~S.pair,i,S.member(p,4n)))

def write(xs: List<&2,List<&2,Nat>>, +v: Nat, strict: Bool, call: S.Value) -> S.Value:
  S.bind(call,+out =>
    S.chain(S.update(S.second(out),S.put(4n,S.table(xs),S.blank()),4n),+p =>
      S.bind(S.first(out),+i => finish(i,p,
        S.apply(~S.revise,S.member(p,4n),S.apply(~S.pair,i,S.apply(~S.pair,S.word(0n),S.word(v)))),strict))))

def done(+i: Nat, old: List<&2,List<&2,Nat>>, +rows: List<&2,List<&2,Nat>>, strict: Bool) ->
  {finish(S.word(i),S.put(4n,S.table(old),S.blank()),S.table(rows),strict) ==
   S.Good{S.Pair{S.Word{i},S.Table{rows}}} : S.Value}:
  match strict:
    case True{}: {==}
    case False{}: {==}

def changed(+xs: List<&2,List<&2,Nat>>, +k: Nat, +t: Nat, +v: Nat, +strict: Bool) ->
  {write(xs,v,strict,result(xs,k,t,0n)) == result(xs,k,t,v) : S.Value}:
  +cells = fields(k,t)
  +rows = S.extend_cells(xs,S.Scalar{0n} <> cells)
  %Equal.sym(S.Value,S.set_row(rows,S.rows(xs),0n,v),
             S.table(S.extend_cells(xs,S.Scalar{v} <> cells)),replace(xs,cells,v)) :
    {finish(S.word(S.rows(xs)),S.put(4n,S.table(rows),S.blank()),_,strict) == result(xs,k,t,v) : S.Value}
  done(S.rows(xs),rows,S.extend_cells(xs,S.Scalar{v} <> cells),strict)

# Use exactly the verified callee's entry condition and contract.
def integer(+xs: List<&2,List<&2,Nat>>, +v: Nat, +t: Nat,
            ok: {G.eval(Requires.entry(),C.inputs(xs,12n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {I.run(xs,v,t) == result(xs,12n,t,v) : S.Value}:
  %Equal.sym(S.Value,New.run(xs,12n,t),S.Good{L.inserted(xs,12n,t)},L.append_node(xs,12n,t,ok)) :
    {write(xs,v,True{},_) == result(xs,12n,t,v) : S.Value}
  changed(xs,12n,t,v,True{})

def boolean(+xs: List<&2,List<&2,Nat>>, +v: Bool, +t: Nat,
            ok: {G.eval(Requires.entry(),C.inputs(xs,15n,t),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {F.run(xs,v,t) == result(xs,15n,t,Bool.pick(Nat,v,1n,0n)) : S.Value}:
  match v:
    case True{}:
      %Equal.sym(S.Value,New.run(xs,15n,t),S.Good{L.inserted(xs,15n,t)},L.append_node(xs,15n,t,ok)) :
        {write(xs,1n,False{},_) == result(xs,15n,t,1n) : S.Value}
      changed(xs,15n,t,1n,False{})
    case False{}:
      %Equal.sym(S.Value,New.run(xs,15n,t),S.Good{L.inserted(xs,15n,t)},L.append_node(xs,15n,t,ok)) :
        {S.bind(_,+out => S.chain(S.update(S.second(out),S.put(4n,S.table(xs),S.blank()),4n),+p =>
          S.bind(S.first(out),+i => S.bind(p,+q => S.apply(~S.pair,i,S.member(q,4n)))))) == result(xs,15n,t,0n) : S.Value}
      {==}
