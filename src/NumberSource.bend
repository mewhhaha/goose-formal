import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./NumberList.bend as N
import ./NumberWalk.bend as Walk

# The words that a type adds to the array: none for void, those of the
# element list for a tuple and the type itself otherwise.
def kinds(+void: Bool, +tuple: Bool, +inside: Bool, +same: S.Value, +list: S.Value, +scalar: S.Value) -> S.Value:
  S.choose(S.bit(inside),S.choose(S.bit(void),same,S.choose(S.bit(tuple),list,scalar)),S.Fault{})

def shape(+negative: Bool, +past: Bool, +inside: Bool, +void: Bool, +tuple: Bool, +same: S.Value, +list: S.Value, +scalar: S.Value) -> S.Value:
  S.choose(S.bit(negative),scalar,S.choose(S.bit(past),scalar,kinds(void,tuple,inside,same,list,scalar)))

def result(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  +row = S.row_at(types,id)
  +size = S.rows(types)
  shape(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,size)),Cmp.is_lt(Nat.cmp(id,size)),Cmp.is_eq(Nat.cmp(S.cell(row,0n),1n)),Cmp.is_eq(Nat.cmp(S.cell(row,0n),13n)),
    N.numbers(out),N.collect(1n+S.rows(rows),rows,10n,6n,S.cell(row,4n),out),N.numbers(N.with(out,id)))

# The same function with other code in place of the walk.
def plant(e: G.Expr, walk: G.Expr) -> G.Expr:
  match e:
    case G.Block{body}: G.Block{plant(body,walk)}
    case G.Let{slot,value,rest}: G.Let{slot,value,plant(rest,walk)}
    case G.If{test,G.Name{slot},no}: G.If{test,G.Name{slot},plant(no,walk)}
    case G.If{test,yes,no}: G.If{test,plant(yes,walk),no}
    case other: walk

def rounds(+rows: List<&2,List<&2,Nat>>) -> G.Expr:
  G.relay(1n+S.rows(rows),2n,6n,7n,Walk.test(),Walk.body())

def inputs(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) -> G.Env:
  G.Bind{1n,S.word(id),G.Bind{2n,N.numbers(out),G.Bind{0n,Walk.record(rows,types),G.EmptyEnv{}}}}

def class(+negative: Bool, +past: Bool, +inside: Bool, +kind: Nat) -> S.Value:
  S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),S.word(0n),S.within(inside,S.word(kind)))

def kind(+types: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  class(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Cmp.is_lt(Nat.cmp(id,S.rows(types))),S.cell(S.row_at(types,id),0n))

def first(+types: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  S.within(Cmp.is_lt(Nat.cmp(id,S.rows(types))),S.word(S.cell(S.row_at(types,id),4n)))

def scope(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) -> G.Env:
  G.Bind{6n,first(types,id),G.Bind{5n,kind(types,id),inputs(rows,types,out,id)}}

def around(+mode: S.Policy, +class: S.Value, +first: S.Value, +same: S.Value, +scalar: S.Value, +later: S.Value) -> S.Value:
  S.seq(class,S.choose(S.binary(S.Eq{},mode,class,S.word(1n)),same,S.choose(S.binary(S.Eq{},mode,class,S.word(13n)),S.seq(first,later),scalar)))

def reached(+walk: G.Expr, +rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat, +mode: S.Policy) ->
  {G.execute(plant(C.tree(),walk),inputs(rows,types,out,id),mode) ==
   around(mode,kind(types,id),first(types,id),N.numbers(out),N.numbers(N.with(out,id)),G.execute(walk,scope(rows,types,out,id),mode)) : S.Value}:
  {==}

def unrolled(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) ->
  {G.prepare(C.tree(),inputs(rows,types,out,id)) == plant(C.tree(),rounds(rows)) : G.Expr}:
  {==}

def evaluated(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat, +mode: S.Policy) ->
  {G.eval(C.tree(),inputs(rows,types,out,id),mode) == G.execute(plant(C.tree(),rounds(rows)),inputs(rows,types,out,id),mode) : S.Value}:
  +env = inputs(rows,types,out,id)
  %unrolled(rows,types,out,id) : {G.eval(C.tree(),env,mode) == G.execute(_,env,mode) : S.Value}
    {==}

# The decisions before the walk. The cursor is only known within the rows.
def decided(+negative: Bool, +past: Bool, +inside: Bool, +mode: S.Policy, +kind: Nat, +head: Nat, +same: S.Value, +scalar: S.Value, +later: S.Value, +list: S.Value,
            rest: {inside == True{} : Bool} -> {later == list : S.Value}) ->
  {around(mode,class(negative,past,inside,kind),S.within(inside,S.word(head)),same,scalar,later) ==
   shape(negative,past,inside,Cmp.is_eq(Nat.cmp(kind,1n)),Cmp.is_eq(Nat.cmp(kind,13n)),same,list,scalar) : S.Value}:
  match negative past inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}:
      %rest({==}) : {around(mode,S.word(kind),S.word(head),same,scalar,later) == kinds(Cmp.is_eq(Nat.cmp(kind,1n)),Cmp.is_eq(Nat.cmp(kind,13n)),True{},same,_,scalar) : S.Value}
        {==}

def located(+inside: Bool, +rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +head: Nat, +cursor: S.Value,
            +same: {cursor == S.within(inside,S.word(head)) : S.Value}, +here: {inside == True{} : Bool}) ->
  {N.frame(Walk.record(rows,types),N.numbers(out),cursor) == N.frame(Walk.record(rows,types),N.numbers(out),S.word(head)) : G.Env}:
  %Equal.sym(S.Value,cursor,S.within(inside,S.word(head)),same) : {N.frame(Walk.record(rows,types),N.numbers(out),_) == N.frame(Walk.record(rows,types),N.numbers(out),S.word(head)) : G.Env}
  %Equal.sym(Bool,inside,True{},here) : {N.frame(Walk.record(rows,types),N.numbers(out),S.within(_,S.word(head))) == N.frame(Walk.record(rows,types),N.numbers(out),S.word(head)) : G.Env}
    {==}

def meaning(+rows: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat, +mode: S.Policy) ->
  {G.eval(C.tree(),inputs(rows,types,out,id),mode) == result(rows,types,out,id) : S.Value}:
  +later = G.execute(rounds(rows),scope(rows,types,out,id),mode)
  +head = S.cell(S.row_at(types,id),4n)
  +inside = Cmp.is_lt(Nat.cmp(id,S.rows(types)))
  +middle = around(mode,kind(types,id),first(types,id),N.numbers(out),N.numbers(N.with(out,id)),later)
  N.joined(G.eval(C.tree(),inputs(rows,types,out,id),mode),G.execute(plant(C.tree(),rounds(rows)),inputs(rows,types,out,id),mode),result(rows,types,out,id),
    evaluated(rows,types,out,id,mode),
    N.joined(G.execute(plant(C.tree(),rounds(rows)),inputs(rows,types,out,id),mode),middle,result(rows,types,out,id),reached(rounds(rows),rows,types,out,id,mode),
      decided(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),inside,mode,S.cell(S.row_at(types,id),0n),head,N.numbers(out),N.numbers(N.with(out,id)),later,
        N.collect(1n+S.rows(rows),rows,10n,6n,head,out),
        here => Walk.collected(1n+S.rows(rows),scope(rows,types,out,id),rows,types,out,head,mode,located(inside,rows,types,out,head,first(types,id),{==},here)))))
