import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./ParserBounds.bend as P
import ./ParserLiteral.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V

def L.matches(data,rows,id,end,kinds,kind,half):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +p : S.Policy = S.Exact{}
  %Q.surface(data,rows,P.offset(id,1n),L.keyword(),P.safe(id,1n)) :
    {Model.run(data,rows,id,end,kinds,kind,half) ==
      S.predicate(L.test(L.current(kind,half),P.look(p,id,end,kinds,1n),_,P.look(p,id,end,kinds,2n))) :
      Maybe<&2,Bool>}
  {==}

def source(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),p) ==
   L.expression(p,data,rows,id,end,kinds,kind,half) : S.Value}:
  match p:
    case S.Exact{}:
      +p : S.Policy = S.Exact{}
      +base = C.inputs(data,rows,id,end,kinds,kind,half)
      %Q.target(p,data,rows,P.offset(id,1n),L.keyword(),base,P.safe(id,1n)) :
        {G.eval(C.tree(),base,p) ==
         L.test(L.current(kind,half),P.look(p,id,end,kinds,1n),_,P.look(p,id,end,kinds,2n)) : S.Value}
      {==}
    case S.Modulo{+m}:
      +p : S.Policy = S.Modulo{m}
      +base = C.inputs(data,rows,id,end,kinds,kind,half)
      %Q.target(p,data,rows,P.offset(id,1n),L.keyword(),base,True{}) :
        {G.eval(C.tree(),base,p) ==
         L.test(L.current(kind,half),P.look(p,id,end,kinds,1n),_,P.look(p,id,end,kinds,2n)) : S.Value}
      {==}

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {Model.run(data,rows,id,end,kinds,kind,half) ==
   S.predicate(G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{})) : Maybe<&2,Bool>}:
  +base = C.inputs(data,rows,id,end,kinds,kind,half)
  +value = L.expression(S.Exact{},data,rows,id,end,kinds,kind,half)
  %Equal.sym(S.Value,G.eval(C.tree(),base,S.Exact{}),value,source(S.Exact{},data,rows,id,end,kinds,kind,half)) :
    {Model.run(data,rows,id,end,kinds,kind,half) == S.predicate(_) : Maybe<&2,Bool>}
  L.matches(data,rows,id,end,kinds,kind,half)

def requirements(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
                 +kinds: List<&2,List<&2,Nat>>) -> S.Value:
  P.both(P.ahead(id,end,kinds),P.both(P.later(data,rows,id),P.reach(id,end,kinds,2n)))

def Gates(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
          +kinds: List<&2,List<&2,Nat>>) -> Type:
  {P.ahead(id,end,kinds) == S.bit(True{}) : S.Value} &
  {P.safe(id,1n) == True{} : Bool} &
  {P.later(data,rows,id) == S.bit(True{}) : S.Value} &
  {P.reach(id,end,kinds,2n) == S.bit(True{}) : S.Value}

def gates(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
          +kinds: List<&2,List<&2,Nat>>, +allowed: {requirements(data,rows,id,end,kinds) == S.bit(True{}) : S.Value}) ->
  Gates(data,rows,id,end,kinds):
  +i = P.offset(id,1n)
  +a = P.ahead(id,end,kinds)
  +b = P.later(data,rows,id)
  +d = P.reach(id,end,kinds,2n)
  +rest = P.both(b,d)
  +first = P.limit(P.safe(id,1n),i,end,S.rows(kinds),rest,allowed)
  +safe = P.permitted_sum(P.safe(id,1n),i,end,S.rows(kinds),rest,allowed)
  +tail = P.right(a,rest,first,allowed)
  +opened = P.open(data,rows,id,safe)
  +next : {b == S.bit(True{}) : S.Value} =
    %Equal.sym(S.Value,b,P.span(data,rows,i),opened) : {_ == S.bit(True{}) : S.Value}
    P.first(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))),Nat.is_lt(i,S.rows(rows)),
      S.row_at(rows,i),S.count(data),d,%opened : {P.both(_,d) == S.bit(True{}) : S.Value} tail)
  (first,safe,next,P.right(b,d,next,tail))


def done(+a: Bool, +b: Bool, +name: Bool, +c: Bool, +d: Bool) ->
  (&answer:Bool ->
    {S.predicate(S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),
       S.invert(S.bit(name))),S.bit(False{}),P.both(S.bit(c),S.bit(d)))) == Some{answer} : Maybe<&2,Bool>}):
  match a b name c:
    case True{} _ _ _: (False{},{==})
    case False{} True{} _ _: (False{},{==})
    case False{} False{} False{} _: (False{},{==})
    case False{} False{} True{} False{}: (False{},{==})
    case False{} False{} True{} True{}: (d,{==})

def total(+kind: Nat, +half: Bool, +next: Nat, +name: Bool, +last: Nat) ->
  (&answer:Bool ->
    {S.predicate(L.test(L.current(kind,half),S.word(next),S.bit(name),S.word(last))) == Some{answer} : Maybe<&2,Bool>}):
  match half:
    case True{}: (False{},{==})
    case False{}:
      done(Nat.is_ne(kind,69n),Nat.is_ne(next,1n),name,Nat.is_ne(last,36n),Nat.is_ne(last,13n))

def verified(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, proof: Gates(data,rows,id,end,kinds)) ->
  (&answer:Bool -> {Model.run(data,rows,id,end,kinds,kind,half) == Some{answer} : Maybe<&2,Bool>}):
  (first,safe,span,last) = proof
  +p : S.Policy = S.Exact{}
  +i = P.offset(id,1n)
  +j = P.offset(id,2n)
  +a = P.next(i,end,kinds)
  +b = P.next(j,end,kinds)
  +name = V.same(X.selected(data,rows,i),V.whole(L.keyword()))
  +text = P.query(p,data,rows,id,L.keyword())
  +look = P.look(p,id,end,kinds,2n)
  +v = L.current(kind,half)
  %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,id,end,kinds,kind,half),
    S.predicate(L.expression(p,data,rows,id,end,kinds,kind,half)),L.matches(data,rows,id,end,kinds,kind,half)) :
    (&answer:Bool -> {_ == Some{answer} : Maybe<&2,Bool>})
  %Equal.sym(S.Value,P.look(p,id,end,kinds,1n),S.word(a),P.load(P.safe(id,1n),i,end,kinds,first)) :
    (&answer:Bool -> {S.predicate(L.test(v,_,text,look)) == Some{answer} : Maybe<&2,Bool>})
  %Equal.sym(S.Value,text,S.bit(name),P.name(data,rows,id,L.keyword(),safe,span)) :
    (&answer:Bool -> {S.predicate(L.test(v,S.word(a),_,look)) == Some{answer} : Maybe<&2,Bool>})
  %Equal.sym(S.Value,look,S.word(b),P.load(P.safe(id,2n),j,end,kinds,last)) :
    (&answer:Bool -> {S.predicate(L.test(v,S.word(a),S.bit(name),_)) == Some{answer} : Maybe<&2,Bool>})
  total(kind,half,a,name,b)

def Safety.total(data,rows,id,end,kinds,kind,half,allowed):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  verified(data,rows,id,end,kinds,kind,half,gates(data,rows,id,end,kinds,allowed))

def Safety.satisfiable():
  (Nil{},Nil{},0n,0n,Nil{},1n,False{},{==})
