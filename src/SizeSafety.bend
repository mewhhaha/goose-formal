import Base
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./SizeGraph.bend as A
import ./SizeBounds.bend as B
import ./Signed.bend as Z

def publish(+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: D.Class,
            ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  U.Good(D.write(i,D.Sized{a,ys})):
  U.inside(ys,i,D.Sized{a,D.changed(ys,i,a)},D.Failed{},ok,Unit{})

def root(+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: D.Class,+none: Bool,
         +key: Bool,+active: Bool,+inside: Bool,+value: Bool,
         bound: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}, here: {key == True{} : Bool},
         node: {Bool.or(Bool.not(active),inside) == True{} : Bool}) ->
  U.Good(D.write(i,Bool.pick(D.Reply,none,D.Sized{a,ys},
    Bool.pick(D.Reply,key,Bool.pick(D.Reply,active,Bool.pick(D.Reply,inside,
      D.Sized{Bool.pick(D.Class,value,D.Class2{},a),ys},D.Failed{}),D.Sized{a,ys}),D.Failed{})))):
  match none key active inside:
    case True{} _ _ _: publish(ys,i,a,bound)
    case False{} False{} _ _: U.impossible(Empty,here)
    case False{} True{} False{} _: publish(ys,i,a,bound)
    case False{} True{} True{} False{}: U.impossible(Empty,node)
    case False{} True{} True{} True{}: publish(ys,i,Bool.pick(D.Class,value,D.Class2{},a),bound)

# The final child may have updated the receiver. Recheck the root
# and its declaration using the preserved graph condition.
def finish(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+j: D.Cursor,+a: D.Class,+r: D.Reply,
           +done: {U.answer(s,xs,ys,j,a) == r : D.Reply},pass: U.Good(r),
           +sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
           ok: U.safe(S.Query{s},xs,ys,D.At{i})) ->
  U.Good(D.write(i,D.override(xs,i,r))):
  match r:
    case D.Failed{}: match pass:
    case D.Sized{+c,+zs}:
      +op : A.Change = A.Run{s,S.Exact{},j,a}
      +kept = A.after(S.Query{s},op,xs,ys,zs,c,D.At{i},done,ok)
      +checked = B.ready(s,xs,zs,i,sign,kept)
      +bound = B.inside(s,xs,zs,i,checked)
      +row = S.row_at(zs,i)
      +d = S.cell(row,3n)
      root(zs,i,c,Nat.is_eq(D.size(c),0n),Nat.is_lt(i,S.rows(zs)),B.active(row),
        Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)),bound,bound,B.declaration(s,xs,zs,i,checked))

def compute(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +kind: D.Decision,ih: U.Total(s,xs),
            +sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
            +ok: U.safe(S.Query{s},xs,ys,D.At{i}),used: B.Uses(A.start(xs,S.row_at(ys,i)),kind)) ->
  U.Good(D.write(i,D.decide(xs,ys,i,kind,+j => +a => U.answer(s,xs,ys,j,a)))):
  match kind:
    case D.Direct{+c}:
      publish(ys,i,c,B.inside(s,xs,ys,i,B.ready(s,xs,ys,i,sign,ok)))
    case D.Fields{+j,+a}:
      +valid = B.permitted(s,xs,ys,i,j,B.ready(s,xs,ys,i,sign,ok),used)
      finish(s,xs,ys,i,j,a,U.answer(s,xs,ys,j,a),{==},ih(ys,j,a,valid),sign,ok)

def cached(+ys: List<&2,List<&2,Nat>>,+i: Nat,+hit: Maybe<&2,D.Class>,+r: D.Reply,
           ok: U.Good(D.write(i,r))) -> U.Good(D.select(hit,ys,i,r)):
  match hit:
    case None{}: ok
    case Some{c}: Unit{}

def choose(+a: Bool,+b: Bool,+value: D.Reply,x: {a == True{} : Bool},y: {b == True{} : Bool},
           pass: U.Good(value)) -> U.Good(Bool.pick(D.Reply,Bool.and(a,b),value,D.Failed{})):
  %Equal.sym(Bool,a,True{},x) :
    U.Good(Bool.pick(D.Reply,Bool.and(_,b),value,D.Failed{}))
  %Equal.sym(Bool,b,True{},y) :
    U.Good(Bool.pick(D.Reply,_,value,D.Failed{}))
  pass

def query(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+negative: Bool,
          ih: U.Total(s,xs),+sign: {Cmp.is_lt(Z.compare(i,0n)) == negative : Bool},
          +ok: U.safe(S.Query{s},xs,ys,D.At{i})) ->
  U.Good(Bool.pick(D.Reply,negative,D.Sized{D.Class0{},ys},
    Bool.pick(D.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),
      D.select(D.lookup(ys,i),ys,i,D.decide(xs,ys,i,D.choose(xs,S.row_at(ys,i)),
        +j => +a => U.answer(s,xs,ys,j,a))),D.Failed{}))):
  match negative:
    case True{}: Unit{}
    case False{}:
      +row = S.row_at(ys,i)
      +kind = D.choose(xs,row)
      +r = D.decide(xs,ys,i,kind,+j => +a => U.answer(s,xs,ys,j,a))
      +found = D.lookup(ys,i)
      +ready = B.ready(s,xs,ys,i,sign,ok)
      choose(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i),D.select(found,ys,i,r),
        B.inside(s,xs,ys,i,ready),B.width(i,B.narrow(s,xs,ys,i,ready)),
        cached(ys,i,found,r,compute(s,xs,ys,i,kind,ih,sign,ok,B.chosen(xs,row))))

def enter(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ih: U.Total(s,xs),
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class,ok: U.safe(S.Query{s},xs,ys,at)) ->
  U.Good(U.answer(S.Query{s},xs,ys,at,a)):
  match at:
    case D.At{+i}: query(s,xs,ys,i,Cmp.is_lt(Z.compare(i,0n)),ih,{==},ok)
    case D.NoFields{}: U.impossible(Empty,ok)
    case D.Outside{}: U.impossible(Empty,ok)

def total(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> U.Total(s,xs):
  match s:
    case S.Exhausted{}: +ys => +at => +a => ok => U.impossible(Empty,ok)
    case S.NoChild{}: +ys => +at => +a => ok => U.impossible(Empty,ok)
    case S.Query{+fields}:
      +ys => +at => +a => ok => enter(fields,xs,total(fields,xs),ys,at,a,ok)
    case S.Visit{+sub,+rest}:
      +ys => +at => +a => ok => U.visit(sub,rest,xs,total(sub,xs),total(rest,xs),ys,at,a,ok)
