import Base
import ./Capture.bend as C
import ./Contracts.bend as Q
import ./Goose.bend as G
import ./ListLinks.bend as L
import ./MarkTail.bend as K
import ./MemoRows.bend as M
import ./Refine.bend as F
import ./Requires.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./VisitAgreement.bend as A

# The model, the source and the source with an entry check on every
# setter call share one shape. The answer and the receiver of the
# recursive call are bound once, before the setter runs.
def guard(checked: Bool, +j: Nat, +o: S.Value, +p: S.Policy, +v: S.Value) -> S.Value:
  Bool.pick(S.Value,checked,S.choose(S.binary(S.Lt{},p,S.word(j),S.length(S.member(o,1n))),v,S.Fault{}),v)

def set(+checked: Bool, +j: Nat, +p: S.Policy, +o: S.Value, +b: S.Value) -> S.Value:
  +word = S.choose(b,S.word(2n),S.word(1n))
  S.seq(o,S.seq(b,guard(checked,j,o,p,S.seq(word,S.chain(S.seq(o,S.seq(word,
    guard(checked,j,o,p,S.update(S.apply(~S.revise,S.member(o,1n),S.apply(~S.pair,S.word(j),
      S.apply(~S.pair,S.word(1n),word))),o,1n)))),+q => S.apply(~S.pair,b,q))))))

def done(+checked: Bool, +j: Nat, +p: S.Policy, +v: S.Value) -> S.Value:
  S.seq(S.second(v),set(checked,j,p,S.second(v),S.first(v)))

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{K.owner(xs,ys)}

def pick(b: Bool, x: S.Value, y: S.Value) -> S.Value:
  S.choose(S.bit(b),x,y)

def shape(+w: S.Value, +v: S.Value, +p: S.Policy, +o: S.Value, none: S.Value, f: @+v:S.Value -> S.Value) -> S.Value:
  S.seq(w,S.choose(S.binary(S.Ne{},p,w,S.word(0n)),S.apply(~S.pair,S.binary(S.Eq{},p,w,S.word(2n)),o),
    S.seq(v,S.choose(S.binary(S.SignedLt{},p,v,S.word(0n)),none,f(v)))))

def front(+b: Bool, +p: S.Policy, +old: Nat, +node: Nat, +o: S.Atom, +none: S.Value, -f: @+v:S.Value -> S.Value) ->
  {shape(S.within(b,S.word(old)),S.within(b,S.word(node)),p,S.Good{o},none,f) ==
   S.within(b,pick(Bool.not(Nat.is_eq(old,0n)),S.Good{S.Pair{S.Bit{Nat.is_eq(old,2n)},o}},
     pick(Cmp.is_lt(Z.compare(node,0n)),none,f(S.word(node))))) : S.Value}:
  match b p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} _: {==}

# The second link is read before the test and before any recursive
# call. The tail is evaluated only for a link that is not negative.
def follow(+v: S.Value, +p: S.Policy, +empty: S.Value, tail: @+v:S.Value -> S.Value, +checked: Bool, +j: Nat) -> S.Value:
  S.seq(v,S.chain(S.choose(S.binary(S.SignedLt{},p,v,S.word(0n)),empty,tail(v)),+r => done(checked,j,p,r)))

def second_link(+a: Bool, +p: S.Policy, +next: Nat, +empty: S.Value, -tail: @+v:S.Value -> S.Value, +checked: Bool, +j: Nat) ->
  {follow(S.within(a,S.word(next)),p,empty,tail,checked,j) ==
   S.within(a,S.chain(pick(Cmp.is_lt(Z.compare(next,0n)),empty,tail(S.word(next))),+r => done(checked,j,p,r))) : S.Value}:
  match a p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} _: {==}

def chosen(+b: Bool, +xs: List<&2,List<&2,Nat>>, +x: K.Reply, +y: K.Reply) ->
  {pick(b,K.value(xs,x),K.value(xs,y)) == K.value(xs,Bool.pick(K.Reply,b,x,y)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def wrote(+b: Bool, +checked: Bool, +r: Bool, +u: S.Value) -> S.Value:
  +body = S.chain(Bool.pick(S.Value,checked,pick(b,u,S.Fault{}),u),+q => S.apply(~S.pair,S.bit(r),q))
  Bool.pick(S.Value,checked,pick(b,body,S.Fault{}),body)

def unfold(+checked: Bool, +p: S.Policy, +r: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +j: Nat) ->
  {set(checked,j,p,record(xs,zs),S.bit(r)) ==
   wrote(Nat.is_lt(j,S.rows(zs)),checked,r,S.update(S.set_row(zs,j,1n,K.code(r)),record(xs,zs),1n)) : S.Value}:
  match checked p r:
    case True{} S.Exact{} True{}: {==}
    case True{} S.Exact{} False{}: {==}
    case True{} S.Modulo{m} True{}: {==}
    case True{} S.Modulo{m} False{}: {==}
    case False{} _ True{}: {==}
    case False{} _ False{}: {==}

def across(+b: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ws: List<&2,List<&2,Nat>>) ->
  {S.update(S.within(b,S.table(ws)),record(xs,zs),1n) == S.within(b,record(xs,ws)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The checks repeat the bound that the store itself needs.
def accepted(+b: Bool, +checked: Bool, +r: Bool, +xs: List<&2,List<&2,Nat>>, +ws: List<&2,List<&2,Nat>>) ->
  {wrote(b,checked,r,S.within(b,record(xs,ws))) == S.within(b,K.value(xs,K.Found{r,ws})) : S.Value}:
  match b checked:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def Sized(r: K.Reply, size: Nat) -> Type:
  match r:
    case K.Failed{}: Unit
    case K.Found{_,ys}: {S.rows(ys) == size : Nat}

def store(+checked: Bool, +p: S.Policy, +r: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +j: Nat,
          +size: Nat, sized: {S.rows(zs) == size : Nat}) ->
  {set(checked,j,p,record(xs,zs),S.bit(r)) == S.within(Nat.is_lt(j,size),K.value(xs,K.cached(r,zs,j))) : S.Value}:
  +b = Nat.is_lt(j,S.rows(zs))
  +ws = S.replaced(zs,j,1n,K.code(r))
  +here = set(checked,j,p,record(xs,zs),S.bit(r))
  %sized : {here == S.within(Nat.is_lt(j,_),K.value(xs,K.cached(r,zs,j))) : S.Value}
  %accepted(b,checked,r,xs,ws) : {here == _ : S.Value}
  %across(b,xs,zs,ws) : {here == wrote(b,checked,r,_) : S.Value}
  %L.edit(zs,j,1n,K.code(r)) : {here == wrote(b,checked,r,S.update(_,record(xs,zs),1n)) : S.Value}
  unfold(checked,p,r,xs,zs,j)

def nothing(+b: Bool) -> {S.Fault{} == S.within(b,S.Fault{}) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def finish(r: K.Reply, +checked: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +j: Nat, +size: Nat, sized: Sized(r,size)) ->
  {S.chain(K.value(xs,r),+v => done(checked,j,p,v)) ==
   S.within(Nat.is_lt(j,size),K.value(xs,K.publish(r,j))) : S.Value}:
  match r:
    case K.Failed{}: nothing(Nat.is_lt(j,size))
    case K.Found{+b,+zs}: store(checked,p,b,xs,zs,j,size,sized)

def gather(+b: Bool, +fresh: Bool, +first: Bool, +a: Bool, +xs: List<&2,List<&2,Nat>>, +hit: K.Reply, +none: K.Reply,
           +tail: K.Reply) ->
  {S.within(b,pick(Bool.not(fresh),K.value(xs,hit),pick(first,S.within(b,K.value(xs,none)),
     S.within(a,S.within(b,K.value(xs,tail)))))) ==
   K.value(xs,K.inside(b,Bool.pick(K.Reply,fresh,Bool.pick(K.Reply,first,none,K.inside(a,tail)),hit))) : S.Value}:
  match b fresh first a:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} True{} _: {==}
    case True{} True{} False{} True{}: {==}
    case True{} True{} False{} False{}: {==}

# Every write keeps the number of rows, so the bound tested at the
# start of a visit still holds when its answer is cached.
def published(r: K.Reply, +j: Nat, +size: Nat, sized: Sized(r,size)) -> Sized(K.publish(r,j),size):
  match r:
    case K.Failed{}: Unit{}
    case K.Found{+b,+zs}: Equal.trans(Nat,S.rows(S.replaced(zs,j,1n,K.code(b))),S.rows(zs),size,M.length(zs,j,1n,K.code(b)),sized)

def rounded(+b: Bool, +fresh: Bool, +hit: K.Reply, +first: Bool, +none: K.Reply, +a: Bool, +second: Bool, +empty: K.Reply,
            +tail: K.Reply, +j: Nat, +size: Nat, x: Sized(hit,size), y: Sized(none,size), z: Sized(empty,size), w: Sized(tail,size)) ->
  Sized(K.round(b,fresh,hit,first,none,a,second,empty,tail,j),size):
  match b fresh first a second:
    case False{} _ _ _ _: Unit{}
    case True{} False{} _ _ _: x
    case True{} True{} True{} _ _: y
    case True{} True{} False{} False{} _: Unit{}
    case True{} True{} False{} True{} True{}: published(empty,j,size,z)
    case True{} True{} False{} True{} False{}: published(tail,j,size,w)

def kept(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> Sized(K.search(n,xs,ys,j),S.rows(ys)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +old = K.cell(ys,j,1n)
      +node = K.cell(ys,j,0n)
      +next = K.cell(xs,node,1n)
      +size = S.rows(ys)
      rounded(Nat.is_lt(j,size),Nat.is_eq(old,0n),K.Found{Nat.is_eq(old,2n),ys},Cmp.is_lt(Z.compare(node,0n)),
        K.cached(True{},ys,j),Nat.is_lt(node,S.rows(xs)),Cmp.is_lt(Z.compare(next,0n)),K.Found{True{},ys},
        K.search(k,xs,ys,next),j,size,{==},published(K.Found{True{},ys},j,size,{==}),{==},kept(k,xs,ys,next))

def picked(+b: Bool, +x: K.Reply, +y: K.Reply, +size: Nat, one: Sized(x,size), two: Sized(y,size)) -> Sized(Bool.pick(K.Reply,b,x,y),size):
  match b:
    case True{}: one
    case False{}: two

def load(+xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,v,S.word(1n)))

def visit(+checked: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat,
          tail: @+v:S.Value -> S.Value) -> S.Value:
  +b = Nat.is_lt(j,S.rows(ys))
  shape(S.within(b,S.word(K.cell(ys,j,1n))),S.within(b,S.word(K.cell(ys,j,0n))),p,record(xs,ys),
    set(checked,j,p,record(xs,ys),S.bit(True{})),
    +v => follow(load(xs,v),p,K.value(xs,K.Found{True{},ys}),tail,checked,j))

# One level of the recursion. The hypothesis covers only the call that
# is made. A negative or missing link never reaches it.
def turn(+checked: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat,
         -tail: @+v:S.Value -> S.Value, +r: K.Reply,
         more: {tail(S.word(K.cell(xs,K.cell(ys,j,0n),1n))) == K.value(xs,r) : S.Value}, sized: Sized(r,S.rows(ys))) ->
  {visit(checked,p,xs,ys,j,tail) ==
   K.value(xs,K.round(Nat.is_lt(j,S.rows(ys)),Nat.is_eq(K.cell(ys,j,1n),0n),K.Found{Nat.is_eq(K.cell(ys,j,1n),2n),ys},
     Cmp.is_lt(Z.compare(K.cell(ys,j,0n),0n)),K.cached(True{},ys,j),Nat.is_lt(K.cell(ys,j,0n),S.rows(xs)),
     Cmp.is_lt(Z.compare(K.cell(xs,K.cell(ys,j,0n),1n),0n)),K.Found{True{},ys},r,j)) : S.Value}:
  +size = S.rows(ys)
  +old = K.cell(ys,j,1n)
  +node = K.cell(ys,j,0n)
  +next = K.cell(xs,node,1n)
  +b = Nat.is_lt(j,size)
  +a = Nat.is_lt(node,S.rows(xs))
  +fresh = Nat.is_eq(old,0n)
  +first = Cmp.is_lt(Z.compare(node,0n))
  +second = Cmp.is_lt(Z.compare(next,0n))
  +empty : K.Reply = K.Found{True{},ys}
  +hit : K.Reply = K.Found{Nat.is_eq(old,2n),ys}
  +none = K.cached(True{},ys,j)
  +reply = Bool.pick(K.Reply,second,empty,r)
  +last = K.publish(reply,j)
  %gather(b,fresh,first,a,xs,hit,none,last) : {visit(checked,p,xs,ys,j,tail) == _ : S.Value}
  %finish(reply,checked,p,xs,j,size,picked(second,empty,r,size,{==},sized)) :
    {visit(checked,p,xs,ys,j,tail) ==
     S.within(b,pick(Bool.not(fresh),K.value(xs,hit),pick(first,S.within(b,K.value(xs,none)),S.within(a,_)))) : S.Value}
  %store(checked,p,True{},xs,ys,j,size,{==}) :
    {visit(checked,p,xs,ys,j,tail) ==
     S.within(b,pick(Bool.not(fresh),K.value(xs,hit),pick(first,_,
       S.within(a,S.chain(K.value(xs,reply),+v => done(checked,j,p,v)))))) : S.Value}
  %chosen(second,xs,empty,r) :
    {visit(checked,p,xs,ys,j,tail) ==
     S.within(b,pick(Bool.not(fresh),K.value(xs,hit),pick(first,set(checked,j,p,record(xs,ys),S.bit(True{})),
       S.within(a,S.chain(_,+v => done(checked,j,p,v)))))) : S.Value}
  %more :
    {visit(checked,p,xs,ys,j,tail) ==
     S.within(b,pick(Bool.not(fresh),K.value(xs,hit),pick(first,set(checked,j,p,record(xs,ys),S.bit(True{})),
       S.within(a,S.chain(pick(second,K.value(xs,empty),_),+v => done(checked,j,p,v)))))) : S.Value}
  %second_link(a,p,next,K.value(xs,empty),tail,checked,j) :
    {visit(checked,p,xs,ys,j,tail) ==
     S.within(b,pick(Bool.not(fresh),K.value(xs,hit),pick(first,set(checked,j,p,record(xs,ys),S.bit(True{})),_))) : S.Value}
  front(b,p,old,node,K.owner(xs,ys),set(checked,j,p,record(xs,ys),S.bit(True{})),
    +v => follow(load(xs,v),p,K.value(xs,empty),tail,checked,j))

# The recursion is the captured function itself, or the first call that
# another function makes. A checked call tests its condition first.
def recursion(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.Ranked{r,k,l,x}}: G.Ranked{r,k,l,x}
    case G.Block{G.Return{G.Let{_,G.Share{G.Call{_,G.Let{_,_,G.Let{_,_,G.Block{x}}}}},_}}}: x
    case G.Block{G.Return{G.Let{_,G.Share{G.Call{_,G.Let{_,_,G.Let{_,_,G.If{_,G.Block{x},_}}}}},_}}}: x
    case _: G.Abort{}

def level(t: G.Expr) -> G.Expr:
  match t:
    case G.Ranked{_,_,_,x}: x
    case _: G.Abort{}

def whole(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,Q.enforce(C.tree(),E.rules()),C.tree())

def tree(checked: Bool) -> G.Expr:
  level(recursion(whole(checked)))

# The symbols of one captured copy are numbered from its receiver.
def receiver(t: G.Expr) -> Nat:
  match t:
    case G.Ranked{r,_,_,_}: r
    case _: 0n

def slot(k: Nat) -> Nat:
  Nat.add(k,receiver(recursion(C.tree())))

# Inside another function the recursive call has to meet the entry
# condition of the recursion again. The condition is part of the text.
def gated(t: G.Expr) -> Bool:
  match t:
    case G.Let{_,_,G.If{_,_,G.Let{_,_,G.If{_,_,G.Let{_,_,G.Return{G.Let{_,G.Share{G.If{_,_,G.Call{_,G.Let{_,_,G.Let{_,_,G.If{_,_,_}}}}}},_}}}}}}}: True{}
    case _: False{}

def allowed(p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, v: S.Value) -> S.Value:
  +p = p
  +size = S.word(S.rows(ys))
  S.binary(S.And{},p,S.binary(S.And{},p,S.bit(S.descending(ys,0n,0n,False{})),S.bit(S.descending(xs,0n,1n,False{}))),
    S.binary(S.And{},p,S.binary(S.Le{},p,size,S.word(S.rows(xs))),S.binary(S.Lt{},p,v,size)))

def gate(g: Bool, p: S.Policy, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, v: S.Value, +x: S.Value) -> S.Value:
  Bool.pick(S.Value,g,S.choose(allowed(p,xs,ys,v),x,S.Fault{}),x)

def fits(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat) -> Bool:
  Bool.and(Bool.and(S.descending(ys,0n,0n,False{}),S.descending(xs,0n,1n,False{})),
    Bool.and(Nat.is_le(S.rows(ys),S.rows(xs)),Nat.is_lt(i,S.rows(ys))))

def limited(g: Bool, ok: Bool, r: K.Reply) -> K.Reply:
  Bool.pick(K.Reply,Bool.or(Bool.not(g),ok),r,K.Failed{})

# The search with that test in front of every recursive call.
def asked(n: Nat, +g: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> K.Reply:
  match n:
    case 0n: K.Failed{}
    case 1n+k:
      +old = K.cell(ys,i,1n)
      +node = K.cell(ys,i,0n)
      +next = K.cell(xs,node,1n)
      K.round(Nat.is_lt(i,S.rows(ys)),Nat.is_eq(old,0n),K.Found{Nat.is_eq(old,2n),ys},Cmp.is_lt(Z.compare(node,0n)),K.cached(True{},ys,i),
        Nat.is_lt(node,S.rows(xs)),Cmp.is_lt(Z.compare(next,0n)),K.Found{True{},ys},limited(g,fits(xs,ys,next),asked(k,g,xs,ys,next)),i)

def free(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> {asked(n,False{},xs,ys,i) == K.search(n,xs,ys,i) : K.Reply}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +old = K.cell(ys,i,1n)
      +node = K.cell(ys,i,0n)
      +next = K.cell(xs,node,1n)
      %free(k,xs,ys,next) : {asked(1n+k,False{},xs,ys,i) == K.round(Nat.is_lt(i,S.rows(ys)),Nat.is_eq(old,0n),K.Found{Nat.is_eq(old,2n),ys},
        Cmp.is_lt(Z.compare(node,0n)),K.cached(True{},ys,i),Nat.is_lt(node,S.rows(xs)),Cmp.is_lt(Z.compare(next,0n)),K.Found{True{},ys},_,i) : K.Reply}
      {==}

def bounded(+g: Bool, +ok: Bool, +r: K.Reply, +size: Nat, sized: Sized(r,size)) -> Sized(limited(g,ok,r),size):
  match g ok:
    case False{} _: sized
    case True{} True{}: sized
    case True{} False{}: Unit{}

def held(n: Nat, +g: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> Sized(asked(n,g,xs,ys,j),S.rows(ys)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +old = K.cell(ys,j,1n)
      +node = K.cell(ys,j,0n)
      +next = K.cell(xs,node,1n)
      +size = S.rows(ys)
      rounded(Nat.is_lt(j,size),Nat.is_eq(old,0n),K.Found{Nat.is_eq(old,2n),ys},Cmp.is_lt(Z.compare(node,0n)),
        K.cached(True{},ys,j),Nat.is_lt(node,S.rows(xs)),Cmp.is_lt(Z.compare(next,0n)),K.Found{True{},ys},
        limited(g,fits(xs,ys,next),asked(k,g,xs,ys,next)),j,size,{==},published(K.Found{True{},ys},j,size,{==}),{==},
        bounded(g,fits(xs,ys,next),asked(k,g,xs,ys,next),size,held(k,g,xs,ys,next)))

def tested(+p: S.Policy, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +xs: List<&2,List<&2,Nat>>, +r: K.Reply) ->
  {S.choose(S.binary(S.And{},p,S.binary(S.And{},p,S.bit(a),S.bit(b)),S.binary(S.And{},p,S.bit(c),S.bit(d))),K.value(xs,r),S.Fault{}) ==
   K.value(xs,limited(True{},Bool.and(Bool.and(a,b),Bool.and(c,d)),r)) : S.Value}:
  match p a b c d:
    case S.Exact{} True{} True{} True{} True{}: {==}
    case S.Exact{} True{} True{} True{} False{}: {==}
    case S.Exact{} True{} True{} False{} _: {==}
    case S.Exact{} True{} False{} _ _: {==}
    case S.Exact{} False{} _ _ _: {==}
    case S.Modulo{_} True{} True{} True{} True{}: {==}
    case S.Modulo{_} True{} True{} True{} False{}: {==}
    case S.Modulo{_} True{} True{} False{} _: {==}
    case S.Modulo{_} True{} False{} _ _: {==}
    case S.Modulo{_} False{} _ _ _: {==}

def sized(+p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {allowed(p,xs,ys,S.word(i)) == S.binary(S.And{},p,S.binary(S.And{},p,S.bit(S.descending(ys,0n,0n,False{})),S.bit(S.descending(xs,0n,1n,False{}))),
    S.binary(S.And{},p,S.bit(Nat.is_le(S.rows(ys),S.rows(xs))),S.bit(Nat.is_lt(i,S.rows(ys))))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def gates(+g: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +x: S.Value, +r: K.Reply,
          same: {x == K.value(xs,r) : S.Value}) ->
  {gate(g,p,xs,ys,S.word(i),x) == K.value(xs,limited(g,fits(xs,ys,i),r)) : S.Value}:
  match g:
    case False{}: same
    case True{}:
      %Equal.sym(S.Value,x,K.value(xs,r),same) : {gate(True{},p,xs,ys,S.word(i),_) == K.value(xs,limited(True{},fits(xs,ys,i),r)) : S.Value}
      +a = S.descending(ys,0n,0n,False{})
      +b = S.descending(xs,0n,1n,False{})
      +c = Nat.is_le(S.rows(ys),S.rows(xs))
      +d = Nat.is_lt(i,S.rows(ys))
      %Equal.sym(S.Value,allowed(p,xs,ys,S.word(i)),S.binary(S.And{},p,S.binary(S.And{},p,S.bit(a),S.bit(b)),S.binary(S.And{},p,S.bit(c),S.bit(d))),
          sized(p,xs,ys,i)) : {S.choose(_,K.value(xs,r),S.Fault{}) == K.value(xs,limited(True{},fits(xs,ys,i),r)) : S.Value}
      tested(p,a,b,c,d,xs,r)

def scope(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, j: S.Value, env: G.Env) -> G.Env:
  G.Bind{slot(1n),j,G.Bind{slot(0n),record(xs,ys),env}}

# Every column read so far is still bound when the call is made.
def frame(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +v: S.Value, +env: G.Env) -> G.Env:
  +b = Nat.is_lt(j,S.rows(ys))
  scope(xs,ys,v,G.Bind{slot(11n),v,G.Bind{slot(3n),S.within(b,S.word(K.cell(ys,j,0n))),
    G.Bind{slot(2n),S.within(b,S.word(K.cell(ys,j,1n))),scope(xs,ys,S.word(j),env)}}})

def run(n: Nat, links: Nat, checked: Bool, +env: G.Env, +p: S.Policy) -> S.Value:
  G.execute(G.descend(n,links,tree(checked)),env,p)

def next(+k: Nat, +links: Nat, +checked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +env: G.Env, +p: S.Policy, +v: S.Value) -> S.Value:
  S.seq(v,gate(gated(tree(checked)),p,xs,ys,v,run(k,links,checked,frame(xs,ys,j,v,env),p)))

def expand(+k: Nat, +links: Nat, +checked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +env: G.Env, +p: S.Policy) ->
  {run(1n+k,links,checked,scope(xs,ys,S.word(j),env),p) ==
   visit(checked,p,xs,ys,j,+v => next(k,links,checked,xs,ys,j,env,p,v)) : S.Value}:
  match checked:
    case True{}: {==}
    case False{}: {==}

def calls(n: Nat, +links: Nat, +checked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +env: G.Env, +p: S.Policy) ->
  {run(n,links,checked,scope(xs,ys,S.word(j),env),p) == K.value(xs,asked(n,gated(tree(checked)),xs,ys,j)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +g = gated(tree(checked))
      +i = K.cell(xs,K.cell(ys,j,0n),1n)
      +r = asked(k,g,xs,ys,i)
      +fit = fits(xs,ys,i)
      Equal.trans(S.Value,run(1n+k,links,checked,scope(xs,ys,S.word(j),env),p),
        visit(checked,p,xs,ys,j,+v => next(k,links,checked,xs,ys,j,env,p,v)),K.value(xs,asked(1n+k,g,xs,ys,j)),
        expand(k,links,checked,xs,ys,j,env,p),
        turn(checked,p,xs,ys,j,+v => next(k,links,checked,xs,ys,j,env,p,v),limited(g,fit,r),
          gates(g,p,xs,ys,i,run(k,links,checked,frame(xs,ys,j,S.word(i),env),p),r,
            calls(k,links,checked,xs,ys,i,
              G.Bind{slot(11n),S.word(i),G.Bind{slot(3n),S.within(Nat.is_lt(j,S.rows(ys)),S.word(K.cell(ys,j,0n))),
                G.Bind{slot(2n),S.within(Nat.is_lt(j,S.rows(ys)),S.word(K.cell(ys,j,1n))),scope(xs,ys,S.word(j),env)}}},p)),
          bounded(g,fit,r,S.rows(ys),held(k,g,xs,ys,i))))
