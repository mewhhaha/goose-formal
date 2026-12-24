import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeIndex.bend as I
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeIndexShape.bend as H
import ./TypeIndexStep.bend as E
import ./TypeLink.bend as T
import ./TypeSyncMachine.bend as M

# The update faults or leaves a record with the same types, two tables and
# a count, whatever it started from.
def full(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>) -> S.Value:
  K.full(t,n,S.Table{a},S.Table{b})

def ends(ok: Bool, +v: S.Value) -> S.Value:
  match ok:
    case True{}: v
    case False{}: S.Fault{}

def Shaped(+t: List<&2,List<&2,Nat>>, +v: S.Value) -> Type:
  (&ok:Bool -> (&n:Nat -> (&a:List<&2,List<&2,Nat>> -> (&b:List<&2,List<&2,Nat>> -> {ends(ok,full(t,n,a,b)) == v : S.Value}))))

def Linked(+t: List<&2,List<&2,Nat>>, +n: Nat, +v: S.Value) -> Type:
  (&ok:Bool -> (&a:List<&2,List<&2,Nat>> -> (&b:List<&2,List<&2,Nat>> -> {ends(ok,full(t,n,a,b)) == v : S.Value})))

def fault(+t: List<&2,List<&2,Nat>>) -> Shaped(t,S.Fault{}):
  (False{},(0n,([],([],{==}))))

def two(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, q: S.Value) ->
  Linked(t,n,K.lift(t,n,S.put(16n,S.table(a),S.put(17n,H.tabled(q),S.blank())))):
  match q:
    case S.Good{S.Table{b}}: (True{},(a,(b,{==})))
    case S.Fault{}: (False{},([],([],{==})))
    case S.Good{S.Bit{z}}: (False{},([],([],{==})))
    case S.Good{S.Word{z}}: (False{},([],([],{==})))
    case S.Good{S.Limit{z,y}}: (False{},([],([],{==})))
    case S.Good{S.Power{z}}: (False{},([],([],{==})))
    case S.Good{S.Flags{z}}: (False{},([],([],{==})))
    case S.Good{S.Int{z,y}}: (False{},([],([],{==})))
    case S.Good{S.Float{z,y}}: (False{},([],([],{==})))
    case S.Good{S.View{z,y,x}}: (False{},([],([],{==})))
    case S.Good{S.Pair{z,y}}: (False{},([],([],{==})))
    case S.Good{S.Buffer{z,y}}: (False{},([],([],{==})))
    case S.Good{S.Row{z}}: (False{},([],([],{==})))
    case S.Good{S.PendingRow{z}}: (False{},([],([],{==})))
    case S.Good{S.EmptyRecord{}}: (False{},([],([],{==})))
    case S.Good{S.Field{z,y,x}}: (False{},([],([],{==})))

def one(+t: List<&2,List<&2,Nat>>, +n: Nat, p: S.Value, +q: S.Value) ->
  Linked(t,n,K.lift(t,n,S.put(16n,H.tabled(p),S.put(17n,H.tabled(q),S.blank())))):
  match p:
    case S.Good{S.Table{+a}}: two(t,n,a,q)
    case S.Fault{}: (False{},([],([],{==})))
    case S.Good{S.Bit{z}}: (False{},([],([],{==})))
    case S.Good{S.Word{z}}: (False{},([],([],{==})))
    case S.Good{S.Limit{z,y}}: (False{},([],([],{==})))
    case S.Good{S.Power{z}}: (False{},([],([],{==})))
    case S.Good{S.Flags{z}}: (False{},([],([],{==})))
    case S.Good{S.Int{z,y}}: (False{},([],([],{==})))
    case S.Good{S.Float{z,y}}: (False{},([],([],{==})))
    case S.Good{S.View{z,y,x}}: (False{},([],([],{==})))
    case S.Good{S.Pair{z,y}}: (False{},([],([],{==})))
    case S.Good{S.Buffer{z,y}}: (False{},([],([],{==})))
    case S.Good{S.Row{z}}: (False{},([],([],{==})))
    case S.Good{S.PendingRow{z}}: (False{},([],([],{==})))
    case S.Good{S.EmptyRecord{}}: (False{},([],([],{==})))
    case S.Good{S.Field{z,y,x}}: (False{},([],([],{==})))

def linked(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat) ->
  Linked(t,n,I.link(False{},S.Modulo{m},full(t,n,a,b),S.word(i))):
  +v = T.source(K.pair(S.Table{a},S.Table{b}),S.word(i),S.Modulo{m})
  %K.link(t,n,S.Table{a},S.Table{b},S.Word{i},S.Modulo{m}) : Linked(t,n,_)
  %H.link(a,b,S.Word{i},S.Modulo{m}) : Linked(t,n,K.lift(t,n,_))
  one(t,n,S.member(v,16n),S.member(v,17n))

def stepped(ok: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +v: S.Value, -g: @+v:S.Value -> S.Value,
            same: {ends(ok,full(t,n,a,b)) == v : S.Value}, next: Shaped(t,g(full(t,n,a,b)))) -> Shaped(t,S.chain(v,g)):
  match ok:
    case True{}: %same : Shaped(t,S.chain(_,g)) next
    case False{}: %same : Shaped(t,S.chain(_,g)) fault(t)

def followed(+t: List<&2,List<&2,Nat>>, +n: Nat, +v: S.Value, -g: @+v:S.Value -> S.Value, form: Linked(t,n,v),
             next: @+a:List<&2,List<&2,Nat>> -> @+b:List<&2,List<&2,Nat>> -> Shaped(t,g(full(t,n,a,b)))) -> Shaped(t,S.chain(v,g)):
  (ok,rest) = form
  (a,tail) = rest
  (b,same) = tail
  +a = a
  +b = b
  stepped(ok,t,n,a,b,v,g,same,next(a,b))

def picked(c: Bool, +t: List<&2,List<&2,Nat>>, +x: S.Value, +y: S.Value, first: Shaped(t,x), second: Shaped(t,y)) -> Shaped(t,S.choose(S.bit(c),x,y)):
  match c:
    case True{}: first
    case False{}: second

def inside(c: Bool, +t: List<&2,List<&2,Nat>>, +x: S.Value, form: Shaped(t,x)) -> Shaped(t,S.within(c,x)):
  match c:
    case True{}: form
    case False{}: fault(t)

def adds(k: Nat, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +m: Nat) ->
  Shaped(t,I.adds(False{},k,S.Modulo{m},full(t,n,a,b))):
  match k:
    case 0n: fault(t)
    case 1n+ +j:
      +one = X.behind(b,X.result(X.plain(t,n)))
      +other = X.behind(b,X.result(X.array(t,n)))
      picked(Cmp.is_lt(Z.compare(n,S.rows(t))),t,S.chain(I.added(False{},S.Modulo{m},full(t,n,a,b)),+r => I.adds(False{},j,S.Modulo{m},r)),full(t,n,a,b),
        %Equal.sym(S.Value,S.chain(I.added(False{},S.Modulo{m},full(t,n,a,b)),+r => I.adds(False{},j,S.Modulo{m},r)),
           S.within(Nat.is_lt(n,S.rows(t)),S.choose(S.bit(Bool.not(Nat.is_eq(X.part(t,n,0n),5n))),
             E.step(t,n,a,one,S.Modulo{m},+r => I.adds(False{},j,S.Modulo{m},r)),E.step(t,n,a,other,S.Modulo{m},+r => I.adds(False{},j,S.Modulo{m},r)))),
           E.added(t,n,a,b,m,+r => I.adds(False{},j,S.Modulo{m},r))) : Shaped(t,_)
        inside(Nat.is_lt(n,S.rows(t)),t,S.choose(S.bit(Bool.not(Nat.is_eq(X.part(t,n,0n),5n))),
             E.step(t,n,a,one,S.Modulo{m},+r => I.adds(False{},j,S.Modulo{m},r)),E.step(t,n,a,other,S.Modulo{m},+r => I.adds(False{},j,S.Modulo{m},r))),
          picked(Bool.not(Nat.is_eq(X.part(t,n,0n),5n)),t,
            E.step(t,n,a,one,S.Modulo{m},+r => I.adds(False{},j,S.Modulo{m},r)),E.step(t,n,a,other,S.Modulo{m},+r => I.adds(False{},j,S.Modulo{m},r)),
            followed(t,n,I.link(False{},S.Modulo{m},full(t,n,a,one),S.word(n)),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},j,S.Modulo{m},r)),
              linked(t,n,a,one,n,m),+a => +b => adds(j,t,S.sum(64n,n,1n),a,b,m)),
            followed(t,n,I.link(False{},S.Modulo{m},full(t,n,a,other),S.word(n)),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},j,S.Modulo{m},r)),
              linked(t,n,a,other,n,m),+a => +b => adds(j,t,S.sum(64n,n,1n),a,b,m)))),
        (True{},(n,(a,(b,{==})))))

def relinks(k: Nat, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +q: Nat, +m: Nat) ->
  Shaped(t,I.relinks(False{},k,S.Modulo{m},full(t,n,a,b),S.word(i),S.word(q))):
  match k:
    case 0n: fault(t)
    case 1n+ +j:
      +go = S.chain(I.link(False{},S.Modulo{m},full(t,n,a,b),S.word(i)),
        +r => S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},j,S.Modulo{m},r,i,S.word(q))))
      picked(Cmp.is_lt(Z.compare(i,q)),t,go,full(t,n,a,b),
        followed(t,n,I.link(False{},S.Modulo{m},full(t,n,a,b),S.word(i)),
          +r => S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},j,S.Modulo{m},r,i,S.word(q))),
          linked(t,n,a,b,i,m),+a => +b => relinks(j,t,n,a,b,S.sum(64n,i,1n),q,m)),
        (True{},(n,(a,(b,{==})))))

def resumed(ok: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +v: S.Value, -g: @+v:S.Value -> S.Value,
            same: {ends(ok,full(t,n,a,b)) == v : S.Value}, next: Shaped(t,g(full(t,n,a,b)))) -> Shaped(t,S.chain(v,g)):
  match ok:
    case True{}: %same : Shaped(t,S.chain(_,g)) next
    case False{}: %same : Shaped(t,S.chain(_,g)) fault(t)

def onward(+t: List<&2,List<&2,Nat>>, +v: S.Value, -g: @+v:S.Value -> S.Value, form: Shaped(t,v),
           next: @+n:Nat -> @+a:List<&2,List<&2,Nat>> -> @+b:List<&2,List<&2,Nat>> -> Shaped(t,g(full(t,n,a,b)))) -> Shaped(t,S.chain(v,g)):
  (ok,rest) = form
  (n,more) = rest
  (a,tail) = more
  (b,same) = tail
  +n = n
  +a = a
  +b = b
  resumed(ok,t,n,a,b,v,g,same,next(n,a,b))

# Fill the new buckets and append the types that are left.
def filling(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +x: Nat, +k: Nat, +m: Nat) ->
  Shaped(t,S.chain(I.filling(False{},k,S.Modulo{m},full(t,n,a,b),S.word(x)),+r => I.adds(False{},k,S.Modulo{m},r))):
  +c = S.repeated_cells(S.shortfall(0n,x),[S.Ones{64n},S.Ones{64n}])
  +v = I.relinks(False{},k,S.Modulo{m},full(t,n,c,b),S.word(0n),S.word(n))
  %M.source(t,a,b,n,x,k,m,+r => I.adds(False{},k,S.Modulo{m},r)) : Shaped(t,_)
  inside(S.enlarges(0n,x),t,S.chain(v,+r => I.adds(False{},k,S.Modulo{m},r)),
    onward(t,v,+r => I.adds(False{},k,S.Modulo{m},r),relinks(k,t,n,c,b,0n,n,m),+n => +a => +b => adds(k,t,n,a,b,m)))

def doubled(c: Bool, +t: List<&2,List<&2,Nat>>, +double: S.Value, +x: Nat, -f: @+v:S.Value -> S.Value,
            more: Shaped(t,S.bind(double,f)), stop: Shaped(t,f(S.word(x)))) -> Shaped(t,S.bind(S.choose(S.bit(c),double,S.word(x)),f)):
  match c:
    case True{}: more
    case False{}: stop

def sizes(j: Nat, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +x: Nat, +k: Nat, +m: Nat) ->
  Shaped(t,S.bind(I.sizes(j,S.Modulo{m},S.table(t),S.word(x)),
    +size => S.chain(I.filling(False{},k,S.Modulo{m},full(t,n,a,b),size),+r => I.adds(False{},k,S.Modulo{m},r)))):
  match j:
    case 0n: fault(t)
    case 1n+ +j:
      doubled(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t)))),t,I.sizes(j,S.Modulo{m},S.table(t),S.word(B.low(64n,B.shift(1n,x)))),x,
        +size => S.chain(I.filling(False{},k,S.Modulo{m},full(t,n,a,b),size),+r => I.adds(False{},k,S.Modulo{m},r)),
        sizes(j,t,n,a,b,B.low(64n,B.shift(1n,x)),k,m),filling(t,n,a,b,x,k,m))

def nested(+t: List<&2,List<&2,Nat>>, v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, form: Shaped(t,S.bind(v,+x => S.chain(f(x),g)))) ->
  Shaped(t,S.chain(S.bind(v,f),g)):
  match v:
    case S.Fault{}: fault(t)
    case S.Good{+a}: form

def updated(c: Bool, +t: List<&2,List<&2,Nat>>, +x: S.Value, +y: S.Value, -g: @+v:S.Value -> S.Value, first: Shaped(t,S.chain(x,g)), second: Shaped(t,S.chain(y,g))) ->
  Shaped(t,S.chain(S.choose(S.bit(c),x,y),g)):
  match c:
    case True{}: first
    case False{}: second

def whole(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +m: Nat) ->
  Shaped(t,I.whole(False{},S.Modulo{m},I.input(t,a,b,n))):
  +k : Nat = 1n+S.rows(t)
  +g = I.sizes(k,S.Modulo{m},S.table(t),S.word(1024n))
  picked(Nat.is_eq(n,S.rows(t)),t,full(t,n,a,b),M.updated(t,a,b,n,m),(True{},(n,(a,(b,{==})))),
    updated(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),t,S.bind(g,+size => I.filling(False{},k,S.Modulo{m},full(t,n,a,b),size)),full(t,n,a,b),
      +r => I.adds(False{},k,S.Modulo{m},r),
      nested(t,g,+size => I.filling(False{},k,S.Modulo{m},full(t,n,a,b),size),+r => I.adds(False{},k,S.Modulo{m},r),sizes(k,t,n,a,b,1024n,k,m)),
      adds(k,t,n,a,b,m)))
