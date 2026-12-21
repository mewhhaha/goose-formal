import Base
import ./CloneDepth.bend as L
import ./CloneRule.bend as R
import ./Finite.bend as F
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./Signed.bend as Z

def either(+a: Bool,+b: Bool) ->
  {S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def receiver(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(xs,ys)}

def column(r: S.Value,table: Nat,v: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,table),S.apply(~S.pair,v,S.word(k)))

def eq(v: S.Value,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(k))

def owned_kind(k: S.Value,a: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},k,S.word(5n)),S.bit(False{}),
    S.bind(a,+v => S.binary(S.Or{},S.Exact{},eq(v,3n),eq(v,4n))))

def owner(+r: S.Value,+i: S.Value) -> S.Value:
  +early = S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},i,S.word(0n)),
    S.binary(S.SignedGe{},S.Exact{},i,S.length(S.member(r,5n))))
  owned_kind(S.choose(early,S.word(0n),column(r,5n,i,0n)),column(r,5n,i,9n))

def owned(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          outside: {X.outside(i,ys) == False{} : Bool},
          array: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == True{} : Bool}) ->
  {owner(receiver(xs,ys),S.word(i)) == S.bit(R.owner(S.cell(S.row_at(ys,i),9n))) : S.Value}:
  +k = S.cell(S.row_at(ys,i),0n)
  +a = S.cell(S.row_at(ys,i),9n)
  +ok = Nat.is_lt(i,S.rows(ys))
  +goal = S.bit(R.owner(a))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +past = Cmp.is_ge(Z.compare(i,S.rows(ys)))
  %Equal.sym(S.Value,S.binary(S.Or{},S.Exact{},S.bit(neg),S.bit(past)),S.bit(X.outside(i,ys)),either(neg,past)) :
    {owned_kind(S.choose(_,S.word(0n),S.within(ok,S.word(k))),S.within(ok,S.word(a))) == goal : S.Value}
  %Equal.sym(Bool,X.outside(i,ys),False{},outside) :
    {owned_kind(S.choose(S.bit(_),S.word(0n),S.within(ok,S.word(k))),S.within(ok,S.word(a))) == goal : S.Value}
  %Equal.sym(Bool,ok,True{},inside) :
    {owned_kind(S.within(_,S.word(k)),S.within(_,S.word(a))) == goal : S.Value}
  %Equal.sym(Nat,k,5n,F.reflect(k,5n,%Equal.sym(Bool,Nat.is_eq(k,5n),True{},array) : F.Passed(Some{_}) Unit{})) :
    {owned_kind(S.word(_),S.word(a)) == goal : S.Value}
  either(Nat.is_eq(a,3n),Nat.is_eq(a,4n))

def declared(+xs: List<&2,List<&2,Nat>>,+d: Nat) -> D.Cursor:
  Bool.pick(D.Cursor,Nat.is_lt(d,S.rows(xs)),D.At{D.wide(S.row_at(xs,d),4n)},D.Outside{})

def choose(+sub: S.Schedule,tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
           ys: List<&2,List<&2,Nat>>,i: Nat,+d: Nat) -> X.Reply:
  R.choose(p,xs,ys,i,d,+zs => +k => +n => R.run(sub,p,1n,xs,zs,D.At{k},n),
    +m => +zs => +j => R.run(S.Visit{sub,tail},p,m,xs,zs,j,d))

def arms(+r: S.Value,+k: S.Value,decl: S.Value,own: S.Value,child: S.Value,
         s: S.Value,e: S.Value,t: S.Value) -> S.Value:
  +ok = S.binary(S.SignedGe{},S.Exact{},decl,S.word(0n))
  S.choose(eq(k,5n),S.choose(own,S.apply(~S.pair,S.bit(True{}),r),child),
    S.choose(S.binary(S.And{},S.Exact{},eq(k,8n),ok),s,
      S.choose(S.binary(S.And{},S.Exact{},eq(k,9n),ok),e,
        S.choose(eq(k,13n),t,S.apply(~S.pair,S.bit(False{}),r)))))

def branch(+r: S.Value,+i: S.Value,own: S.Value,child: S.Value,s: S.Value,e: S.Value,t: S.Value) -> S.Value:
  arms(r,column(r,5n,i,0n),column(r,5n,i,3n),own,child,s,e,t)

def array(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Bool,+v: S.Value,+r: X.Reply,
          descend: @no: {a == False{} : Bool} -> {v == X.value(xs,r) : S.Value}) ->
  {S.choose(S.bit(a),S.apply(~S.pair,S.bit(True{}),receiver(xs,ys)),v) ==
   X.value(xs,Bool.pick(X.Reply,a,X.Flagged{True{},ys},r)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: descend({==})

def declaration(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ok: Bool,+v: S.Value,
                +s: S.Schedule,+p: S.Policy,+m: Nat,+decl: Nat,+d: Nat,
                active: @yes: {ok == True{} : Bool} ->
                  {v == X.value(xs,R.run(s,p,m,xs,ys,declared(xs,decl),d)) : S.Value}) ->
  {S.choose(S.bit(ok),v,X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,Bool.pick(X.Reply,Bool.or(ok,False{}),
     R.run(s,p,m,xs,ys,Bool.pick(D.Cursor,ok,declared(xs,decl),D.NoFields{}),d),X.Flagged{False{},ys})) : S.Value}:
  match ok:
    case True{}: active({==})
    case False{}: {==}

def element(+sub: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
            ys: List<&2,List<&2,Nat>>,key: Nat,+d: Nat) -> X.Reply:
  R.increment(p,d,R.run(sub,p,1n,xs,ys,D.At{key},L.next(d)))

# Each premise describes only the selected branch. In particular an
# owning array need not justify the call on its element, and a negative
# declaration reaches neither its row nor the aggregate traversal.
def select(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +k: Nat,+a: Nat,+key: Nat,+decl: Nat,+first: Nat,+d: Nat,
           +own: S.Value,+child: S.Value,+s: S.Value,+e: S.Value,+t: S.Value,
           owned: @arr: {Nat.is_eq(k,5n) == True{} : Bool} -> {own == S.bit(R.owner(a)) : S.Value},
           descend: @arr: {Nat.is_eq(k,5n) == True{} : Bool} -> @no: {R.owner(a) == False{} : Bool} ->
             {child == X.value(xs,element(sub,p,xs,ys,key,d)) : S.Value},
           structs: @tag: {Nat.is_eq(k,8n) == True{} : Bool} -> @ok: {D.nonnegative(decl) == True{} : Bool} ->
             {s == X.value(xs,R.run(S.Visit{sub,tail},p,0n,xs,ys,declared(xs,decl),d)) : S.Value},
           enums: @tag: {Nat.is_eq(k,9n) == True{} : Bool} -> @ok: {D.nonnegative(decl) == True{} : Bool} ->
             {e == X.value(xs,R.run(S.Visit{sub,tail},p,1n,xs,ys,declared(xs,decl),d)) : S.Value},
           tuples: @tag: {Nat.is_eq(k,13n) == True{} : Bool} ->
             {t == X.value(xs,R.run(S.Visit{sub,tail},p,2n,xs,ys,D.At{first},d)) : S.Value}) ->
  {arms(receiver(xs,ys),S.word(k),S.word(decl),own,child,s,e,t) ==
   X.value(xs,Bool.pick(X.Reply,Nat.is_eq(k,5n),
     Bool.pick(X.Reply,R.owner(a),X.Flagged{True{},ys},element(sub,p,xs,ys,key,d)),
     Bool.pick(X.Reply,R.container(k,decl),R.run(S.Visit{sub,tail},p,R.mode(k),xs,ys,
       Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{first},D.first(xs,k,decl)),d),X.Flagged{False{},ys}))) : S.Value}:
  match k:
    case 5n:
      +r = element(sub,p,xs,ys,key,d)
      %Equal.sym(S.Value,own,S.bit(R.owner(a)),owned({==})) :
        {S.choose(_,S.apply(~S.pair,S.bit(True{}),receiver(xs,ys)),child) ==
         X.value(xs,Bool.pick(X.Reply,R.owner(a),X.Flagged{True{},ys},r)) : S.Value}
      array(xs,ys,R.owner(a),child,r,descend({==}))
    case 8n: declaration(xs,ys,D.nonnegative(decl),s,S.Visit{sub,tail},p,0n,decl,d,structs({==}))
    case 9n: declaration(xs,ys,D.nonnegative(decl),e,S.Visit{sub,tail},p,1n,decl,d,enums({==}))
    case 13n: tuples({==})
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 6n: {==}
    case 7n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 14n+n: {==}

def agree(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,+own: S.Value,+child: S.Value,+s: S.Value,+e: S.Value,+t: S.Value,
          inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          owned: @arr: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == True{} : Bool} ->
            {own == S.bit(R.owner(S.cell(S.row_at(ys,i),9n))) : S.Value},
          descend: @arr: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == True{} : Bool} ->
            @no: {R.owner(S.cell(S.row_at(ys,i),9n)) == False{} : Bool} ->
            {child == X.value(xs,element(sub,p,xs,ys,S.cell(S.row_at(ys,i),1n),d)) : S.Value},
          structs: @tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool} ->
            @ok: {D.nonnegative(S.cell(S.row_at(ys,i),3n)) == True{} : Bool} ->
            {s == X.value(xs,R.run(S.Visit{sub,tail},p,0n,xs,ys,declared(xs,S.cell(S.row_at(ys,i),3n)),d)) : S.Value},
          enums: @tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),9n) == True{} : Bool} ->
            @ok: {D.nonnegative(S.cell(S.row_at(ys,i),3n)) == True{} : Bool} ->
            {e == X.value(xs,R.run(S.Visit{sub,tail},p,1n,xs,ys,declared(xs,S.cell(S.row_at(ys,i),3n)),d)) : S.Value},
          tuples: @tag: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),13n) == True{} : Bool} ->
            {t == X.value(xs,R.run(S.Visit{sub,tail},p,2n,xs,ys,D.At{S.cell(S.row_at(ys,i),4n)},d)) : S.Value}) ->
  {branch(receiver(xs,ys),S.word(i),own,child,s,e,t) == X.value(xs,choose(sub,tail,p,xs,ys,i,d)) : S.Value}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +decl = S.cell(row,3n)
  +reply = Bool.pick(X.Reply,Nat.is_eq(k,5n),Bool.pick(X.Reply,R.owner(S.cell(row,9n)),
    X.Flagged{True{},ys},element(sub,p,xs,ys,S.cell(row,1n),d)),
    Bool.pick(X.Reply,R.container(k,decl),R.run(S.Visit{sub,tail},p,R.mode(k),xs,ys,R.first(xs,row),d),X.Flagged{False{},ys}))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {arms(receiver(xs,ys),S.within(_,S.word(k)),S.within(_,S.word(decl)),own,child,s,e,t) ==
     X.value(xs,Bool.pick(X.Reply,_,reply,X.Failed{})) : S.Value}
  select(sub,tail,p,xs,ys,k,S.cell(row,9n),S.cell(row,1n),decl,S.cell(row,4n),d,
    own,child,s,e,t,owned,descend,structs,enums,tuples)
