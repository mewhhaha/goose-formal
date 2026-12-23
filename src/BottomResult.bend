import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./LinkedGuard.bend as J
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./BottomTree.bend as T
import ./Visits.bend as V

# The links that the check follows, by the kind of the row.
def link_to(field: Nat) -> List<&2,S.Step>:
  [S.Step{4n,field,True{}}]

def symbols() -> List<&2,S.Step>:
  [S.Step{11n,11n,True{}}]

def calls() -> List<&2,S.Route>:
  [S.Route{S.TagIs{2n,True{},20n},symbols(),False{}}]

def thirds() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},27n},link_to(9n),True{}} <> calls()

def rights() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},27n},link_to(8n),True{}} <> thirds()

def routes() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},11n},link_to(5n),True{}} <> rights()

def Sound(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Data:
  V.Sound(False{},n,routes(),LR.record(xs,ys),S.enter(S.table(xs),i))

def join(x: S.Value,y: S.Value) -> S.Value:
  L.both(S.Exact{},x,y)

def meet(x: S.Value,y: S.Value) -> S.Value:
  L.either(S.Exact{},x,y)

def halting(+f: Bool,+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool) ->
  {meet(meet(meet(join(join(S.bit(f),S.bit(a)),S.bit(b)),S.bit(c)),S.bit(d)),S.bit(e)) ==
   S.bit(Bool.or(Bool.or(Bool.or(Bool.and(Bool.and(f,a),b),c),d),e)) : S.Value}:
  match f a b c d e:
    case True{} True{} True{} _ _ _: {==}
    case True{} True{} False{} True{} _ _: {==}
    case True{} True{} False{} False{} True{} _: {==}
    case True{} True{} False{} False{} False{} _: {==}
    case True{} False{} _ True{} _ _: {==}
    case True{} False{} _ False{} True{} _: {==}
    case True{} False{} _ False{} False{} _: {==}
    case False{} _ _ True{} _ _: {==}
    case False{} _ _ False{} True{} _: {==}
    case False{} _ _ False{} False{} _: {==}

def builtins(+f: Bool,+a: Bool,+b: Bool) ->
  {join(S.bit(f),meet(S.bit(a),S.bit(b))) == S.bit(Bool.and(f,Bool.or(a,b))) : S.Value}:
  match f a:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

# Choose the first kind of node that matches. The query follows a link
# only where the source does.
def rungs(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+t: Bool,+x: S.Value,+y: S.Value,+z: S.Value,+last: S.Value) -> S.Value:
  S.choose(S.bit(a),S.bit(True{}),S.choose(join(join(S.bit(b),S.bit(c)),S.bit(d)),x,
    S.choose(S.bit(e),join(join(S.bit(t),y),z),last)))

def rung(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+t: Bool,+x: Bool,+y: Bool,+z: Bool,+last: Bool) -> Bool:
  Bool.pick(Bool,a,True{},Bool.pick(Bool,Bool.and(Bool.and(b,c),d),x,Bool.pick(Bool,e,Bool.and(Bool.and(t,y),z),last)))

def ladder(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+t: Bool,+x: S.Value,+y: S.Value,+z: S.Value,+last: S.Value,
           +u: Bool,+v: Bool,+w: Bool,+q: Bool,first: @on: V.Yes(b) -> {x == S.bit(u) : S.Value},
           second: @on: V.Yes(e) -> {y == S.bit(v) : S.Value},third: @on: V.Yes(e) -> {z == S.bit(w) : S.Value},
           ok: {last == S.bit(q) : S.Value}) ->
  {rungs(a,b,c,d,e,t,x,y,z,last) == S.bit(rung(a,b,c,d,e,t,u,v,w,q)) : S.Value}:
  match a b c d e t:
    case True{} _ _ _ _ _: {==}
    case False{} True{} True{} True{} _ _: first({==})
    case False{} True{} True{} False{} False{} _: ok
    case False{} True{} True{} False{} True{} False{}: {==}
    case False{} True{} True{} False{} True{} True{}: LR.joined(y,z,v,w,second({==}),third({==}))
    case False{} True{} False{} _ False{} _: ok
    case False{} True{} False{} _ True{} False{}: {==}
    case False{} True{} False{} _ True{} True{}: LR.joined(y,z,v,w,second({==}),third({==}))
    case False{} False{} _ _ False{} _: ok
    case False{} False{} _ _ True{} False{}: {==}
    case False{} False{} _ _ True{} True{}: LR.joined(y,z,v,w,second({==}),third({==}))

def signed(+x: Nat) -> {Cmp.is_ge(Z.compare32(x,0n)) == Bool.not(L.negative(S.link(True{},x))) : Bool}:
  %Equal.sym(Cmp,Z.compare32(x,0n),Z.compare(S.link(True{},x),0n),J.zero(x)) :
    {Cmp.is_ge(_) == Bool.not(L.negative(S.link(True{},x))) : Bool}
  LR.upward(Z.compare(S.link(True{},x),0n))

# A call reads the row of its symbol only when it has one.
def lookup(+k: Bool,+neg: Bool,+inside: Bool,+s: List<&2,Nat>,
           ok: @on: V.Yes(k) -> V.Yes(Bool.or(neg,inside))) ->
  {S.choose(join(S.bit(k),S.bit(Bool.not(neg))),S.seq(S.within(inside,S.Good{S.Row{s}}),T.called(S.Exact{},S.within(inside,S.Good{S.Row{s}}))),S.bit(False{})) ==
   S.bit(Bool.pick(Bool,Bool.and(k,Bool.not(neg)),T.builtin(s),False{})) : S.Value}:
  match k neg inside:
    case False{} _ _: {==}
    case True{} True{} _: {==}
    case True{} False{} True{}: builtins(Nat.is_ne(B.masked(64n,S.cell(s,5n),64n),0n),Nat.is_eq(S.cell(s,9n),4n),Nat.is_eq(S.cell(s,9n),5n))
    case True{} False{} False{}: Empty.absurd({S.Fault{} == S.bit(T.builtin(s)) : S.Value},V.never(ok({==})))

# The answer at one row, given the answer at every row it can reach.
def Answer(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Type:
  {T.walk(1n+n,S.Exact{},LR.record(xs,ys),S.word(i)) == S.bit(T.bottom(1n+n,xs,ys,i)) : S.Value}

def reach(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  @+j: Nat -> @sel: Sound(n,xs,ys,j) -> Answer(n,xs,ys,j)

# What the row says about each link that the query may follow.
def leads(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+tag: Nat,+steps: List<&2,S.Step>,+returns: Bool) -> Bool:
  S.walked(False{},n,routes(),routes(),LR.record(xs,ys),S.depart(Nat.is_eq(L.link(h,2n),tag),steps,LR.record(xs,ys),returns,S.Found{i,h}))

def child(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+tag: Nat,+field: Nat,
          on: V.Yes(Nat.is_eq(L.link(h,2n),tag)),ok: V.Yes(leads(n,xs,ys,i,h,tag,link_to(field),True{}))) -> Sound(n,xs,ys,L.link(h,field)):
  +r = LR.record(xs,ys)
  V.back(False{},n,routes(),r,S.enter(S.table(xs),L.link(h,field)),
    V.taken(False{},n,routes(),r,link_to(field),True{},S.Found{i,h},Nat.is_eq(L.link(h,2n),tag),on,ok))

def symbol(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
           on: V.Yes(Nat.is_eq(L.link(h,2n),20n)),ok: V.Yes(leads(n,xs,ys,i,h,20n,symbols(),False{}))) ->
  V.Yes(Bool.or(L.negative(L.link(h,11n)),Nat.is_lt(L.link(h,11n),S.rows(ys)))):
  +r = LR.record(xs,ys)
  +l = L.link(h,11n)
  V.linked(False{},n,routes(),r,Nil{},False{},L.negative(l),Nat.is_lt(l,S.rows(ys)),l,S.row_at(ys,l),
    V.taken(False{},n,routes(),r,symbols(),False{},S.Found{i,h},Nat.is_eq(L.link(h,2n),20n),on,ok))

def selected(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
             +pa: V.Yes(leads(n,xs,ys,i,h,11n,link_to(5n),True{})),+pb: V.Yes(leads(n,xs,ys,i,h,27n,link_to(8n),True{})),
             +pc: V.Yes(leads(n,xs,ys,i,h,27n,link_to(9n),True{})),+pd: V.Yes(leads(n,xs,ys,i,h,20n,symbols(),False{})),
             ia: reach(n,xs,ys),ib: reach(n,xs,ys),ic: reach(n,xs,ys)) ->
  {T.rest(1n+n,S.Exact{},LR.record(xs,ys),S.Good{S.Row{h}}) ==
   S.bit(T.answer(ys,h,T.bottom(1n+n,xs,ys,L.link(h,5n)),T.bottom(1n+n,xs,ys,L.link(h,8n)),T.bottom(1n+n,xs,ys,L.link(h,9n)))) : S.Value}:
  +r = LR.record(xs,ys)
  +p : S.Policy = S.Exact{}
  +kind = L.link(h,2n)
  +l = L.link(h,11n)
  +s = S.row_at(ys,l)
  +inside = Nat.is_lt(l,S.rows(ys))
  +x = T.walk(1n+n,p,r,S.word(L.link(h,5n)))
  +y = T.walk(1n+n,p,r,S.word(L.link(h,8n)))
  +z = T.walk(1n+n,p,r,S.word(L.link(h,9n)))
  +u = T.bottom(1n+n,xs,ys,L.link(h,5n))
  +v = T.bottom(1n+n,xs,ys,L.link(h,8n))
  +w = T.bottom(1n+n,xs,ys,L.link(h,9n))
  +f36 = Nat.is_ne(B.single(36n,S.cell(h,1n)),0n)
  +f25 = Nat.is_eq(B.single(25n,S.cell(h,1n)),0n)
  +found = S.within(inside,S.Good{S.Row{s}})
  +last = Cmp.is_ge(Z.compare32(S.cell(h,5n),0n))
  +third = Cmp.is_ge(Z.compare32(S.cell(h,9n),0n))
  +named = Cmp.is_ge(Z.compare32(S.cell(h,11n),0n))
  +want = S.bit(T.answer(ys,h,u,v,w))
  +halt = meet(meet(meet(join(join(S.bit(f36),S.bit(Nat.is_ne(kind,3n))),S.bit(Nat.is_ne(kind,43n))),S.bit(Nat.is_eq(kind,33n))),S.bit(Nat.is_eq(kind,34n))),S.bit(Nat.is_eq(kind,35n)))
  +k11 = Nat.is_eq(kind,11n)
  +k27 = Nat.is_eq(kind,27n)
  +k20 = Nat.is_eq(kind,20n)
  %Equal.sym(S.Value,halt,S.bit(T.marked(h)),halting(f36,Nat.is_ne(kind,3n),Nat.is_ne(kind,43n),Nat.is_eq(kind,33n),Nat.is_eq(kind,34n),Nat.is_eq(kind,35n))) :
    {S.choose(_,S.bit(True{}),S.choose(join(join(S.bit(k11),S.bit(f25)),S.bit(last)),x,S.choose(S.bit(k27),join(join(S.bit(third),y),z),
      S.choose(join(S.bit(k20),S.bit(named)),S.seq(found,T.called(p,found)),S.bit(False{}))))) == want : S.Value}
  %Equal.sym(Bool,last,T.present(h,5n),signed(S.cell(h,5n))) :
    {S.choose(S.bit(T.marked(h)),S.bit(True{}),S.choose(join(join(S.bit(k11),S.bit(f25)),S.bit(_)),x,S.choose(S.bit(k27),join(join(S.bit(third),y),z),
      S.choose(join(S.bit(k20),S.bit(named)),S.seq(found,T.called(p,found)),S.bit(False{}))))) == want : S.Value}
  %Equal.sym(Bool,third,T.present(h,9n),signed(S.cell(h,9n))) :
    {S.choose(S.bit(T.marked(h)),S.bit(True{}),S.choose(join(join(S.bit(k11),S.bit(f25)),S.bit(T.present(h,5n))),x,S.choose(S.bit(k27),join(join(S.bit(_),y),z),
      S.choose(join(S.bit(k20),S.bit(named)),S.seq(found,T.called(p,found)),S.bit(False{}))))) == want : S.Value}
  %Equal.sym(Bool,named,T.present(h,11n),signed(S.cell(h,11n))) :
    {S.choose(S.bit(T.marked(h)),S.bit(True{}),S.choose(join(join(S.bit(k11),S.bit(f25)),S.bit(T.present(h,5n))),x,S.choose(S.bit(k27),join(join(S.bit(T.present(h,9n)),y),z),
      S.choose(join(S.bit(k20),S.bit(_)),S.seq(found,T.called(p,found)),S.bit(False{}))))) == want : S.Value}
  ladder(T.marked(h),k11,f25,T.present(h,5n),k27,T.present(h,9n),x,y,z,
    S.choose(join(S.bit(k20),S.bit(T.present(h,11n))),S.seq(found,T.called(p,found)),S.bit(False{})),u,v,w,
    Bool.pick(Bool,Bool.and(k20,T.present(h,11n)),T.builtin(s),False{}),
    on => ia(L.link(h,5n),child(n,xs,ys,i,h,11n,5n,on,pa)),
    on => ib(L.link(h,8n),child(n,xs,ys,i,h,27n,8n,on,pb)),
    on => ic(L.link(h,9n),child(n,xs,ys,i,h,27n,9n,on,pc)),
    lookup(k20,L.negative(l),inside,s,on => symbol(n,xs,ys,i,h,on,pd)))

def split(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,
          ok: V.Sound(False{},1n+n,routes(),LR.record(xs,ys),S.Found{i,h}),ia: reach(n,xs,ys),ib: reach(n,xs,ys),ic: reach(n,xs,ys)) ->
  {T.rest(1n+n,S.Exact{},LR.record(xs,ys),S.Good{S.Row{h}}) ==
   S.bit(T.answer(ys,h,T.bottom(1n+n,xs,ys,L.link(h,5n)),T.bottom(1n+n,xs,ys,L.link(h,8n)),T.bottom(1n+n,xs,ys,L.link(h,9n)))) : S.Value}:
  +ok = ok
  +r = LR.record(xs,ys)
  +pa = leads(n,xs,ys,i,h,11n,link_to(5n),True{})
  +pb = leads(n,xs,ys,i,h,27n,link_to(8n),True{})
  +pc = leads(n,xs,ys,i,h,27n,link_to(9n),True{})
  +pd = leads(n,xs,ys,i,h,20n,symbols(),False{})
  +tb = S.walked(False{},1n+n,rights(),routes(),r,S.Found{i,h})
  +tc = S.walked(False{},1n+n,thirds(),routes(),r,S.Found{i,h})
  +td = S.walked(False{},1n+n,calls(),routes(),r,S.Found{i,h})
  +ob = V.second(pa,tb,ok)
  +oc = V.second(pb,tc,ob)
  selected(n,xs,ys,i,h,V.first(pa,tb,ok),V.first(pb,tc,ob),V.first(pc,td,oc),
    V.first(pd,S.walked(False{},1n+n,Nil{},routes(),r,S.Found{i,h}),V.second(pc,td,oc)),ia,ib,ic)

def empty(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+h: List<&2,Nat>,+want: S.Value,
          ok: V.Sound(False{},0n,routes(),LR.record(xs,ys),S.Found{i,h})) -> {T.rest(n,S.Exact{},LR.record(xs,ys),S.Good{S.Row{h}}) == want : S.Value}:
  Empty.absurd({T.rest(n,S.Exact{},LR.record(xs,ys),S.Good{S.Row{h}}) == want : S.Value},V.never(ok))

def entered(+neg: Bool,+k: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,
            ok: @no: {neg == False{} : Bool} -> {T.rest(k,S.Exact{},LR.record(xs,ys),L.row(LR.record(xs,ys),4n,S.word(i))) == S.bit(b) : S.Value}) ->
  {S.choose(S.bit(neg),S.bit(False{}),T.rest(k,S.Exact{},LR.record(xs,ys),L.row(LR.record(xs,ys),4n,S.word(i)))) == S.bit(Bool.pick(Bool,neg,False{},b)) : S.Value}:
  match neg:
    case True{}: {==}
    case False{}: ok({==})

def inside(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+in: V.Yes(Nat.is_lt(i,S.rows(xs))),
           ok: {T.rest(k,S.Exact{},LR.record(xs,ys),S.Good{S.Row{S.row_at(xs,i)}}) == S.bit(b) : S.Value}) ->
  {T.rest(k,S.Exact{},LR.record(xs,ys),L.row(LR.record(xs,ys),4n,S.word(i))) == S.bit(b) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},in) :
    {T.rest(k,S.Exact{},LR.record(xs,ys),S.within(_,S.Good{S.Row{S.row_at(xs,i)}})) == S.bit(b) : S.Value}
  ok

def landed(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,no: {L.negative(i) == False{} : Bool},sel: Sound(n,xs,ys,i)) ->
  V.Yes(Nat.is_lt(i,S.rows(xs))):
  +in = Nat.is_lt(i,S.rows(xs))
  LR.beyond(L.negative(i),in,V.arrived(False{},n,routes(),LR.record(xs,ys),L.negative(i),in,i,S.row_at(xs,i),sel),no)

def here(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,no: {L.negative(i) == False{} : Bool},+sel: Sound(n,xs,ys,i)) ->
  V.Sound(False{},n,routes(),LR.record(xs,ys),S.Found{i,S.row_at(xs,i)}):
  +no = no
  V.present(False{},n,routes(),LR.record(xs,ys),L.negative(i),Nat.is_lt(i,S.rows(xs)),i,S.row_at(xs,i),no,landed(n,xs,ys,i,no,sel),sel)

def answered(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  +h = S.row_at(xs,i)
  T.answer(ys,h,T.bottom(k,xs,ys,L.link(h,5n)),T.bottom(k,xs,ys,L.link(h,8n)),T.bottom(k,xs,ys,L.link(h,9n)))

def total(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+sel: Sound(n,xs,ys,i)) -> Answer(n,xs,ys,i):
  match n:
    case 0n:
      entered(L.negative(i),0n,xs,ys,i,answered(0n,xs,ys,i),
        +no => inside(0n,xs,ys,i,answered(0n,xs,ys,i),landed(0n,xs,ys,i,no,sel),
          empty(0n,xs,ys,i,S.row_at(xs,i),S.bit(answered(0n,xs,ys,i)),here(0n,xs,ys,i,no,sel))))
    case 1n+ +k:
      entered(L.negative(i),1n+k,xs,ys,i,answered(1n+k,xs,ys,i),
        +no => inside(1n+k,xs,ys,i,answered(1n+k,xs,ys,i),landed(1n+k,xs,ys,i,no,sel),
          split(k,xs,ys,i,S.row_at(xs,i),here(1n+k,xs,ys,i,no,sel),
            +j => +in => total(k,xs,ys,j,in),+j => +in => total(k,xs,ys,j,in),+j => +in => total(k,xs,ys,j,in))))
