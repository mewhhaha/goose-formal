import Base
import ./Bounds.bend as AR
import ./ClassInvariant.bend as CI
import ./FrameCache.bend as FC
import ./FrameFields.bend as F
import ./FrameGraph.bend as G
import ./FrameHistory.bend as H
import ./FrameMagnitude.bend as A
import ./FrameOutcome.bend as O
import ./FrameQueries.bend as Q
import ./FrameRule.bend as E
import ./FrameWalk.bend as W
import ./Grid.bend as L
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
import ./WidthEffect.bend as QE
import ./RegionCache.bend as C
import ./RegionGraph.bend as RG
import ./RegionGraphFrame.bend as T
import ./RegionGraphPreserve.bend as GP
import ./RegionGraphTotal.bend as RT
import ./RegionJoin.bend as JO
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as B
import ./SizeClass.bend as D
import ./SizeFrame.bend as SF
import ./SizeTotal.bend as U
import ./StorageGraph.bend as SH
import ./TailGraph.bend as TG
import ./TailHistory.bend as P
import ./TailRule.bend as K
import ./TailSafety.bend as Y
import ./TailTotal.bend as V
import ./Threshold.bend as TH

# The cursor and the two switches of a field scan, from the cells of a row.
def first(+xs: K.Rows(),+k: Nat,+d: Nat,+f: Nat) -> D.Cursor:
  Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{f},D.first(xs,k,d))

def loosened(+k: Nat,+d: Nat,+rt: Bool) -> Bool:
  Bool.or(Bool.and(Bool.and(Nat.is_eq(k,8n),D.nonnegative(d)),rt),Bool.and(Nat.is_eq(k,9n),D.nonnegative(d)))

# How one of the four loops starts, for the row of the type.
def Starts(+g: E.Group,+xs: K.Rows(),+row: List<&2,Nat>,+at: D.Cursor) -> Type:
  {G.skip(row) == F.skips(g) : Bool} & {G.loose(xs,row) == F.loosens(g) : Bool} & {R.first(xs,row) == at : D.Cursor}

def sum(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat) -> Nat:
  G.sum(S.Visit{sub,rest},xs,ys,S.row_at(ys,i))

def scanned(+g: E.Group,+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+at: D.Cursor,+acc: Nat,+a: Nat,
            +x: {G.skip(S.row_at(ys,i)) == F.skips(g) : Bool},+y: {G.loose(xs,S.row_at(ys,i)) == F.loosens(g) : Bool},
            +z: {R.first(xs,S.row_at(ys,i)) == at : D.Cursor},+done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
            +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},+fit: A.Fits(acc,a),
            +small: A.Small(Nat.add(a,sum(sub,rest,xs,ys,i))),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Nat.add(a,sum(sub,rest,xs,ys,i)),E.run(S.Visit{sub,rest},K.Checked{},g,xs,zs,at,acc)):
  +row = S.row_at(ys,i)
  +s : S.Schedule = S.Visit{sub,rest}
  +n = sum(sub,rest,xs,ys,i)
  +m = G.weight(s,F.skips(g),xs,ys,at)
  +same : {n == m : Nat} =
    %x : {n == G.weight(s,_,xs,ys,at) : Nat}
    %z : {n == G.weight(s,G.skip(row),xs,ys,_) : Nat}
    {==}
  +good : {G.valid(s,F.skips(g),F.loosens(g),xs,ys,at) == True{} : Bool} =
    %x : {G.valid(s,_,F.loosens(g),xs,ys,at) == True{} : Bool}
    %y : {G.valid(s,G.skip(row),_,xs,ys,at) == True{} : Bool}
    %z : {G.valid(s,G.skip(row),G.loose(xs,row),xs,ys,_) == True{} : Bool}
    ok
  +fits : A.Small(Nat.add(a,m)) = %same : A.Small(Nat.add(a,_)) small
  %Equal.sym(Nat,n,m,same) : O.Outcome(xs,ys,Nat.add(a,_),E.run(s,K.Checked{},g,xs,zs,at,acc))
  more(g,zs,log,at,acc,a,done,safe,good,fit,fits)

def group(+g: E.Group,+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+at: D.Cursor,+acc: Nat,+a: Nat,
          e: Starts(g,xs,S.row_at(ys,i),at),+done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
          +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},+fit: A.Fits(acc,a),
          +small: A.Small(Nat.add(a,sum(sub,rest,xs,ys,i))),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Nat.add(a,sum(sub,rest,xs,ys,i)),E.run(S.Visit{sub,rest},K.Checked{},g,xs,zs,at,acc)):
  (+x,+y,z) = e
  scanned(g,sub,rest,xs,ys,zs,log,i,at,acc,a,x,y,z,done,safe,ok,fit,small,more)

# The three container kinds, from what the rule has already tested.
def reads(+b: Bool,+c: Bool,x: {b == True{} : Bool},y: {c == True{} : Bool}) -> {Bool.and(b,c) == True{} : Bool}:
  Y.both(b,c,x,y)

def Tagged(+k: Nat,+n: Nat) -> Data:
  {Nat.is_eq(k,n) == True{} : Bool}

def named_owner(+xs: K.Rows(),+k: Nat,+d: Nat,+f: Nat,+rt: Bool,+a: Tagged(k,8n),+b: {D.nonnegative(d) == True{} : Bool},+c: {rt == True{} : Bool}) ->
  {Nat.is_eq(k,8n) == True{} : Bool} & {loosened(k,d,rt) == True{} : Bool} & {first(xs,k,d,f) == E.declared(xs,d) : D.Cursor}:
  +e = CI.index(k,8n,a)
  (a,
    (%Equal.sym(Nat,k,8n,e) : {loosened(_,d,rt) == True{} : Bool}
      %Equal.sym(Bool,D.nonnegative(d),True{},b) : {Bool.or(Bool.and(Bool.and(True{},_),rt),Bool.and(False{},_)) == True{} : Bool}
      %Equal.sym(Bool,rt,True{},c) : {Bool.or(Bool.and(True{},_),False{}) == True{} : Bool} {==}),
    (%Equal.sym(Nat,k,8n,e) : {first(xs,_,d,f) == E.declared(xs,d) : D.Cursor}
      %Equal.sym(Bool,D.nonnegative(d),True{},b) : {Bool.pick(D.Cursor,_,E.declared(xs,d),D.NoFields{}) == E.declared(xs,d) : D.Cursor} {==}))

def named_record(+xs: K.Rows(),+k: Nat,+d: Nat,+f: Nat,+rt: Bool,+a: Tagged(k,8n),+b: {D.nonnegative(d) == True{} : Bool},+c: {rt == False{} : Bool}) ->
  {Nat.is_eq(k,8n) == True{} : Bool} & {loosened(k,d,rt) == False{} : Bool} & {first(xs,k,d,f) == E.declared(xs,d) : D.Cursor}:
  +e = CI.index(k,8n,a)
  (a,
    (%Equal.sym(Nat,k,8n,e) : {loosened(_,d,rt) == False{} : Bool}
      %Equal.sym(Bool,D.nonnegative(d),True{},b) : {Bool.or(Bool.and(Bool.and(True{},_),rt),Bool.and(False{},_)) == False{} : Bool}
      %Equal.sym(Bool,rt,False{},c) : {Bool.or(Bool.and(True{},_),False{}) == False{} : Bool} {==}),
    (%Equal.sym(Nat,k,8n,e) : {first(xs,_,d,f) == E.declared(xs,d) : D.Cursor}
      %Equal.sym(Bool,D.nonnegative(d),True{},b) : {Bool.pick(D.Cursor,_,E.declared(xs,d),D.NoFields{}) == E.declared(xs,d) : D.Cursor} {==}))

def named_tuple(+xs: K.Rows(),+k: Nat,+d: Nat,+f: Nat,+rt: Bool,+a: Tagged(k,13n)) ->
  {Nat.is_eq(k,8n) == False{} : Bool} & {loosened(k,d,rt) == False{} : Bool} & {first(xs,k,d,f) == D.At{f} : D.Cursor}:
  +e = CI.index(k,13n,a)
  ((%Equal.sym(Nat,k,13n,e) : {Nat.is_eq(_,8n) == False{} : Bool} {==}),
    (%Equal.sym(Nat,k,13n,e) : {loosened(_,d,rt) == False{} : Bool} {==}),
    (%Equal.sym(Nat,k,13n,e) : {first(xs,_,d,f) == D.At{f} : D.Cursor} {==}))

def named_enum(+xs: K.Rows(),+k: Nat,+d: Nat,+f: Nat,+rt: Bool,+a: Tagged(k,9n),+b: {D.nonnegative(d) == True{} : Bool}) ->
  {Nat.is_eq(k,8n) == False{} : Bool} & {loosened(k,d,rt) == True{} : Bool} & {first(xs,k,d,f) == E.declared(xs,d) : D.Cursor}:
  +e = CI.index(k,9n,a)
  ((%Equal.sym(Nat,k,9n,e) : {Nat.is_eq(_,8n) == False{} : Bool} {==}),
    (%Equal.sym(Nat,k,9n,e) : {loosened(_,d,rt) == True{} : Bool} b),
    (%Equal.sym(Nat,k,9n,e) : {first(xs,_,d,f) == E.declared(xs,d) : D.Cursor}
      %Equal.sym(Bool,D.nonnegative(d),True{},b) : {Bool.pick(D.Cursor,_,E.declared(xs,d),D.NoFields{}) == E.declared(xs,d) : D.Cursor} {==}))

# The bound of one level, split into the parts that the rule adds up.
def parts(+own: Nat,+last: Nat,+sum: Nat) -> Nat:
  Nat.add(own,Nat.add(last,sum))

def fixed_size(+z: Nat,+t: Nat,+l: Nat,+s: Nat) -> L.Le(z,parts(Nat.add(32n,Nat.add(z,t)),l,s)):
  L.chain(z,Nat.add(32n,Nat.add(z,t)),parts(Nat.add(32n,Nat.add(z,t)),l,s),
    L.chain(z,Nat.add(z,t),Nat.add(32n,Nat.add(z,t)),O.before(z,t),O.behind(32n,Nat.add(z,t))),O.before(Nat.add(32n,Nat.add(z,t)),Nat.add(l,s)))

def whole_sum(+o: Nat,+l: Nat,+s: Nat) -> L.Le(s,parts(o,l,s)):
  L.chain(s,Nat.add(l,s),parts(o,l,s),O.behind(l,s),O.behind(o,Nat.add(l,s)))

def record_sum(+z: Nat,+t: Nat,+l: Nat,+s: Nat) -> L.Le(Nat.add(z,s),parts(Nat.add(32n,Nat.add(z,t)),l,s)):
  L.total(z,s,Nat.add(32n,Nat.add(z,t)),Nat.add(l,s),
    L.chain(z,Nat.add(z,t),Nat.add(32n,Nat.add(z,t)),O.before(z,t),O.behind(32n,Nat.add(z,t))),O.behind(l,s))

def last_sum(+x: Nat,+l: Nat,+s: Nat) -> L.Le(Nat.add(8n,l),parts(Nat.add(32n,x),l,s)):
  L.total(8n,l,Nat.add(32n,x),Nat.add(l,s),Unit{},O.before(l,s))

def enum_sum(+z: Nat,+t: Nat,+l: Nat,+s: Nat) -> L.Le(Nat.add(Nat.add(t,s),8n),parts(Nat.add(32n,Nat.add(z,t)),l,s)):
  %AR.swap(8n,Nat.add(t,s)) : L.Le(_,parts(Nat.add(32n,Nat.add(z,t)),l,s))
  L.total(8n,Nat.add(t,s),32n,Nat.add(Nat.add(z,t),Nat.add(l,s)),Unit{},L.total(t,s,Nat.add(z,t),Nat.add(l,s),O.behind(z,t),O.behind(l,s)))

def Walk(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows()) -> E.Fields():
  +h => +zs => +j => +a => E.run(S.Visit{sub,rest},K.Checked{},h,xs,zs,j,a)

def Next(+sub: S.Schedule,+xs: K.Rows()) -> E.Child():
  +zs => +k => E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{k},0n)

def Cost(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat) -> Nat:
  G.cost(sub,rest,xs,ys,S.row_at(ys,i))

def size(+ys: K.Rows(),+i: Nat) -> Nat:
  S.frame_size(S.cell(S.row_at(ys,i),7n))

def tag(+ys: K.Rows(),+i: Nat) -> Nat:
  S.frame_size(S.cell(S.row_at(ys,i),11n))

def ending(+sub: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat) -> Nat:
  Bool.pick(Nat,G.ends(xs,S.row_at(ys,i)),G.score(sub,xs,ys,G.last(xs,S.row_at(ys,i))),0n)

# The largest payload, the tag, and a pointer for an owned region.
def pointed(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,+r: C.Reply,+ok: {TG.width(xs,ys,i) == True{} : Bool},+small: A.Small(Nat.add(m,8n)),
            good: O.Outcome(xs,ys,m,r)) -> O.Outcome(xs,ys,Nat.add(m,8n),E.tagged(K.Checked{},xs,i,r)):
  match r:
    case C.Failed{}: good
    case C.Width{+n,+zs}:
      (+log,+fit,+done,safe) = good
      Q.width(xs,ys,zs,log,i,n,m,done,safe,ok,fit,small)

def tagged_enum(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+n: Nat,+s: Nat,
                +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
                +ok: {TG.width(xs,ys,i) == True{} : Bool},+fit: A.Fits(n,s),+small: A.Small(Nat.add(Nat.add(tag(ys,i),s),8n))) ->
  O.Outcome(xs,ys,Nat.add(Nat.add(tag(ys,i),s),8n),E.payload(K.Checked{},xs,i,C.Width{n,zs})):
  +t = S.cell(S.row_at(ys,i),11n)
  +m = Nat.add(tag(ys,i),s)
  +most = Nat.add(m,8n)
  +close = A.down(m,most,O.before(m,8n),small)
  %Equal.sym(Nat,S.cell(S.row_at(zs,i),11n),t,P.cell(xs,ys,zs,log,i,11n,done,safe,{==},{==})) :
    O.Outcome(xs,ys,most,Bool.pick(C.Reply,Nat.is_lt(i,S.rows(zs)),E.tagged(K.Checked{},xs,i,E.plus(S.Exact{},_,n,zs)),C.Failed{}))
  O.only(xs,ys,most,Nat.is_lt(i,S.rows(zs)),E.tagged(K.Checked{},xs,i,E.plus(S.Exact{},t,n,zs)),Y.live(xs,ys,zs,log,i,done,safe,inside),
    pointed(xs,ys,i,m,E.plus(S.Exact{},t,n,zs),ok,small,
      O.plus(xs,ys,zs,log,t,n,tag(ys,i),s,O.word(t,tag(ys,i),N.self(tag(ys,i)),A.down(tag(ys,i),m,O.before(tag(ys,i),s),close)),fit,close,done,safe)))

def payload(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+s: Nat,+r: C.Reply,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            +ok: {TG.width(xs,ys,i) == True{} : Bool},+small: A.Small(Nat.add(Nat.add(tag(ys,i),s),8n)),good: O.Outcome(xs,ys,s,r)) ->
  O.Outcome(xs,ys,Nat.add(Nat.add(tag(ys,i),s),8n),E.payload(K.Checked{},xs,i,r)):
  match r:
    case C.Failed{}: good
    case C.Width{+n,+zs}:
      (+log,+fit,+done,safe) = good
      tagged_enum(xs,ys,zs,log,i,n,s,done,safe,inside,ok,fit,small)

def decided(+xs: K.Rows(),+k: Nat,+d: Nat,+z: Nat,+f: Nat,+a: Bool,+b: Bool,+c: Bool) -> E.Decision:
  Bool.pick(E.Decision,a,E.Fold{E.Record{},E.declared(xs,d),z},
    Bool.pick(E.Decision,b,E.Fold{E.Items{},D.At{f},0n},
      Bool.pick(E.Decision,c,E.Fold{E.Payloads{},E.declared(xs,d),0n},E.Fixed{z})))

def unrooted(+a: Bool,+b: Bool,x: {a == True{} : Bool},y: {Bool.and(a,b) == False{} : Bool}) -> {b == False{} : Bool}:
  %x : {Bool.and(_,b) == False{} : Bool} y

def needed(+c: Bool,+w: Bool,on: {c == True{} : Bool},ok: {Bool.or(Bool.not(c),w) == True{} : Bool}) -> {w == True{} : Bool}:
  %on : {Bool.or(Bool.not(_),w) == True{} : Bool} ok

def Decision(+xs: K.Rows(),+row: List<&2,Nat>,+a: Bool,+b: Bool,+c: Bool) -> E.Decision:
  decided(xs,S.cell(row,0n),S.cell(row,3n),S.cell(row,7n),S.cell(row,4n),a,b,c)

# A record that owns nothing swaps the sizes of its fields for frames.
def record(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
           +named: {TG.named(S.row_at(ys,i)) == True{} : Bool},+plain: {G.rooted(xs,S.row_at(ys,i)) == False{} : Bool},
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
           +small: A.Small(Cost(sub,rest,xs,ys,i)),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),
    E.run(S.Visit{sub,rest},K.Checked{},E.Record{},xs,zs,E.declared(xs,S.cell(S.row_at(ys,i),3n)),S.cell(S.row_at(ys,i),7n))):
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +z = S.cell(row,7n)
  +rt = D.root(S.row_at(xs,d))
  +s = sum(sub,rest,xs,ys,i)
  +u = size(ys,i)
  +m = Nat.add(u,s)
  +most = Cost(sub,rest,xs,ys,i)
  +close = A.down(m,most,record_sum(u,tag(ys,i),ending(sub,xs,ys,i),s),small)
  O.raised(xs,ys,m,most,E.run(S.Visit{sub,rest},K.Checked{},E.Record{},xs,zs,E.declared(xs,d),z),record_sum(u,tag(ys,i),ending(sub,xs,ys,i),s),
    group(E.Record{},sub,rest,xs,ys,zs,log,i,E.declared(xs,d),z,u,
      named_record(xs,k,d,S.cell(row,4n),rt,U.left(Nat.is_eq(k,8n),D.nonnegative(d),named),U.right(Nat.is_eq(k,8n),D.nonnegative(d),named),
        unrooted(TG.named(row),rt,named,plain)),
      done,safe,ok,O.word(z,u,N.self(u),A.down(u,m,O.before(u,s),close)),close,more))

def tuple(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
          +kind: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),13n) == True{} : Bool},
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
          +small: A.Small(Cost(sub,rest,xs,ys,i)),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.run(S.Visit{sub,rest},K.Checked{},E.Items{},xs,zs,D.At{S.cell(S.row_at(ys,i),4n)},0n)):
  +row = S.row_at(ys,i)
  +f = S.cell(row,4n)
  +s = sum(sub,rest,xs,ys,i)
  +most = Cost(sub,rest,xs,ys,i)
  O.raised(xs,ys,s,most,E.run(S.Visit{sub,rest},K.Checked{},E.Items{},xs,zs,D.At{f},0n),whole_sum(G.own(row),ending(sub,xs,ys,i),s),
    group(E.Items{},sub,rest,xs,ys,zs,log,i,D.At{f},0n,0n,
      named_tuple(xs,S.cell(row,0n),S.cell(row,3n),f,D.root(S.row_at(xs,S.cell(row,3n))),kind),
      done,safe,ok,M.zero(0n),A.down(s,most,whole_sum(G.own(row),ending(sub,xs,ys,i),s),small),more))

def enum(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
         +kind: {G.choice(S.row_at(ys,i)) == True{} : Bool},+wide: {TG.width(xs,ys,i) == True{} : Bool},
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
         +small: A.Small(Cost(sub,rest,xs,ys,i)),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),
    E.payload(K.Checked{},xs,i,E.run(S.Visit{sub,rest},K.Checked{},E.Payloads{},xs,zs,E.declared(xs,S.cell(S.row_at(ys,i),3n)),0n))):
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +s = sum(sub,rest,xs,ys,i)
  +l = ending(sub,xs,ys,i)
  +m = Nat.add(Nat.add(tag(ys,i),s),8n)
  +most = Cost(sub,rest,xs,ys,i)
  +r = E.run(S.Visit{sub,rest},K.Checked{},E.Payloads{},xs,zs,E.declared(xs,d),0n)
  O.raised(xs,ys,m,most,E.payload(K.Checked{},xs,i,r),enum_sum(size(ys,i),tag(ys,i),l,s),
    payload(xs,ys,i,s,r,inside,wide,A.down(m,most,enum_sum(size(ys,i),tag(ys,i),l,s),small),
      group(E.Payloads{},sub,rest,xs,ys,zs,log,i,E.declared(xs,d),0n,0n,
        named_enum(xs,k,d,S.cell(row,4n),D.root(S.row_at(xs,d)),U.left(Nat.is_eq(k,9n),D.nonnegative(d),kind),U.right(Nat.is_eq(k,9n),D.nonnegative(d),kind)),
        done,safe,ok,M.zero(0n),A.down(s,most,whole_sum(G.own(row),l,s),small),more)))

def aggregate(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+a: Bool,+b: Bool,+c: Bool,
              +ea: {TG.named(S.row_at(ys,i)) == a : Bool},+eb: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),13n) == b : Bool},+ec: {G.choice(S.row_at(ys,i)) == c : Bool},
              +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
              +plain: {G.rooted(xs,S.row_at(ys,i)) == False{} : Bool},
              +wide: {Bool.or(Bool.not(G.choice(S.row_at(ys,i))),TG.width(xs,ys,i)) == True{} : Bool},
              +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
              +small: A.Small(Cost(sub,rest,xs,ys,i)),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.aggregate(K.Checked{},xs,zs,i,Decision(xs,S.row_at(ys,i),a,b,c),Walk(sub,rest,xs))):
  match a b c:
    case True{} _ _: record(sub,rest,xs,ys,zs,log,i,ea,plain,done,safe,ok,small,more)
    case False{} True{} _: tuple(sub,rest,xs,ys,zs,log,i,eb,done,safe,ok,small,more)
    case False{} False{} True{}:
      enum(sub,rest,xs,ys,zs,log,i,ec,needed(G.choice(S.row_at(ys,i)),TG.width(xs,ys,i),ec,wide),done,safe,inside,ok,small,more)
    case False{} False{} False{}:
      +z = S.cell(S.row_at(ys,i),7n)
      +most = Cost(sub,rest,xs,ys,i)
      (log,O.word(z,most,fixed_size(size(ys,i),tag(ys,i),ending(sub,xs,ys,i),sum(sub,rest,xs,ys,i)),small),done,safe)

# Every column that the rule tests still holds its first value.
def decision(+xs: K.Rows(),+k: Nat,+d: Nat,+z: Nat,+f: Nat) -> E.Decision:
  decided(xs,k,d,z,f,Bool.and(Nat.is_eq(k,8n),D.nonnegative(d)),Nat.is_eq(k,13n),Bool.and(Nat.is_eq(k,9n),D.nonnegative(d)))

def decide(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log)) ->
  {E.decide(xs,S.row_at(zs,i)) == E.decide(xs,S.row_at(ys,i)) : E.Decision}:
  +new = S.row_at(zs,i)
  +old = S.row_at(ys,i)
  +goal = E.decide(xs,old)
  %Equal.sym(Nat,S.cell(new,0n),S.cell(old,0n),P.cell(xs,ys,zs,log,i,0n,done,safe,{==},{==})) :
    {decision(xs,_,S.cell(new,3n),S.cell(new,7n),S.cell(new,4n)) == goal : E.Decision}
  %Equal.sym(Nat,S.cell(new,3n),S.cell(old,3n),P.cell(xs,ys,zs,log,i,3n,done,safe,{==},{==})) :
    {decision(xs,S.cell(old,0n),_,S.cell(new,7n),S.cell(new,4n)) == goal : E.Decision}
  %Equal.sym(Nat,S.cell(new,7n),S.cell(old,7n),P.cell(xs,ys,zs,log,i,7n,done,safe,{==},{==})) :
    {decision(xs,S.cell(old,0n),S.cell(old,3n),_,S.cell(new,4n)) == goal : E.Decision}
  %Equal.sym(Nat,S.cell(new,4n),S.cell(old,4n),P.cell(xs,ys,zs,log,i,4n,done,safe,{==},{==})) :
    {decision(xs,S.cell(old,0n),S.cell(old,3n),S.cell(old,7n),_) == goal : E.Decision}
  {==}

def aggregated(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
               +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
               +plain: {G.rooted(xs,S.row_at(ys,i)) == False{} : Bool},
               +wide: {Bool.or(Bool.not(G.choice(S.row_at(ys,i))),TG.width(xs,ys,i)) == True{} : Bool},
               +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
               +small: A.Small(Cost(sub,rest,xs,ys,i)),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.aggregate(K.Checked{},xs,zs,i,E.decide(xs,S.row_at(zs,i)),Walk(sub,rest,xs))):
  +row = S.row_at(ys,i)
  %Equal.sym(E.Decision,E.decide(xs,S.row_at(zs,i)),E.decide(xs,row),decide(xs,ys,zs,log,i,done,safe)) :
    O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.aggregate(K.Checked{},xs,zs,i,_,Walk(sub,rest,xs)))
  aggregate(sub,rest,xs,ys,zs,log,i,TG.named(row),Nat.is_eq(S.cell(row,0n),13n),G.choice(row),{==},{==},{==},done,safe,inside,plain,wide,ok,small,more)

# A growing tail: the length and the frame of the last field.
def stops(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+q: Bool,
          +ok: {Bool.pick(Bool,G.ends(xs,S.row_at(ys,i)),Bool.and(Nat.is_lt(G.stop(S.row_at(ys,i)),S.rows(xs)),q),True{}) == True{} : Bool},
          +on: {G.ends(xs,S.row_at(ys,i)) == True{} : Bool}) -> {Bool.and(Nat.is_lt(G.stop(S.row_at(ys,i)),S.rows(xs)),q) == True{} : Bool}:
  G.chosen(G.ends(xs,S.row_at(ys,i)),Bool.and(Nat.is_lt(G.stop(S.row_at(ys,i)),S.rows(xs)),q),on,ok)

def grown(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          +on: {G.ends(xs,S.row_at(ys,i)) == True{} : Bool},
          +ok: {Bool.and(Nat.is_lt(G.stop(S.row_at(ys,i)),S.rows(xs)),G.query(sub,xs,ys,G.last(xs,S.row_at(ys,i)))) == True{} : Bool},
          +small: A.Small(Cost(sub,rest,xs,ys,i)),child: F.Queries(sub,xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.tail(K.Checked{},xs,i,X.Flagged{True{},zs},Next(sub,xs),Walk(sub,rest,xs))):
  +row = S.row_at(ys,i)
  +t = S.cell(row,16n)
  +k = G.last(xs,row)
  +n = G.score(sub,xs,ys,k)
  +a = Nat.is_lt(t,S.rows(xs))
  +b = G.query(sub,xs,ys,k)
  +l = ending(sub,xs,ys,i)
  +x = Nat.add(size(ys,i),tag(ys,i))
  +s = sum(sub,rest,xs,ys,i)
  +most = Cost(sub,rest,xs,ys,i)
  +same : {l == n : Nat} = %Equal.sym(Bool,G.ends(xs,row),True{},on) : {Bool.pick(Nat,_,n,0n) == n : Nat} {==}
  +fits : A.Small(Nat.add(8n,n)) = %same : A.Small(Nat.add(8n,_)) A.down(Nat.add(8n,l),most,last_sum(x,l,s),small)
  +r = E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{k},0n)
  %Equal.sym(Nat,S.cell(S.row_at(zs,i),16n),t,P.cell(xs,ys,zs,log,i,16n,done,safe,{==},{==})) :
    O.Outcome(xs,ys,most,Bool.pick(C.Reply,Bool.and(Nat.is_lt(i,S.rows(zs)),Nat.is_lt(_,S.rows(xs))),
      E.add(S.Exact{},8n,E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{D.wide(S.row_at(xs,_),10n)},0n)),C.Failed{}))
  O.only(xs,ys,most,Bool.and(Nat.is_lt(i,S.rows(zs)),a),E.add(S.Exact{},8n,r),
    Y.both(Nat.is_lt(i,S.rows(zs)),a,Y.live(xs,ys,zs,log,i,done,safe,inside),U.left(a,b,ok)),
    O.raised(xs,ys,Nat.add(8n,l),most,E.add(S.Exact{},8n,r),last_sum(x,l,s),
      %Equal.sym(Nat,l,n,same) : O.Outcome(xs,ys,Nat.add(8n,_),E.add(S.Exact{},8n,r))
      O.add(xs,ys,8n,8n,n,r,M.fit(8n,8n,Unit{},Unit{}),fits,
        child(zs,log,k,done,safe,U.right(a,b,ok),A.down(n,Nat.add(8n,n),O.behind(8n,n),fits)))))

def Told(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+r: X.Reply) -> Data:
  Y.Truthful(G.ends(xs,S.row_at(ys,i)),r)

def tail(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+r: X.Reply,
         +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+plain: {G.rooted(xs,S.row_at(ys,i)) == False{} : Bool},
         +last: {Bool.pick(Bool,G.ends(xs,S.row_at(ys,i)),Bool.and(Nat.is_lt(G.stop(S.row_at(ys,i)),S.rows(xs)),
           G.query(sub,xs,ys,G.last(xs,S.row_at(ys,i)))),True{}) == True{} : Bool},
         +wide: {Bool.or(Bool.not(G.choice(S.row_at(ys,i))),TG.width(xs,ys,i)) == True{} : Bool},
         +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
         +small: A.Small(Cost(sub,rest,xs,ys,i)),+told: Told(xs,ys,i,r),good: V.Good(xs,ys,r),
         child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.tail(K.Checked{},xs,i,r,Next(sub,xs),Walk(sub,rest,xs))):
  match r:
    case X.Failed{}: good
    case X.Flagged{True{},+zs}:
      (+log,+done,safe) = good
      grown(sub,rest,xs,ys,zs,log,i,done,safe,inside,told,
        stops(xs,ys,i,G.query(sub,xs,ys,G.last(xs,S.row_at(ys,i))),last,told),small,child)
    case X.Flagged{False{},+zs}:
      (+log,+done,safe) = good
      +kept : T.Safe(xs,ys,log) = safe
      O.only(xs,ys,Cost(sub,rest,xs,ys,i),Nat.is_lt(i,S.rows(zs)),E.aggregate(K.Checked{},xs,zs,i,E.decide(xs,S.row_at(zs,i)),Walk(sub,rest,xs)),
        Y.live(xs,ys,zs,log,i,done,kept,inside),aggregated(sub,rest,xs,ys,zs,log,i,done,kept,inside,plain,wide,ok,small,more))

def marked(+nm: Bool,+lt: Bool,+rt: Bool) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,nm,Bool.pick(Maybe<&2,Bool>,lt,Some{rt},None{}),Some{False{}})

def settled(+nm: Bool,+lt: Bool,+rt: Bool,ok: {Bool.or(Bool.not(nm),lt) == True{} : Bool}) ->
  {marked(nm,lt,rt) == Some{Bool.and(nm,rt)} : Maybe<&2,Bool>}:
  match nm lt:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: U.impossible({marked(True{},False{},rt) == Some{Bool.and(True{},rt)} : Maybe<&2,Bool>},ok)

def rootly(+xs: K.Rows(),+k: Nat,+d: Nat) -> Maybe<&2,Bool>:
  marked(Bool.and(Nat.is_eq(k,8n),D.nonnegative(d)),Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)))

def root(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
         ok: {Bool.or(Bool.not(TG.named(S.row_at(ys,i))),Nat.is_lt(G.decl(S.row_at(ys,i)),S.rows(xs))) == True{} : Bool}) ->
  {E.root(xs,S.row_at(zs,i)) == Some{G.rooted(xs,S.row_at(ys,i))} : Maybe<&2,Bool>}:
  +new = S.row_at(zs,i)
  +old = S.row_at(ys,i)
  +d = S.cell(old,3n)
  +goal : Maybe<&2,Bool> = Some{G.rooted(xs,old)}
  %Equal.sym(Nat,S.cell(new,0n),S.cell(old,0n),P.cell(xs,ys,zs,log,i,0n,done,safe,{==},{==})) :
    {rootly(xs,_,S.cell(new,3n)) == goal : Maybe<&2,Bool>}
  %Equal.sym(Nat,S.cell(new,3n),d,P.cell(xs,ys,zs,log,i,3n,done,safe,{==},{==})) :
    {rootly(xs,S.cell(old,0n),_) == goal : Maybe<&2,Bool>}
  settled(TG.named(old),Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)),ok)

# A root adds the frames of the fields that it owns.
def owned(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
          +on: {G.rooted(xs,S.row_at(ys,i)) == True{} : Bool},
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
          +small: A.Small(Cost(sub,rest,xs,ys,i)),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),
    E.run(S.Visit{sub,rest},K.Checked{},E.Owner{},xs,zs,E.declared(xs,S.cell(S.row_at(zs,i),3n)),0n)):
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +rt = D.root(S.row_at(xs,d))
  +a = Nat.is_eq(k,8n)
  +b = D.nonnegative(d)
  +named = U.left(Bool.and(a,b),rt,on)
  +s = sum(sub,rest,xs,ys,i)
  +l = ending(sub,xs,ys,i)
  +most = Cost(sub,rest,xs,ys,i)
  %Equal.sym(Nat,S.cell(S.row_at(zs,i),3n),d,P.cell(xs,ys,zs,log,i,3n,done,safe,{==},{==})) :
    O.Outcome(xs,ys,most,E.run(S.Visit{sub,rest},K.Checked{},E.Owner{},xs,zs,E.declared(xs,_),0n))
  O.raised(xs,ys,s,most,E.run(S.Visit{sub,rest},K.Checked{},E.Owner{},xs,zs,E.declared(xs,d),0n),whole_sum(G.own(row),l,s),
    group(E.Owner{},sub,rest,xs,ys,zs,log,i,E.declared(xs,d),0n,0n,
      named_owner(xs,k,d,S.cell(row,4n),rt,U.left(a,b,named),U.right(a,b,named),U.right(Bool.and(a,b),rt,on)),
      done,safe,ok,M.zero(0n),A.down(s,most,whole_sum(G.own(row),l,s),small),more))

def owner(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+b: Bool,
          +test: {G.rooted(xs,S.row_at(ys,i)) == b : Bool},+done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
          +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},e: G.Ending(sub,xs,ys,i),
          +wide: {Bool.or(Bool.not(G.choice(S.row_at(ys,i))),TG.width(xs,ys,i)) == True{} : Bool},
          +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
          +small: A.Small(Cost(sub,rest,xs,ys,i)),child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.owner(K.Checked{},xs,zs,i,Some{b},Next(sub,xs),Walk(sub,rest,xs))):
  match b:
    case True{}: owned(sub,rest,xs,ys,zs,log,i,test,done,safe,ok,small,more)
    case False{}:
      (+one,+two,three) = e
      tail(sub,rest,xs,ys,i,E.tailed(K.Checked{},xs,zs,i),inside,test,three,wide,ok,small,Q.truth(xs,ys,zs,log,i,done,safe,one),
        Q.tailed(xs,ys,zs,log,i,done,safe,G.other(G.rooted(xs,S.row_at(ys,i)),TG.allowed(xs,ys,i),two,test)),child,more)

def Declared(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) -> Data:
  {Bool.or(Bool.not(TG.named(S.row_at(ys,i))),Nat.is_lt(G.decl(S.row_at(ys,i)),S.rows(xs))) == True{} : Bool}

def choose(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+named: Declared(xs,ys,i),e: G.Ending(sub,xs,ys,i),
           +wide: {Bool.or(Bool.not(G.choice(S.row_at(ys,i))),TG.width(xs,ys,i)) == True{} : Bool},
           +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
           +small: A.Small(Cost(sub,rest,xs,ys,i)),child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.choose(K.Checked{},xs,zs,i,Next(sub,xs),Walk(sub,rest,xs))):
  O.only(xs,ys,Cost(sub,rest,xs,ys,i),Nat.is_lt(i,S.rows(zs)),E.owner(K.Checked{},xs,zs,i,E.root(xs,S.row_at(zs,i)),Next(sub,xs),Walk(sub,rest,xs)),
    Y.live(xs,ys,zs,log,i,done,safe,inside),
    %Equal.sym(Maybe<&2,Bool>,E.root(xs,S.row_at(zs,i)),Some{G.rooted(xs,S.row_at(ys,i))},root(xs,ys,zs,log,i,done,safe,named)) :
      O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.owner(K.Checked{},xs,zs,i,_,Next(sub,xs),Walk(sub,rest,xs)))
    owner(sub,rest,xs,ys,zs,log,i,G.rooted(xs,S.row_at(ys,i)),{==},done,safe,inside,e,wide,ok,small,child,more))

def constant(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+n: Nat,+x: Nat,+r: Nat,+low: {Bool.and(Bool.not(Z.high(64n,n)),Nat.is_le(S.region_abs(n),32n)) == True{} : Bool},
             done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log)) -> O.Outcome(xs,ys,Nat.add(Nat.add(32n,x),r),C.Width{n,zs}):
  (log,M.grow(n,32n,Nat.add(Nat.add(32n,x),r),low,L.chain(32n,Nat.add(32n,x),Nat.add(Nat.add(32n,x),r),O.before(32n,x),O.before(Nat.add(32n,x),r))),done,safe)

def self(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+r: X.Reply,good: V.Good(xs,ys,r),
         +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+named: Declared(xs,ys,i),e: G.Ending(sub,xs,ys,i),
         +wide: {Bool.or(Bool.not(G.choice(S.row_at(ys,i))),TG.width(xs,ys,i)) == True{} : Bool},
         +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
         +small: A.Small(Cost(sub,rest,xs,ys,i)),child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.self(K.Checked{},xs,i,r,Next(sub,xs),Walk(sub,rest,xs))):
  match r:
    case X.Failed{}: good
    case X.Flagged{True{},+zs}:
      (+log,done,safe) = good
      constant(xs,ys,zs,log,32n,Nat.add(size(ys,i),tag(ys,i)),Nat.add(ending(sub,xs,ys,i),sum(sub,rest,xs,ys,i)),{==},done,safe)
    case X.Flagged{False{},+zs}:
      (+log,+done,safe) = good
      choose(sub,rest,xs,ys,zs,log,i,done,safe,inside,named,e,wide,ok,small,child,more)

def image(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+r: X.Reply,good: V.Good(xs,ys,r),
          +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+array: Q.Element(xs,ys,i),+named: Declared(xs,ys,i),e: G.Ending(sub,xs,ys,i),
          +wide: {Bool.or(Bool.not(G.choice(S.row_at(ys,i))),TG.width(xs,ys,i)) == True{} : Bool},
          +ok: {G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)) == True{} : Bool},
          +small: A.Small(Cost(sub,rest,xs,ys,i)),child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.image(K.Checked{},xs,i,r,Next(sub,xs),Walk(sub,rest,xs))):
  match r:
    case X.Failed{}: good
    case X.Flagged{True{},+zs}:
      (+log,done,safe) = good
      constant(xs,ys,zs,log,24n,Nat.add(size(ys,i),tag(ys,i)),Nat.add(ending(sub,xs,ys,i),sum(sub,rest,xs,ys,i)),{==},done,safe)
    case X.Flagged{False{},+zs}:
      (+log,+done,safe) = good
      self(sub,rest,xs,ys,i,K.self(K.Checked{},xs,zs,i),Q.repeated(xs,ys,zs,log,i,done,safe,inside,array),inside,named,e,wide,ok,small,child,more)

# A level that passed the entry condition computes its frame.
def level(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          facts: G.Facts(sub,rest,xs,ys,i),+small: A.Small(Cost(sub,rest,xs,ys,i)),child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,Cost(sub,rest,xs,ys,i),E.allow(K.Checked{},B.small(i),
    E.image(K.Checked{},xs,i,E.imaged(K.Checked{},xs,zs,i),Next(sub,xs),Walk(sub,rest,xs)))):
  (+one,+two,+three,+four,+five,six) = facts
  +row = S.row_at(ys,i)
  +call = RG.call(xs,ys,i)
  +more_image = Bool.or(Nat.is_ne(S.cell(row,0n),5n),Bool.or(Nat.is_ne(S.cell(row,9n),3n),TG.image(xs,ys,S.cell(row,1n))))
  O.only(xs,ys,Cost(sub,rest,xs,ys,i),B.small(i),E.image(K.Checked{},xs,i,E.imaged(K.Checked{},xs,zs,i),Next(sub,xs),Walk(sub,rest,xs)),one,
    image(sub,rest,xs,ys,i,E.imaged(K.Checked{},xs,zs,i),Q.imaged(xs,ys,zs,log,i,done,safe,U.left(call,more_image,two)),
      inside,U.right(call,more_image,two),three,G.ending(sub,xs,ys,i,four),five,six,small,child,more))

# The stored frame is justified by the bound of the first table.
def sized(+h: Bool,+x: Nat,+r: Nat,+n: Nat,ok: {Bool.and(Bool.not(h),Nat.is_le(r,n)) == True{} : Bool}) ->
  {Nat.is_le(Bool.pick(Nat,h,x,r),n) == True{} : Bool}:
  match h:
    case False{}: ok
    case True{}: U.impossible({Nat.is_le(x,n) == True{} : Bool},ok)

def write(+s: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+r: C.Reply,+shape: {J.valid(s,True{}) == True{} : Bool},
          +ok: {G.query(s,xs,ys,i) == True{} : Bool},+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          good: O.Outcome(xs,ys,G.score(s,xs,ys,i),r)) -> O.Outcome(xs,ys,G.score(s,xs,ys,i),FC.write(i,r)):
  match r:
    case C.Failed{}: good
    case C.Width{+n,+zs}:
      (+log,+fit,+done,safe) = good
      +kept : T.Safe(xs,ys,log) = safe
      +op : QE.Query = QE.Frame{i,n,s}
      +c = Nat.is_le(S.frame_size(n),G.score(s,xs,ys,i))
      O.only(xs,ys,G.score(s,xs,ys,i),Nat.is_lt(i,S.rows(zs)),C.Width{n,FC.changed(zs,i,n)},Y.live(xs,ys,zs,log,i,done,kept,inside),
        (T.Query{log,op},fit,T.queried(xs,ys,zs,log,op,done),
          Y.both(T.allows(op,xs,ys),T.safe(xs,ys,log),
            Y.both(J.valid(s,True{}),Bool.and(G.query(s,xs,ys,i),c),shape,
              Y.both(G.query(s,xs,ys,i),c,ok,sized(Z.high(64n,n),n,S.region_abs(n),G.score(s,xs,ys,i),fit))),kept)))

def stored(+h: Bool,+x: Nat,+c: Nat,on: {h == True{} : Bool},le: L.Le(Bool.pick(Nat,h,x,0n),c)) -> L.Le(x,c):
  %on : L.Le(Bool.pick(Nat,_,x,0n),c) le

def evaluate(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
             +shape: {J.valid(S.Query{S.Visit{sub,rest}},True{}) == True{} : Bool},+out: {X.outside(i,ys) == False{} : Bool},
             +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.query(S.Query{S.Visit{sub,rest}},xs,ys,i) == True{} : Bool},
             +small: A.Small(G.score(S.Query{S.Visit{sub,rest}},xs,ys,i)),child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,G.score(S.Query{S.Visit{sub,rest}},xs,ys,i),Bool.pick(C.Reply,Bool.and(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},i)),
    Bool.pick(C.Reply,FC.hit(zs,i),C.Width{FC.cached(zs,i),zs},FC.write(i,E.allow(K.Checked{},B.small(i),
      E.image(K.Checked{},xs,i,E.imaged(K.Checked{},xs,zs,i),Next(sub,xs),Walk(sub,rest,xs))))),C.Failed{})):
  +s : S.Schedule = S.Query{S.Visit{sub,rest}}
  +n = G.score(s,xs,ys,i)
  +old = G.cached(ys,i)
  +cost = Cost(sub,rest,xs,ys,i)
  +lv = G.reached(sub,rest,xs,ys,i,ok,out)
  +one = U.left(B.small(i),Bool.and(G.images(xs,ys,i),
    Bool.and(Bool.or(Bool.not(TG.named(S.row_at(ys,i))),Nat.is_lt(G.decl(S.row_at(ys,i)),S.rows(xs))),
      Bool.and(G.tail(xs,ys,i,G.query(sub,xs,ys,G.last(xs,S.row_at(ys,i)))),
        Bool.and(Bool.or(Bool.not(G.choice(S.row_at(ys,i))),TG.width(xs,ys,i)),G.fields(S.Visit{sub,rest},xs,ys,S.row_at(ys,i)))))),lv)
  +inside = SH.inside(i,ys,out)
  +value : {n == S.region_max(old,cost) : Nat} =
    %Equal.sym(Nat,n,Bool.pick(Nat,X.outside(i,ys),0n,S.region_max(old,cost)),G.amount(sub,rest,xs,ys,i)) : {_ == S.region_max(old,cost) : Nat}
    %Equal.sym(Bool,X.outside(i,ys),False{},out) : {Bool.pick(Nat,_,0n,S.region_max(old,cost)) == S.region_max(old,cost) : Nat}
    {==}
  +miss = E.allow(K.Checked{},B.small(i),E.image(K.Checked{},xs,i,E.imaged(K.Checked{},xs,zs,i),Next(sub,xs),Walk(sub,rest,xs)))
  O.only(xs,ys,n,Bool.and(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},i)),
    Bool.pick(C.Reply,FC.hit(zs,i),C.Width{FC.cached(zs,i),zs},FC.write(i,miss)),
    Y.both(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},i),Y.live(xs,ys,zs,log,i,done,safe,inside),B.width(i,one)),
    O.pick(xs,ys,n,FC.hit(zs,i),C.Width{FC.cached(zs,i),zs},FC.write(i,miss),
      +on => (log,O.word(FC.cached(zs,i),n,stored(FC.hit(zs,i),S.frame_size(FC.cached(zs,i)),n,on,
        (%done : L.Le(SF.read(SF.Frame{i},_),n) H.history(sub,rest,xs,ys,log,i,safe,shape,ok,out))),small),done,safe),
      +off => write(s,xs,ys,i,miss,shape,ok,inside,
        O.raised(xs,ys,cost,n,miss,(%Equal.sym(Nat,n,S.region_max(old,cost),value) : L.Le(cost,_) JO.maxRight(old,cost)),
          level(sub,rest,xs,ys,zs,log,i,done,safe,inside,G.opened(sub,rest,xs,ys,i,lv),
            A.down(cost,S.region_max(old,cost),JO.maxRight(old,cost),(%value : A.Small(_) small)),child,more)))))

def branch(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+n: Nat,+b: Bool,+v: C.Reply,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),go: @+out: {b == False{} : Bool} -> O.Outcome(xs,ys,n,v)) ->
  O.Outcome(xs,ys,n,Bool.pick(C.Reply,b,C.Width{0n,zs},v)):
  match b:
    case True{}: (log,M.zero(n),done,safe)
    case False{}: go({==})

def entry(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+b: Bool,+test: {X.outside(i,ys) == b : Bool},
          +shape: {J.valid(S.Query{S.Visit{sub,rest}},True{}) == True{} : Bool},
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.query(S.Query{S.Visit{sub,rest}},xs,ys,i) == True{} : Bool},
          +small: A.Small(G.score(S.Query{S.Visit{sub,rest}},xs,ys,i)),child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) ->
  O.Outcome(xs,ys,G.score(S.Query{S.Visit{sub,rest}},xs,ys,i),E.query(K.Checked{},xs,zs,i,Next(sub,xs),Walk(sub,rest,xs))):
  +n = G.score(S.Query{S.Visit{sub,rest}},xs,ys,i)
  +v = Bool.pick(C.Reply,Bool.and(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},i)),
    Bool.pick(C.Reply,FC.hit(zs,i),C.Width{FC.cached(zs,i),zs},FC.write(i,E.allow(K.Checked{},B.small(i),
      E.image(K.Checked{},xs,i,E.imaged(K.Checked{},xs,zs,i),Next(sub,xs),Walk(sub,rest,xs))))),C.Failed{})
  +now = Equal.trans(Bool,X.outside(i,zs),X.outside(i,ys),b,GP.outside(xs,ys,zs,log,i,done,safe),test)
  %Equal.sym(Bool,X.outside(i,zs),b,now) : O.Outcome(xs,ys,n,Bool.pick(C.Reply,_,C.Width{0n,zs},v))
  branch(xs,ys,zs,log,n,b,v,done,safe,+out => evaluate(sub,rest,xs,ys,zs,log,i,shape,Equal.trans(Bool,X.outside(i,ys),b,False{},test,out),done,safe,ok,small,child,more))

def Phase(+s: S.Schedule,q: Bool,+xs: K.Rows(),+ys: K.Rows()) -> Type:
  match q:
    case True{}: F.Queries(s,xs,ys)
    case False{}: F.Fields(s,xs,ys)

def queries(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+shape: {J.valid(S.Query{S.Visit{sub,rest}},True{}) == True{} : Bool},
            child: F.Queries(sub,xs,ys),more: F.Fields(S.Visit{sub,rest},xs,ys)) -> F.Queries(S.Query{S.Visit{sub,rest}},xs,ys):
  +zs => +log => +k => +done => +safe => +ok => +small =>
    entry(sub,rest,xs,ys,zs,log,k,X.outside(k,ys),{==},shape,done,safe,ok,small,child,more)

def run(+s: S.Schedule,+q: Bool,+xs: K.Rows(),+ys: K.Rows(),+shape: {J.valid(s,q) == True{} : Bool}) -> Phase(s,q,xs,ys):
  match s q:
    case S.Query{S.Visit{+sub,+rest}} True{}:
      queries(sub,rest,xs,ys,shape,run(sub,True{},xs,ys,U.left(J.valid(sub,True{}),J.valid(rest,False{}),shape)),
        W.loop(sub,rest,xs,ys,run(sub,True{},xs,ys,U.left(J.valid(sub,True{}),J.valid(rest,False{}),shape)),
          run(rest,False{},xs,ys,U.right(J.valid(sub,True{}),J.valid(rest,False{}),shape))))
    case S.Visit{+sub,+rest} False{}:
      W.loop(sub,rest,xs,ys,run(sub,True{},xs,ys,U.left(J.valid(sub,True{}),J.valid(rest,False{}),shape)),
        run(rest,False{},xs,ys,U.right(J.valid(sub,True{}),J.valid(rest,False{}),shape)))
    case S.NoChild{} True{}: +zs => +log => +k => +done => +safe => +ok => +small => U.impossible(Empty,ok)
    case S.NoChild{} False{}: U.impossible(F.Fields(S.NoChild{},xs,ys),shape)
    case S.Exhausted{} False{}: +g => +zs => +log => +at => +acc => +a => +done => +safe => +ok => +fit => +small => U.impossible(Empty,ok)
    case S.Exhausted{} True{}: U.impossible(F.Queries(S.Exhausted{},xs,ys),shape)
    case S.Visit{+sub,+rest} True{}: U.impossible(F.Queries(S.Visit{sub,rest},xs,ys),shape)
    case S.Query{+x} False{}: U.impossible(F.Fields(S.Query{x},xs,ys),shape)
    case S.Query{S.NoChild{}} True{}: U.impossible(F.Queries(S.Query{S.NoChild{}},xs,ys),shape)
    case S.Query{S.Exhausted{}} True{}: +zs => +log => +k => +done => +safe => +ok => +small => U.impossible(Empty,ok)
    case S.Query{S.Query{+x}} True{}: U.impossible(F.Queries(S.Query{S.Query{x}},xs,ys),shape)

# An accepted call always answers, within the bound of its own condition.
def total(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+ok: {G.allowed(xs,ys,i) == True{} : Bool}) ->
  O.Outcome(xs,ys,G.score(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,i),
    E.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),K.Checked{},E.Owner{},xs,ys,D.At{i},0n)):
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +a = G.query(s,xs,ys,i)
  +b = Bool.not(Z.high(63n,G.score(s,xs,ys,i)))
  run(s,True{},xs,ys,J.schedule(1n+S.rows(ys),1n+S.rows(xs)))(ys,T.Start{},i,{==},{==},U.left(a,b,ok),RT.small(Z.high(63n,G.score(s,xs,ys,i)),U.right(a,b,ok)))
