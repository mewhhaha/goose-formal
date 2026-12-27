import Base
import ./Capture.bend as C
import ./FlatScanClassify.bend as A
import ./FlatScanEntry.bend as E
import ./FlatScanFold.bend as F
import ./FlatScanMemoSource.bend as Q
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./FlatScanSize.bend as V
import ./FlatScanSkip.bend as U
import ./FlatScanWalk.bend as H
import ./FlatScanWrite.bend as W
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as L
import ./SizeGraph.bend as J
import ./StorageGraph.bend as I
import ./TailRule.bend as K

def yes(xs: K.Rows(),ys: K.Rows()) -> S.Value:
  X.value(xs,X.Flagged{True{},ys})

def resize(+r: S.Value,+i: S.Value,+j: S.Value,+out: S.Value,
           same: {i == j : S.Value},
           read: {E.size(r,i) == out : S.Value}) ->
  {E.size(r,j) == out : S.Value}:
  %same : {E.size(r,_) == out : S.Value}
  read

def positive(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,
             inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
             result: {X.classify(xs,ys,i,S.Exact{}) == D.Sized{D.Class1{},zs} : D.Reply}) ->
  {E.size(E.record(xs,ys),S.word(i)) == yes(xs,zs) : S.Value}:
  +r = X.classify(xs,ys,i,S.Exact{})
  +value = E.size(E.record(xs,ys),S.word(i))
  %Equal.sym(S.Value,value,A.one(D.value(xs,r)),A.decision(xs,ys,i,inside,eight)) :
    {_ == yes(xs,zs) : S.Value}
  %Equal.sym(D.Reply,r,D.Sized{D.Class1{},zs},result) : {A.one(D.value(xs,_)) == yes(xs,zs) : S.Value}
  {==}

# The setter is called only on a normal exit or a break. A field
# fault or exhausted visit budget propagates through the shared let.
def args(xs: K.Rows(),ys: K.Rows(),i: S.Value,b: Bool,e: G.Env) -> G.Env:
  G.Bind{68n,S.bit(b),G.Bind{67n,S.word(6n),G.Bind{66n,i,G.Bind{65n,E.record(xs,ys),e}}}}

def context(+xs: K.Rows(),+ys: K.Rows(),+b: Bool,e: G.Env) -> G.Env:
  G.Bind{6n,S.bit(b),G.Bind{0n,E.record(xs,ys),G.Bind{196n,X.value(xs,X.Flagged{b,ys}),e}}}

def call(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+b: Bool,+e: G.Env) ->
  {G.execute(C.body10(),args(xs,ys,S.word(i),b,e),S.Exact{}) ==
   M.callee6(E.record(xs,ys),S.word(i),S.word(6n),S.bit(b)) : S.Value}:
  {==}

def rest(code: G.Expr) -> G.Expr:
  G.Let{0n,G.Second{G.Name{196n}},U.suffix(code)}

def publish(e: G.Env,v: S.Value,code: G.Expr,p: S.Policy) -> S.Value:
  S.chain(v,+u => G.execute(rest(code),G.Bind{196n,u,e},p))

def done(b: Bool,v: S.Value) -> S.Value:
  S.chain(v,+w => S.apply(~S.pair,S.bit(b),w))

# Carry the original key symbolically while the revised table and
# the final flag are unpacked. This also checks the setter argument order.
def reading(+xs: K.Rows(),+ys: K.Rows(),+b: Bool,+e: G.Env,+code: G.Expr,+p: S.Policy,+i: S.Value) -> S.Value:
  S.bind(i,+key => G.execute(code,args(xs,ys,key,b,context(xs,ys,b,e)),p))

def selected(+xs: K.Rows(),+ys: K.Rows(),+b: Bool,+e: G.Env,+code: G.Expr,+p: S.Policy) ->
  {publish(e,X.value(xs,X.Flagged{b,ys}),code,p) ==
   done(b,reading(xs,ys,b,e,code,p,G.lookup(e,1n))) : S.Value}:
  {==}

def saved(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+b: Bool) ->
  {done(b,M.callee6(E.record(xs,ys),S.word(i),S.word(6n),S.bit(b))) ==
   E.save(S.word(i),X.value(xs,X.Flagged{b,ys})) : S.Value}:
  {==}

def apply(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+b: Bool,+e: G.Env,
          key: {G.lookup(e,1n) == S.word(i) : S.Value}) ->
  {publish(e,X.value(xs,X.Flagged{b,ys}),C.body10(),S.Exact{}) ==
   E.save(S.word(i),X.value(xs,X.Flagged{b,ys})) : S.Value}:
  +v = X.value(xs,X.Flagged{b,ys})
  +out = E.save(S.word(i),v)
  +a = reading(xs,ys,b,e,C.body10(),S.Exact{},G.lookup(e,1n))
  +written = G.execute(C.body10(),args(xs,ys,S.word(i),b,context(xs,ys,b,e)),S.Exact{})
  +setter = M.callee6(E.record(xs,ys),S.word(i),S.word(6n),S.bit(b))
  %Equal.sym(S.Value,publish(e,v,C.body10(),S.Exact{}),done(b,a),selected(xs,ys,b,e,C.body10(),S.Exact{})) : {_ == out : S.Value}
  %Equal.sym(S.Value,G.lookup(e,1n),S.word(i),key) : {done(b,reading(xs,ys,b,e,C.body10(),S.Exact{},_)) == out : S.Value}
  %Equal.sym(S.Value,written,setter,call(xs,ys,i,b,context(xs,ys,b,e))) : {done(b,_) == out : S.Value}
  saved(xs,ys,i,b)

def save(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+ts: K.Rows(),+id: Nat,+b: Bool) ->
  {publish(R.base(xs,ys,zs,id),X.value(xs,X.Flagged{b,ts}),C.body10(),S.Exact{}) ==
   E.save(S.word64(id),X.value(xs,X.Flagged{b,ts})) : S.Value}:
  apply(xs,ts,S.bits64(id),b,R.base(xs,ys,zs,id),{==})

def store(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+a: Z.Action) ->
  {publish(R.base(xs,ys,zs,id),F.value(False{},xs,a),C.body10(),S.Exact{}) == E.save(S.word64(id),F.value(False{},xs,a)) : S.Value}:
  match a:
    case Z.Fault{}: {==}
    case Z.More{_,_,_}: {==}
    case Z.Finished{j,b,True{},ts}: save(xs,ys,zs,ts,id,b)
    case Z.Finished{j,b,False{},ts}: save(xs,ys,zs,ts,id,False{})

def finish(+xs: K.Rows(),+i: Nat,+a: Z.Action,fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {E.save(S.word(i),F.value(False{},xs,a)) == X.value(xs,Z.finish(i,a)) : S.Value}:
  match a:
    case Z.Fault{}: {==}
    case Z.More{_,_,_}: {==}
    case Z.Finished{j,b,True{},ts}: W.commit(xs,ts,i,b,fits)
    case Z.Finished{j,b,False{},ts}: W.commit(xs,ts,i,False{},fits)

def run(+xs: K.Rows(),+zs: K.Rows(),+i: Nat) -> Z.Action:
  Z.walk(1n+S.rows(xs),K.Checked{},xs,zs,R.first(xs,zs,i),False{})

def outcome(+xs: K.Rows(),+zs: K.Rows(),+i: Nat) -> S.Value:
  E.save(S.word(i),F.value(False{},xs,run(xs,zs,i)))

def route(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+x: G.Expr,+code: G.Expr,+p: S.Policy,+v: S.Value,+out: S.Value,
          go: {G.execute(x,R.base(xs,ys,zs,id),p) == v : S.Value},
          settled: {publish(R.base(xs,ys,zs,id),v,code,p) == out : S.Value}) ->
  {G.execute(U.rest(x,code),G.Bind{28n,yes(xs,zs),V.base(xs,ys,id)},p) == out : S.Value}:
  +e = R.base(xs,ys,zs,id)
  %Equal.sym(S.Value,G.execute(x,e,p),v,go) : {publish(e,_,code,p) == out : S.Value}
  settled

def source(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+x: G.Expr,+action: Z.Action,
           ok: {G.execute(x,R.base(xs,ys,zs,id),S.Exact{}) == F.value(False{},xs,action) : S.Value}) ->
  {G.execute(U.rest(x,C.body10()),G.Bind{28n,yes(xs,zs),V.base(xs,ys,id)},S.Exact{}) ==
   E.save(S.word64(id),F.value(False{},xs,action)) : S.Value}:
  +v = F.value(False{},xs,action)
  route(xs,ys,zs,id,x,C.body10(),S.Exact{},v,E.save(S.word64(id),v),ok,store(xs,ys,zs,id,action))

def frame(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+p: S.Policy,+size: G.Expr,+next: G.Expr,+out: S.Value,
          ok: {G.execute(size,V.base(xs,ys,id),p) == yes(xs,zs) : S.Value},
          done: {G.execute(next,G.Bind{28n,yes(xs,zs),V.base(xs,ys,id)},p) == out : S.Value}) ->
  {G.execute(U.frame(size,next),U.entry(xs,ys,id),p) == out : S.Value}:
  +env = V.base(xs,ys,id)
  %Equal.sym(S.Value,G.execute(size,env,p),yes(xs,zs),ok) :
    {S.chain(_,+v => G.execute(next,G.Bind{28n,v,env},p)) == out : S.Value}
  done

def captured(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+action: Z.Action,
             valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
             miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             one: {E.size(E.record(xs,ys),S.word64(id)) == yes(xs,zs) : S.Value},
             go: {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}) ==
                  F.value(False{},xs,action) : S.Value}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) == E.save(S.word64(id),F.value(False{},xs,action)) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +out = E.save(S.word64(id),F.value(False{},xs,action))
  +size = V.site(xs,ys,id)
  +x = R.selected(xs,ys,id)
  +next = U.rest(x,C.body10())
  +a = E.size(E.record(xs,ys),S.word64(id))
  +b = G.execute(size,V.base(xs,ys,id),S.Exact{})
  +ok = Equal.trans(S.Value,b,a,yes(xs,zs),Equal.sym(S.Value,a,b,V.agreement(xs,ys,id)),one)
  %Equal.sym(S.Value,v,Q.miss(xs,ys,id,S.Exact{},C.tree()),
    U.missing(xs,ys,v,Q.miss(xs,ys,id,S.Exact{},C.tree()),Q.captured(xs,ys,id,S.Exact{},None{},valid,inside,fits,miss))) :
    {_ == out : S.Value}
  U.before(xs,ys,id,U.frame(size,next),out,S.Exact{},C.tree(),U.prepared(xs,ys,id),
    frame(xs,ys,zs,id,S.Exact{},size,next,out,ok,source(xs,ys,zs,id,x,action,go)))

# Retain the scan and the write as continuations while the true
# branch is selected. Neither child has to run to establish this law.
def chose(+xs: K.Rows(),+zs: K.Rows(),+v: S.Value,-go: @+s: S.Value -> S.Value,-put: @+s: S.Value -> S.Value,
          one: {v == yes(xs,zs) : S.Value}) ->
  {S.chain(v,+pair => S.bind(S.second(pair),+s =>
     put(S.choose(S.first(pair),go(s),S.apply(~S.pair,S.bit(False{}),s))))) ==
   put(go(E.record(xs,zs))) : S.Value}:
  %Equal.sym(S.Value,v,yes(xs,zs),one) :
    {S.chain(_,+pair => S.bind(S.second(pair),+s =>
       put(S.choose(S.first(pair),go(s),S.apply(~S.pair,S.bit(False{}),s))))) ==
     put(go(E.record(xs,zs))) : S.Value}
  {==}

def generated(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
              one: {E.size(E.record(xs,ys),S.word64(id)) == yes(xs,zs) : S.Value}) ->
  {E.miss(E.record(xs,ys),S.word64(id)) ==
   E.save(S.word64(id),E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id))) : S.Value}:
  +r = E.record(xs,ys)
  +i = S.word64(id)
  chose(xs,zs,E.size(r,i),+s => E.walk(r,s,i),+v => E.save(i,v),one)

def saving(+i: S.Value,+v: S.Value,+out: S.Value,
           same: {v == out : S.Value}) -> {E.save(i,v) == E.save(i,out) : S.Value}:
  %same : {E.save(i,v) == E.save(i,_) : S.Value}
  {==}

def series(+first: S.Value,+miss: S.Value,+walked: S.Value,+last: S.Value,
           one: {first == miss : S.Value},two: {miss == walked : S.Value},three: {walked == last : S.Value}) ->
  {first == last : S.Value}:
  Equal.trans(S.Value,first,miss,last,one,Equal.trans(S.Value,miss,walked,last,two,three))

def model(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+action: Z.Action,
          valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
          inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
          fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
          miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
          one: {E.size(E.record(xs,ys),S.word64(id)) == yes(xs,zs) : S.Value},
          go: {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) ==
               F.value(False{},xs,action) : S.Value}) ->
  {M.run(xs,ys,id) == E.save(S.word64(id),F.value(False{},xs,action)) : S.Value}:
  +i = S.word64(id)
  +r = E.record(xs,ys)
  +v = E.walk(r,E.record(xs,zs),i)
  +a = F.value(False{},xs,action)
  series(M.run(xs,ys,id),E.miss(r,i),E.save(i,v),E.save(i,a),
    U.missing(xs,ys,M.run(xs,ys,id),E.miss(r,i),Q.model(xs,ys,id,None{},valid,inside,fits,miss)),
    generated(xs,ys,zs,id,one),saving(i,v,a,go))

# After a class-one size, both declaration lookups and all subsequent
# reads are from the returned rows. The caller never reuses the incoming
# table, even when the first ordinary field ends the scan.
def choose(+live: Bool,+declared: Bool,+out: X.Reply,
           inside: {live == True{} : Bool},actual: {declared == True{} : Bool}) ->
  {Bool.pick(X.Reply,Bool.and(live,declared),out,X.Failed{}) == out : X.Reply}:
  %Equal.sym(Bool,live,True{},inside) : {Bool.pick(X.Reply,Bool.and(_,declared),out,X.Failed{}) == out : X.Reply}
  %Equal.sym(Bool,declared,True{},actual) : {Bool.pick(X.Reply,_,out,X.Failed{}) == out : X.Reply}
  {==}

def scan(+xs: K.Rows(),+zs: K.Rows(),+i: Nat,
         inside: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool},
         actual: {Nat.is_lt(R.declaration(zs,i),S.rows(xs)) == True{} : Bool}) ->
  {Z.scan(K.Checked{},xs,zs,i) == Z.finish(i,run(xs,zs,i)) : X.Reply}:
  choose(Nat.is_lt(i,S.rows(zs)),Nat.is_lt(R.declaration(zs,i),S.rows(xs)),Z.finish(i,run(xs,zs,i)),inside,actual)

def guarded(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,
            eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
            allowed: {J.allowed(xs,ys,i) == True{} : Bool},
            result: {X.classify(xs,ys,i,S.Exact{}) == D.Sized{D.Class1{},zs} : D.Reply}) ->
  {Z.miss(K.Checked{},xs,ys,i) == Z.scan(K.Checked{},xs,zs,i) : X.Reply}:
  +k = S.cell(S.row_at(ys,i),0n)
  +r = X.classify(xs,ys,i,S.Exact{})
  +a = Z.after(K.Checked{},xs,i,r)
  +out = Z.scan(K.Checked{},xs,zs,i)
  %Equal.sym(Bool,Nat.is_eq(k,8n),True{},eight) :
    {Bool.pick(X.Reply,_,K.allow(K.Checked{},J.allowed(xs,ys,i),a),Z.write(ys,i,False{})) == out : X.Reply}
  %Equal.sym(Bool,J.allowed(xs,ys,i),True{},allowed) : {K.allow(K.Checked{},_,a) == out : X.Reply}
  %Equal.sym(D.Reply,r,D.Sized{D.Class1{},zs},result) : {Z.after(K.Checked{},xs,i,_) == out : X.Reply}
  {==}

def replied(+xs: K.Rows(),+value: S.Value,+out: S.Value,+a: X.Reply,+b: X.Reply,+c: X.Reply,
            one: {value == X.value(xs,a) : S.Value},
            two: {a == b : X.Reply},three: {b == c : X.Reply},
            end: {out == X.value(xs,c) : S.Value}) -> {value == out : S.Value}:
  %Equal.sym(S.Value,value,X.value(xs,a),one) : {_ == out : S.Value}
  %Equal.sym(X.Reply,a,b,two) : {X.value(xs,_) == out : S.Value}
  %Equal.sym(X.Reply,b,c,three) : {X.value(xs,_) == out : S.Value}
  Equal.sym(S.Value,out,X.value(xs,c),end)

def rule(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,
         valid: {X.outside(i,ys) == False{} : Bool},
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         +fits: {D.valid_key(S.Exact{},i) == True{} : Bool},
         miss: {Q.cache(ys,i) == None{} : Maybe<&2,D.Class>},
         guard: {Z.miss(K.Checked{},xs,ys,i) == Z.scan(K.Checked{},xs,zs,i) : X.Reply},
         step: {Z.scan(K.Checked{},xs,zs,i) == Z.finish(i,run(xs,zs,i)) : X.Reply}) ->
  {X.value(xs,Z.run(K.Checked{},xs,ys,i)) == outcome(xs,zs,i) : S.Value}:
  +value = X.value(xs,Z.run(K.Checked{},xs,ys,i))
  +m = Z.miss(K.Checked{},xs,ys,i)
  +a = run(xs,zs,i)
  +out = outcome(xs,zs,i)
  replied(xs,value,out,m,Z.scan(K.Checked{},xs,zs,i),Z.finish(i,a),
    U.missing(xs,ys,value,X.value(xs,m),Q.rule(K.Checked{},xs,ys,i,None{},valid,inside,fits,miss)),
    guard,step,finish(xs,i,a,fits))

def admits(+b: Bool,yes: {b == True{} : Bool}) -> H.Holds(b):
  %Equal.sym(Bool,b,True{},yes) : H.Holds(_)
  Unit{}

def current(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+p: S.Policy,+c: D.Class,
            result: {X.classify(xs,ys,i,p) == D.Sized{c,zs} : D.Reply}) ->
  {S.rows(zs) == S.rows(ys) : Nat}:
  %result : L.Held(L.Count{},S.rows(ys),_)
  L.frame(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),L.Count{},p,xs,ys,D.At{i},D.Class0{},{==})

# Join the three observations before instantiating the actual fold.
def join(+model: S.Value,+rule: S.Value,+src: S.Value,+out: S.Value,
         source: {src == out : S.Value},one: {model == out : S.Value},two: {rule == out : S.Value}) ->
  {model == src : S.Value} & {rule == src : S.Value}:
  +proof = Equal.sym(S.Value,src,out,source)
  (Equal.trans(S.Value,model,out,src,one,proof),Equal.trans(S.Value,rule,out,src,two,proof))

# Retain the action while changing only the notation for the key.
def stored(+xs: K.Rows(),+x: S.Value,+i: S.Value,+id: S.Value,+a: Z.Action,+b: Z.Action,
           key: {i == id : S.Value},same: {a == b : Z.Action},
           step: {x == E.save(i,F.value(False{},xs,a)) : S.Value}) ->
  {x == E.save(id,F.value(False{},xs,b)) : S.Value}:
  %key : {x == E.save(_,F.value(False{},xs,b)) : S.Value}
  %same : {x == E.save(i,F.value(False{},xs,_)) : S.Value}
  step

def observed(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+a: Z.Action,
             +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
             +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             +one: {E.size(E.record(xs,ys),S.word64(id)) == yes(xs,zs) : S.Value},
             go: {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}) == F.value(False{},xs,a) : S.Value},
             ran: {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) == F.value(False{},xs,a) : S.Value},
             answered: {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == E.save(S.word64(id),F.value(False{},xs,a)) : S.Value}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +out = E.save(S.word64(id),F.value(False{},xs,a))
  +src = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  join(M.run(xs,ys,id),X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))),src,out,
    captured(xs,ys,zs,id,a,valid,inside,fits,miss,one,go),
    model(xs,ys,zs,id,a,valid,inside,fits,miss,one,ran),answered)

def checked(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
            +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
            allowed: {J.allowed(xs,ys,S.bits64(id)) == True{} : Bool},
            +result: {X.classify(xs,ys,S.bits64(id),S.Exact{}) == D.Sized{D.Class1{},zs} : D.Reply},
            +actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
            +ok: {H.simple(1n+S.rows(xs),xs,zs,R.first(xs,zs,S.bits64(id))) == True{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +inside = I.inside(S.bits64(id),ys,valid)
  +i = S.bits64(id)
  +still : {Nat.is_lt(i,S.rows(zs)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(zs),S.rows(ys),current(xs,ys,zs,i,S.Exact{},D.Class1{},result)) : {Nat.is_lt(i,_) == True{} : Bool}
    inside
  +simple = H.simple(1n+S.rows(xs),xs,zs,R.first(xs,zs,i))
  +one = resize(E.record(xs,ys),S.word(i),S.word64(id),yes(xs,zs),{==},
    positive(xs,ys,zs,i,inside,eight,result))
  +a = R.run(xs,ys,zs,id,S.Exact{},K.Checked{},still,actual,admits(simple,ok))
  +b = R.model(xs,ys,zs,id,K.Checked{},still,actual,admits(simple,ok))
  +walk = Z.walk(1n+S.rows(xs),K.Checked{},xs,zs,R.first(xs,zs,i),False{})
  +value = X.value(xs,Z.run(K.Checked{},xs,ys,i))
  observed(xs,ys,zs,id,walk,valid,inside,fits,miss,one,a,b,
    stored(xs,value,S.word(i),S.word64(id),run(xs,zs,i),walk,{==},{==},
      rule(xs,ys,zs,i,valid,inside,fits,miss,guarded(xs,ys,zs,i,eight,allowed,result),scan(xs,zs,i,still,actual))))
