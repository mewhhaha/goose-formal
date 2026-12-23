import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Model.bend as M
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./Enlarge.bend as E
import ./RootNumber.bend as N
import ./RootLists.bend as Lists
import ./RootKeys.bend as Keys
import ./RootStore.bend as R

# The condition of check_root_head for the same key.
def head_rule(+i: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(i),S.word(0n)),
    S.binary(S.And{},S.Exact{},S.calculate(S.Minus{},True{},S.Exact{},S.word(0n),S.word(i)),
      S.calculate(S.Minus{},True{},S.Exact{},S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.word(i)),S.word(1n))))

# The condition of check_root_index for the receiver with the new row.
def index_rule(+owner: S.Value, +i: Nat, +v: S.Value) -> S.Value:
  +key = Keys.decoded(i)
  +nodes = S.length(S.member(owner,11n))
  +symbols = S.length(S.member(owner,12n))
  S.binary(S.And{},S.Exact{},R.fits(v),S.choose(S.binary(S.SignedGe{},S.Exact{},S.word(i),S.word(0n)),
    S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},nodes,S.word(0n)),Keys.limited(Keys.next(S.word(i)))),
    S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},symbols,S.word(0n)),Keys.limited(Keys.next(key)))))

def guarded(+rule: S.Value, +value: S.Value) -> S.Value:
  S.choose(rule,value,S.Fault{})

def owner(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: S.Value) -> S.Value:
  S.update(S.apply(~S.push_row,S.table(rows),row),Lists.receiver(rows,xs,ys),10n)

# R.index after its receiver has been evaluated.
def body(+owner: S.Value, +i: Nat, +v: S.Value) -> S.Value:
  +key = Keys.decoded(i)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),R.put(True{},owner,Keys.next(S.word(i)),S.word(i),v),
    S.seq(key,R.put(False{},owner,Keys.next(key),key,v)))

def appended(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +row: S.Value) -> S.Value:
  S.bind(owner(rows,xs,ys,row),+now => S.seq(now,guarded(index_rule(now,i,S.word(S.rows(rows))),body(now,i,S.cast32(S.Exact{},S.word(S.rows(rows)))))))

def model(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +head: S.Value, +b: S.Value, +c: S.Value, +fresh: S.Value) -> S.Value:
  S.seq(head,S.seq(head,S.seq(b,S.seq(c,S.choose(S.apply(~S.listed,S.table(rows),R.probe(head,b,c)),Lists.receiver(rows,xs,ys),fresh)))))

def row(+head: S.Value, +a: Nat, +b: Nat, +c: Nat) -> S.Value:
  R.cells(S.cast32(S.Exact{},S.word(a)),S.cast32(S.Exact{},S.word(b)),S.cast32(S.Exact{},S.word(c)),S.cast32(S.Exact{},head))

def shape(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Nat, +head: S.Value, +fresh: S.Value) -> S.Value:
  model(rows,xs,ys,head,S.cast32(S.Exact{},S.word(b)),S.cast32(S.Exact{},S.word(c)),fresh)

def checked(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) ->
  {G.eval(K.enforce(C.tree(),Req.rules()),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}) ==
   shape(rows,xs,ys,B.low(64n,value),B.low(64n,root),B.low(64n,kind),guarded(head_rule(B.low(64n,value)),R.reads(xs,ys,B.low(64n,value))),
     appended(rows,xs,ys,B.low(64n,value),row(guarded(head_rule(B.low(64n,value)),R.reads(xs,ys,B.low(64n,value))),B.low(64n,value),B.low(64n,root),B.low(64n,kind)))) : S.Value}:
  {==}

def plain(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) ->
  {shape(rows,xs,ys,B.low(64n,value),B.low(64n,root),B.low(64n,kind),R.reads(xs,ys,B.low(64n,value)),
     R.appended(rows,xs,ys,B.low(64n,value),row(R.reads(xs,ys,B.low(64n,value)),B.low(64n,value),B.low(64n,root),B.low(64n,kind)))) ==
   G.eval(C.tree(),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}) : S.Value}:
  {==}

def condition(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) ->
  {G.eval(Req.entry(),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}) ==
   R.entry(rows,xs,ys,B.low(64n,value),B.low(64n,root),B.low(64n,kind)) : S.Value}:
  {==}

# An accepted key is not negated past the smallest i64.
def finished(+safe: Bool, +t: Nat, +long: Bool, +rest: S.Value,
             ok: {S.choose(S.bit(long),R.and(Keys.limited(Keys.next(S.checked(safe,t))),rest),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {S.bit(safe) == S.bit(True{}) : S.Value}:
  match safe long:
    case True{} _: {==}
    case False{} True{}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},Keys.refuse(True{},ok))
    case False{} False{}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},E.conflict(Keys.holds(False{},ok)))

def negated(+safe: Bool, +a: Nat, +long: Bool, +rest: S.Value,
            ok: {S.choose(S.bit(long),R.and(Keys.limited(Keys.next(Keys.step(S.checked(safe,a)))),rest),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {S.binary(S.And{},S.Exact{},S.bit(safe),S.calculate(S.Minus{},True{},S.Exact{},S.checked(safe,a),S.word(1n))) == S.bit(True{}) : S.Value}:
  match safe long:
    case True{} _: finished(S.safe(S.Minus{},63n,a,1n),S.difference(64n,a,1n),long,rest,ok)
    case False{} True{}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},Keys.refuse(True{},ok))
    case False{} False{}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},E.conflict(Keys.holds(False{},ok)))

def head_side(+up: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat,
              ok: {S.choose(S.bit(up),R.side(xs,n,S.word(i)),R.side(ys,n,Keys.decoded(i))) == S.bit(True{}) : S.Value}) ->
  {R.or(S.bit(up),S.binary(S.And{},S.Exact{},S.calculate(S.Minus{},True{},S.Exact{},S.word(0n),S.word(i)),
      S.calculate(S.Minus{},True{},S.Exact{},S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.word(i)),S.word(1n)))) == S.bit(True{}) : S.Value}:
  match up:
    case True{}: {==}
    case False{}:
      +a = S.difference(64n,0n,i)
      negated(S.safe(S.Minus{},63n,0n,i),a,Cmp.is_ge(Z.compare(S.rows(ys),0n)),R.reached(ys,n,Keys.decoded(i)),ok)

def first(+a: S.Value, +b: S.Value, both: {a == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value}) -> {a == S.bit(True{}) : S.Value}:
  (yes,rest) = both
  yes

def index_side(+up: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat,
               ok: {S.choose(S.bit(up),R.side(xs,n,S.word(i)),R.side(ys,n,Keys.decoded(i))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(up),Keys.pass(xs,S.word(i)),Keys.pass(ys,Keys.decoded(i))) == S.bit(True{}) : S.Value}:
  match up:
    case True{}:
      +long = Cmp.is_ge(Z.compare(S.rows(xs),0n))
      first(Keys.pass(xs,S.word(i)),R.reached(xs,n,S.word(i)),R.before(long,True{},i,R.reached(xs,n,S.word(i)),ok))
    case False{}:
      +long = Cmp.is_ge(Z.compare(S.rows(ys),0n))
      +a = S.difference(64n,0n,i)
      first(Keys.pass(ys,Keys.decoded(i)),R.reached(ys,n,Keys.decoded(i)),
        R.between(long,S.safe(S.Minus{},63n,0n,i),a,R.reached(ys,n,Keys.decoded(i)),ok))

def fresh_rule(+fits: Bool, +rest: S.Value, one: {fits == True{} : Bool}, two: {rest == S.bit(True{}) : S.Value}) ->
  {R.and(S.bit(fits),rest) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,fits,True{},one) : {R.and(S.bit(_),rest) == S.bit(True{}) : S.Value}
    two

def allowed(+rule: S.Value, +value: S.Value, ok: {rule == S.bit(True{}) : S.Value}) -> {guarded(rule,value) == value : S.Value}:
  %Equal.sym(S.Value,rule,S.bit(True{}),ok) : {guarded(_,value) == value : S.Value}
    {==}

def admitted(+rows: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
             ok: {R.and(S.bit(Keys.fit(S.rows(rows))),Keys.entry(xs,ys,i)) == S.bit(True{}) : S.Value}) ->
  {guarded(R.and(S.bit(Keys.fit(S.rows(rows))),Keys.entry(xs,ys,i)),body(Lists.receiver(zs,xs,ys),i,S.cast32(S.Exact{},S.word(S.rows(rows))))) ==
   body(Lists.receiver(zs,xs,ys),i,S.cast32(S.Exact{},S.word(S.rows(rows)))) : S.Value}:
  allowed(R.and(S.bit(Keys.fit(S.rows(rows))),Keys.entry(xs,ys,i)),body(Lists.receiver(zs,xs,ys),i,S.cast32(S.Exact{},S.word(S.rows(rows)))),ok)

# The heads are the same before and after the push, so the condition on
# them carries over to any receiver with a new row.
def same_append(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +row: S.Value,
                +ok: {R.and(S.bit(Keys.fit(S.rows(rows))),Keys.entry(xs,ys,i)) == S.bit(True{}) : S.Value}) ->
  {appended(rows,xs,ys,i,row) == R.appended(rows,xs,ys,i,row) : S.Value}:
  match row:
    case S.Fault{}: {==}
    case S.Good{S.PendingRow{cells}}: admitted(rows,S.extend_cells(rows,cells),xs,ys,i,ok)
    case S.Good{S.Row{cells}}: admitted(rows,S.extend_rows(rows,cells),xs,ys,i,ok)
    case S.Good{S.Bit{_}}: {==}
    case S.Good{S.Word{_}}: {==}
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}

def joined(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Nat, +head: S.Value,
           +rule: S.Value, one: {rule == S.bit(True{}) : S.Value},
           two: {appended(rows,xs,ys,a,row(head,a,b,c)) == R.appended(rows,xs,ys,a,row(head,a,b,c)) : S.Value}) ->
  {shape(rows,xs,ys,a,b,c,guarded(rule,head),appended(rows,xs,ys,a,row(guarded(rule,head),a,b,c))) ==
   shape(rows,xs,ys,a,b,c,head,R.appended(rows,xs,ys,a,row(head,a,b,c))) : S.Value}:
  +goal = shape(rows,xs,ys,a,b,c,head,R.appended(rows,xs,ys,a,row(head,a,b,c)))
  %Equal.sym(S.Value,guarded(rule,head),head,allowed(rule,head,one)) :
    {shape(rows,xs,ys,a,b,c,_,appended(rows,xs,ys,a,row(_,a,b,c))) == goal : S.Value}
  %Equal.sym(S.Value,appended(rows,xs,ys,a,row(head,a,b,c)),R.appended(rows,xs,ys,a,row(head,a,b,c)),two) :
    {shape(rows,xs,ys,a,b,c,head,_) == goal : S.Value}
    {==}

def selected(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Nat,
             fits: {Keys.fit(S.rows(rows)) == True{} : Bool},
             +ok: {S.choose(S.bit(Cmp.is_ge(Z.compare(a,0n))),R.side(xs,S.rows(rows),S.word(a)),R.side(ys,S.rows(rows),Keys.decoded(a))) == S.bit(True{}) : S.Value}) ->
  {shape(rows,xs,ys,a,b,c,guarded(head_rule(a),R.reads(xs,ys,a)),appended(rows,xs,ys,a,row(guarded(head_rule(a),R.reads(xs,ys,a)),a,b,c))) ==
   shape(rows,xs,ys,a,b,c,R.reads(xs,ys,a),R.appended(rows,xs,ys,a,row(R.reads(xs,ys,a),a,b,c))) : S.Value}:
  +up = Cmp.is_ge(Z.compare(a,0n))
  +n = S.rows(rows)
  joined(rows,xs,ys,a,b,c,R.reads(xs,ys,a),head_rule(a),head_side(up,xs,ys,a,n,ok),
    same_append(rows,xs,ys,a,row(R.reads(xs,ys,a),a,b,c),
      fresh_rule(Keys.fit(n),Keys.entry(xs,ys,a),fits,index_side(up,xs,ys,a,n,ok))))

def agreed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Nat,
           parts: R.Conjuncts(Keys.fit(a),Keys.fit(b),Keys.fit(c),Keys.fit(S.rows(rows)),S.descending(rows,0n,3n,True{}),
             S.choose(S.bit(Cmp.is_ge(Z.compare(a,0n))),R.side(xs,S.rows(rows),S.word(a)),R.side(ys,S.rows(rows),Keys.decoded(a))))) ->
  {shape(rows,xs,ys,a,b,c,guarded(head_rule(a),R.reads(xs,ys,a)),appended(rows,xs,ys,a,row(guarded(head_rule(a),R.reads(xs,ys,a)),a,b,c))) ==
   shape(rows,xs,ys,a,b,c,R.reads(xs,ys,a),R.appended(rows,xs,ys,a,row(R.reads(xs,ys,a),a,b,c))) : S.Value}:
  (ka,kb,kc,kn,sorted,ok) = parts
  selected(rows,xs,ys,a,b,c,kn,ok)

def through(+run: S.Value, +one: S.Value, +two: S.Value, +answer: S.Value, a: {run == one : S.Value}, b: {one == two : S.Value}, c: {two == answer : S.Value}) ->
  {run == answer : S.Value}:
  Equal.trans(S.Value,run,one,answer,a,Equal.trans(S.Value,one,two,answer,b,c))

def Safety.calls(rows,xs,ys,value,root,kind,allowed):
  +rows = rows
  +xs = xs
  +ys = ys
  +value = value
  +root = root
  +kind = kind
  +a = B.low(64n,value)
  +b = B.low(64n,root)
  +c = B.low(64n,kind)
  +head = R.reads(xs,ys,a)
  through(G.eval(K.enforce(C.tree(),Req.rules()),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}),
    shape(rows,xs,ys,a,b,c,guarded(head_rule(a),head),appended(rows,xs,ys,a,row(guarded(head_rule(a),head),a,b,c))),
    shape(rows,xs,ys,a,b,c,head,R.appended(rows,xs,ys,a,row(head,a,b,c))),
    G.eval(C.tree(),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}),
    checked(rows,xs,ys,value,root,kind),
    agreed(rows,xs,ys,a,b,c,
      R.conjuncts(Keys.fit(a),Keys.fit(b),Keys.fit(c),Keys.fit(S.rows(rows)),S.descending(rows,0n,3n,True{}),
        S.choose(S.bit(Cmp.is_ge(Z.compare(a,0n))),R.side(xs,S.rows(rows),S.word(a)),R.side(ys,S.rows(rows),Keys.decoded(a))),
        %condition(rows,xs,ys,value,root,kind) : {_ == S.bit(True{}) : S.Value} allowed)),
    plain(rows,xs,ys,value,root,kind))
