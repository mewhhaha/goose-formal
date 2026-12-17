import Base
import ./Query.bend as Q
import ./Revision.bend as V
import ./Semantics.bend as S
import ./Signed.bend as Z

# This layout example models a signed negative cache sentinel. A hit
# preserves every cell. A miss changes only the requested width.
def width(image: Bool, run: Bool) -> Nat:
  Bool.pick(Nat,image,24n,Bool.pick(Nat,run,32n,8n))

def old(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def sign(xs: List<&2,List<&2,Nat>>, i: Nat) -> Cmp:
  Z.compare(old(xs,i),0n)

def changed(xs: List<&2,List<&2,Nat>>, i: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,0n,v)

def choice(c: Cmp, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Atom:
  match c:
    case LT{}: V.pair(0n,changed(xs,i,v),v)
    case _: V.pair(0n,xs,old(xs,i))

def result(+xs: List<&2,List<&2,Nat>>, +i: Nat, a: Bool, b: Bool) -> S.Atom:
  choice(sign(xs,i),xs,i,width(a,b))

def start(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{V.owner(0n,xs)}

def enabled(xs: List<&2,List<&2,Nat>>, i: Nat) -> Bool:
  Nat.is_lt(i,S.rows(xs))

def test(p: S.Value, i: Nat) -> S.Value:
  S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.member(p,0n)))

def write(+p: S.Value, i: Nat, +size: S.Value, gate: S.Value) -> S.Value:
  update = S.update(S.apply(~S.revise,S.member(p,0n),S.apply(~S.pair,S.word(i),
    S.apply(~S.pair,S.word(0n),size))),p,0n)
  S.chain(S.seq(p,S.seq(size,S.choose(gate,update,S.Fault{}))),+q => S.apply(~S.pair,size,q))

def miss(p: S.Value, i: Nat, a: Bool, b: Bool, gate: S.Value) -> S.Value:
  size = S.choose(S.bit(a),S.word(24n),S.choose(S.bit(b),S.word(32n),S.word(8n)))
  S.bind(size,+v => write(p,i,v,gate))

def lookup(+p: S.Value, i: Nat, a: Bool, b: Bool, gate: S.Value, +prior: S.Value) -> S.Value:
  S.seq(prior,S.choose(S.binary(S.SignedGe{},S.Exact{},prior,S.word(0n)),
    S.apply(~S.pair,prior,p),miss(p,i,a,b,gate)))

def fetch(p: S.Value, i: Nat) -> S.Value:
  S.apply(~S.column,S.member(p,0n),S.apply(~S.pair,S.word(i),S.word(0n)))

def entry(+xs: List<&2,List<&2,Nat>>, +i: Nat, a: Bool, b: Bool, gate: S.Value) -> S.Value:
  lookup(start(xs),i,a,b,gate,fetch(start(xs),i))

def commit(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, ok: {enabled(xs,i) == True{} : Bool}) ->
  {write(start(xs),i,S.word(v),S.bit(True{})) == S.Good{V.pair(0n,changed(xs,i,v),v)} : S.Value}:
  %Equal.sym(S.Value,V.change(0n,xs,i,0n,v),start(changed(xs,i,v)),V.write(0n,xs,i,0n,v,ok)) :
    {S.chain(_,+p => S.apply(~S.pair,S.word(v),p)) == S.Good{V.pair(0n,changed(xs,i,v),v)} : S.Value}
  {==}

def allocation(+a: Bool, +b: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat,
               ok: {enabled(xs,i) == True{} : Bool}) ->
  {miss(start(xs),i,a,b,S.bit(True{})) == S.Good{choice(LT{},xs,i,width(a,b))} : S.Value}:
  match a b:
    case True{} _: commit(xs,i,24n,ok)
    case False{} True{}: commit(xs,i,32n,ok)
    case False{} False{}: commit(xs,i,8n,ok)

def read_case(+c: Cmp, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
              ok: {enabled(xs,i) == True{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_ge(c)),V.output(0n,xs,i,0n),miss(start(xs),i,a,b,S.bit(True{}))) ==
    S.Good{choice(c,xs,i,width(a,b))} : S.Value}:
  match c:
    case LT{}: allocation(a,b,xs,i,ok)
    case EQ{}: {==}
    case GT{}: {==}

def lookup_ok(+xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
              +ok: {enabled(xs,i) == True{} : Bool}) ->
  {entry(xs,i,a,b,S.bit(True{})) == S.Good{result(xs,i,a,b)} : S.Value}:
  %Equal.sym(Bool,enabled(xs,i),True{},ok) :
    {lookup(start(xs),i,a,b,S.bit(True{}),S.within(_,S.word(old(xs,i)))) == S.Good{result(xs,i,a,b)} : S.Value}
  read_case(sign(xs,i),xs,i,a,b,ok)

def checked(+xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
            ok: {S.bit(enabled(xs,i)) == S.bit(True{}) : S.Value}) ->
  {entry(xs,i,a,b,S.bit(enabled(xs,i))) == entry(xs,i,a,b,S.bit(True{})) : S.Value}:
  %Equal.sym(S.Value,S.bit(enabled(xs,i)),S.bit(True{}),ok) :
    {entry(xs,i,a,b,_) == entry(xs,i,a,b,S.bit(True{})) : S.Value}
  {==}

# K.enforce inserts each precondition after binding all arguments.
# Prove the same postcondition with and without those checks.
def invoke(+checked: Bool, +p: S.Value, +i: Nat, a: Bool, b: Bool) -> S.Value:
  +gate = Bool.pick(S.Value,checked,test(p,i),S.bit(True{}))
  S.seq(p,S.choose(gate,lookup(p,i,a,b,gate,fetch(p,i)),S.Fault{}))

def called(+checked: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
           +ok: {enabled(xs,i) == True{} : Bool}) ->
  {invoke(checked,start(xs),i,a,b) == S.Good{result(xs,i,a,b)} : S.Value}:
  match checked:
    case False{}: lookup_ok(xs,i,a,b,ok)
    case True{}:
      %Equal.sym(Bool,enabled(xs,i),True{},ok) :
        {S.choose(S.bit(_),entry(xs,i,a,b,S.bit(_)),S.Fault{}) == S.Good{result(xs,i,a,b)} : S.Value}
      lookup_ok(xs,i,a,b,ok)

def expose(v: S.Value) -> S.Value:
  S.bind(v,+p => S.bind(S.second(p),+q => S.bind(S.first(p),+r => S.apply(~S.pair,r,q))))

def resume(checked: Bool, i: Nat, prior: S.Value) -> S.Value:
  S.bind(prior,+v => S.bind(S.second(v),+p => S.bind(S.first(v),+x =>
    expose(invoke(checked,p,i,False{},False{})))))

def exposed(+c: Cmp, +xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {expose(S.Good{choice(c,xs,i,8n)}) == S.Good{choice(c,xs,i,8n)} : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def following(+checked: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
              ok: {enabled(xs,i) == True{} : Bool}) ->
  {resume(checked,i,S.Good{V.pair(0n,xs,v)}) == S.Good{choice(sign(xs,i),xs,i,8n)} : S.Value}:
  %Equal.sym(S.Value,invoke(checked,start(xs),i,False{},False{}),S.Good{result(xs,i,False{},False{})},
    called(checked,xs,i,False{},False{},ok)) : {expose(_) == S.Good{choice(sign(xs,i),xs,i,8n)} : S.Value}
  exposed(sign(xs,i),xs,i)

def positive(+a: Bool, +b: Bool) -> {Z.compare(width(a,b),0n) == GT{} : Cmp}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def stored(+xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
           ok: {enabled(xs,i) == True{} : Bool}) ->
  {sign(changed(xs,i,width(a,b)),i) == GT{} : Cmp}:
  %Equal.sym(Nat,old(changed(xs,i,width(a,b)),i),width(a,b),
    V.read(xs,i,0n,width(a,b),V.active(enabled(xs,i),ok))) : {Z.compare(_,0n) == GT{} : Cmp}
  positive(a,b)

def preserved(+c: Cmp, +checked: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
              +ok: {enabled(xs,i) == True{} : Bool}, same: {sign(xs,i) == c : Cmp}) ->
  {resume(checked,i,S.Good{choice(c,xs,i,width(a,b))}) == S.Good{choice(c,xs,i,width(a,b))} : S.Value}:
  match c:
    case LT{}:
      +v = width(a,b)
      +ys = changed(xs,i,v)
      %Equal.sym(S.Value,resume(checked,i,S.Good{V.pair(0n,ys,v)}),S.Good{choice(sign(ys,i),ys,i,8n)},
        following(checked,ys,i,v,V.length(xs,i,0n,v,ok))) :
        {_ == S.Good{V.pair(0n,ys,v)} : S.Value}
      %Equal.sym(Cmp,sign(ys,i),GT{},stored(xs,i,a,b,ok)) :
        {S.Good{choice(_,ys,i,8n)} == S.Good{V.pair(0n,ys,v)} : S.Value}
      %V.read(xs,i,0n,v,V.active(enabled(xs,i),ok)) : {V.output(0n,ys,i,0n) == S.Good{V.pair(0n,ys,_)} : S.Value}
      {==}
    case EQ{}:
      %same : {resume(checked,i,V.output(0n,xs,i,0n)) == S.Good{choice(_,xs,i,8n)} : S.Value}
      following(checked,xs,i,old(xs,i),ok)
    case GT{}:
      %same : {resume(checked,i,V.output(0n,xs,i,0n)) == S.Good{choice(_,xs,i,8n)} : S.Value}
      following(checked,xs,i,old(xs,i),ok)

def repeated(+checked: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, pad: Bool, a: Bool, b: Bool) -> S.Value:
  S.choose(S.bit(pad),S.Good{V.pair(0n,xs,0n)},resume(checked,i,invoke(checked,start(xs),i,a,b)))

def expected(+xs: List<&2,List<&2,Nat>>, i: Nat, pad: Bool, a: Bool, b: Bool) -> S.Atom:
  Bool.pick(S.Atom,pad,V.pair(0n,xs,0n),result(xs,i,a,b))

def twice(+pad: Bool, +checked: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
          ok: {S.choose(S.bit(pad),S.bit(True{}),S.bit(enabled(xs,i))) == S.bit(True{}) : S.Value}) ->
  {repeated(checked,xs,i,pad,a,b) == S.Good{expected(xs,i,pad,a,b)} : S.Value}:
  match pad:
    case True{}: {==}
    case False{}:
      +valid = V.bound(enabled(xs,i),ok)
      %Equal.sym(S.Value,invoke(checked,start(xs),i,a,b),S.Good{result(xs,i,a,b)},
        called(checked,xs,i,a,b,valid)) : {resume(checked,i,_) == S.Good{result(xs,i,a,b)} : S.Value}
      preserved(sign(xs,i),checked,xs,i,a,b,valid,{==})

# The inlined Wasm carries the original header length through both
# calls. A miss can change cells but never changes that header.
def last(+o: Cmp, c: Cmp, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  Q.load(1n,o,S.choose(S.bit(Cmp.is_lt(c)),
    Q.load(1n,o,S.Good{choice(LT{},xs,i,8n)}),V.output(0n,xs,i,0n)))

def exit(again: Bool, o: Cmp, c: Cmp, xs: List<&2,List<&2,Nat>>, i: Nat, v: Nat) -> S.Value:
  match again:
    case True{}: last(o,c,xs,i)
    case False{}: S.Good{V.pair(0n,xs,v)}

def update(again: Bool, +o: Cmp, xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  +ys = changed(xs,i,v)
  Q.load(1n,o,exit(again,o,sign(ys,i),ys,i,v))

def dispatch(+again: Bool, +o: Cmp, +xs: List<&2,List<&2,Nat>>, +i: Nat, a: Bool, b: Bool) -> S.Value:
  S.choose(S.bit(Bool.not(a)),
    S.choose(S.bit(Bool.not(b)),update(again,o,xs,i,8n),update(again,o,xs,i,32n)),
    update(again,o,xs,i,24n))

def machine(+again: Bool, +o: Cmp, +c: Cmp, +xs: List<&2,List<&2,Nat>>, +i: Nat, a: Bool, b: Bool) -> S.Value:
  Q.load(1n,o,S.choose(S.bit(Cmp.is_lt(c)),dispatch(again,o,xs,i,a,b),
    exit(again,o,c,xs,i,old(xs,i))))

def fresh(+again: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
          +ok: {enabled(xs,i) == True{} : Bool}) ->
  {update(again,LT{},xs,i,width(a,b)) == S.Good{choice(LT{},xs,i,width(a,b))} : S.Value}:
  match again:
    case False{}: {==}
    case True{}:
      +v = width(a,b)
      +ys = changed(xs,i,v)
      %Equal.sym(Cmp,sign(ys,i),GT{},stored(xs,i,a,b,ok)) :
        {last(LT{},_,ys,i) == S.Good{V.pair(0n,ys,v)} : S.Value}
      %V.read(xs,i,0n,v,V.active(enabled(xs,i),ok)) : {V.output(0n,ys,i,0n) == S.Good{V.pair(0n,ys,_)} : S.Value}
      {==}

def choose_width(+a: Bool, +b: Bool, +again: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat,
                 ok: {enabled(xs,i) == True{} : Bool}) ->
  {dispatch(again,LT{},xs,i,a,b) == S.Good{choice(LT{},xs,i,width(a,b))} : S.Value}:
  match a b:
    case True{} _: fresh(again,xs,i,True{},False{},ok)
    case False{} True{}: fresh(again,xs,i,False{},True{},ok)
    case False{} False{}: fresh(again,xs,i,False{},False{},ok)

def computed(+c: Cmp, +again: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
             ok: {enabled(xs,i) == True{} : Bool}) ->
  {machine(again,LT{},c,xs,i,a,b) == S.Good{choice(c,xs,i,width(a,b))} : S.Value}:
  match c again:
    case LT{} flag: choose_width(a,b,flag,xs,i,ok)
    case EQ{} True{}: {==}
    case EQ{} False{}: {==}
    case GT{} True{}: {==}
    case GT{} False{}: {==}

def run(+again: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool, valid: Bool) -> S.Value:
  +prior = S.within(valid,S.word(old(xs,i)))
  +first = lookup(start(xs),i,a,b,S.bit(True{}),prior)
  Bool.pick(S.Value,again,resume(False{},i,first),first)

def verified(+again: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
             +ok: {enabled(xs,i) == True{} : Bool}) ->
  {run(again,xs,i,a,b,True{}) == S.Good{result(xs,i,a,b)} : S.Value}:
  match again:
    case False{}: read_case(sign(xs,i),xs,i,a,b,ok)
    case True{}:
      %Equal.sym(Bool,True{},enabled(xs,i),Equal.sym(Bool,enabled(xs,i),True{},ok)) :
        {run(True{},xs,i,a,b,_) == S.Good{result(xs,i,a,b)} : S.Value}
      twice(False{},False{},xs,i,a,b,
        %Equal.sym(Bool,enabled(xs,i),True{},ok) : {S.bit(_) == S.bit(True{}) : S.Value} {==})

def execution(+o: Cmp, +again: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool,
              +ok: {enabled(xs,i) == Cmp.is_lt(o) : Bool}) ->
  {machine(again,o,sign(xs,i),xs,i,a,b) == run(again,xs,i,a,b,Cmp.is_lt(o)) : S.Value}:
  match o:
    case GT{}:
      match again:
        case True{}: {==}
        case False{}: {==}
    case EQ{}:
      match again:
        case True{}: {==}
        case False{}: {==}
    case LT{}:
      %Equal.sym(S.Value,run(again,xs,i,a,b,True{}),S.Good{result(xs,i,a,b)},verified(again,xs,i,a,b,ok)) :
        {machine(again,LT{},sign(xs,i),xs,i,a,b) == _ : S.Value}
      computed(sign(xs,i),again,xs,i,a,b,ok)

def repeated_execution(+pad: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +a: Bool, +b: Bool) ->
  {S.choose(S.bit(Bool.not(pad)),machine(True{},Nat.cmp(i,S.rows(xs)),sign(xs,i),xs,i,a,b),
    S.Good{V.pair(0n,xs,0n)}) == repeated(False{},xs,i,pad,a,b) : S.Value}:
  match pad:
    case True{}: {==}
    case False{}: execution(Nat.cmp(i,S.rows(xs)),True{},xs,i,a,b,{==})
