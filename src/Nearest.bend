import Base
import ./BINDINGS.bend as Site
import ./Goose.bend as G
import ./ListLinks.bend as Links
import ./LAWS.bend as L
import ./RowEdit.bend as Edit
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as Tk

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(xs: Rows(), epoch: Nat) -> S.Value:
  S.put(9n,S.table(xs),S.put(45n,S.word(epoch),S.blank()))

def positive(i: Nat) -> Bool:
  Cmp.is_gt(Z.compare(i,0n))

def here(xs: Rows(), i: Nat) -> Bool:
  Nat.is_lt(i,S.rows(xs))

def parent(xs: Rows(), i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),1n)

# The first walk gives a path to its stopping frame. It includes the
# last test but never requires the parent of the stopping frame.
def path(t: Nat, +xs: Rows(), +i: Nat, +stop: Nat) -> Bool:
  match t:
    case 0n: False{}
    case 1n+n:
      Bool.pick(Bool,Nat.is_ne(i,stop),
        Bool.pick(Bool,here(xs,i),path(n,xs,parent(xs,i),stop),False{}),True{})

def reflexive(i: Nat) -> {Nat.is_ne(i,i) == False{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+n: reflexive(n)

def stop_at(+n: Nat, +xs: Rows(), +i: Nat) -> {path(1n+n,xs,i,i) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_ne(i,i),False{},reflexive(i)) :
    {Bool.pick(Bool,_,Bool.pick(Bool,here(xs,i),path(n,xs,parent(xs,i),i),False{}),True{}) == True{} : Bool}
  {==}

def prepend(+next: Bool, diff: Bool, valid: Bool, yes: {valid == True{} : Bool}, tail: {next == True{} : Bool}) ->
  {Bool.pick(Bool,diff,Bool.pick(Bool,valid,next,False{}),True{}) == True{} : Bool}:
  match diff:
    case True{}:
      %Equal.sym(Bool,valid,True{},yes) : {Bool.pick(Bool,_,next,False{}) == True{} : Bool}
      tail
    case False{}: {==}

# Writing a cache field leaves all parent links and the row count intact.
def kept(t: Nat, +xs: Rows(), +i: Nat, +stop: Nat, +k: Nat, +c: Nat, +v: Nat,
         +other: {Nat.is_eq(c,1n) == False{} : Bool}) ->
  {path(t,xs,i,stop) == path(t,S.replaced(xs,k,c,v),i,stop) : Bool}:
  match t:
    case 0n: {==}
    case 1n++n:
      +ys = S.replaced(xs,k,c,v)
      %Edit.length(xs,k,c,v) :
        {path(1n+n,xs,i,stop) == Bool.pick(Bool,Nat.is_ne(i,stop),
          Bool.pick(Bool,Nat.is_lt(i,_),path(n,ys,parent(ys,i),stop),False{}),True{}) : Bool}
      %Edit.field(xs,k,c,v,i,1n,other) :
        {path(1n+n,xs,i,stop) == Bool.pick(Bool,Nat.is_ne(i,stop),
          Bool.pick(Bool,here(xs,i),path(n,ys,_,stop),False{}),True{}) : Bool}
      %kept(n,xs,parent(xs,i),stop,k,c,v,other) :
        {path(1n+n,xs,i,stop) == Bool.pick(Bool,Nat.is_ne(i,stop),
          Bool.pick(Bool,here(xs,i),_,False{}),True{}) : Bool}
      {==}

def pair(i: Nat, a: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{i},S.Word{a}}}

def Found(+n: Nat, +xs: Rows(), +i: Nat, +value: S.Value) -> Type:
  (&stop: Nat -> (&a: Nat -> ({value == pair(stop,a) : S.Value} & {path(n,xs,i,stop) == True{} : Bool})))

def search(n: Nat, +xs: Rows(), +e: Nat, frame: Nat, i: Nat) -> S.Value:
  Site.search(n,record(xs,e),S.word(frame),S.word(i))

# Open a round of the guard with arbitrary prior bindings. At entry,
# L.preserves checks this expression against the generated condition.
def round() -> G.Expr:
  G.If{G.Binary{S.And{},G.Binary{S.SignedGt{},G.Name{2n},G.Integer{0n}},
    G.Binary{S.And{},G.Binary{S.Lt{},G.Name{2n},G.Length{G.Member{0n,9n}}},
      G.Binary{S.And{},G.Not{G.Binary{S.Ne{},G.Column{G.Member{0n,9n},G.Pair{G.Name{2n},G.Integer{27n}}},G.Integer{0n}}},
        G.Binary{S.Ne{},G.Column{G.Member{0n,9n},G.Pair{G.Name{2n},G.Integer{33n}}},G.Member{0n,45n}}}}},
    G.If{G.Boolean{True{}},G.Let{0n,G.Name{0n},G.Let{1n,G.Name{1n},
      G.Let{2n,G.Column{G.Member{0n,9n},G.Pair{G.Name{2n},G.Integer{1n}}},G.Recur{}}}},G.Boolean{False{}}},
    G.Binary{S.Or{},G.Not{G.Binary{S.SignedGt{},G.Name{2n},G.Integer{0n}}},G.Binary{S.Lt{},G.Name{2n},G.Length{G.Member{0n,9n}}}}}

def names(xs: Rows(), e: Nat, frame: Nat, i: S.Value, old: G.Env) -> G.Env:
  G.Bind{2n,i,G.Bind{1n,S.word(frame),G.Bind{0n,record(xs,e),old}}}

def entry(t: Nat, xs: Rows(), e: Nat, frame: Nat, i: S.Value, old: G.Env) -> S.Value:
  G.execute(G.descend(t,0n,round()),names(xs,e,frame,i,old),S.Exact{})

def ask(+n: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +i: Nat, old: G.Env, +live: Bool, +valid: Bool) -> S.Value:
  +row = S.row_at(xs,i)
  +rec = S.binary(S.Ne{},S.Exact{},S.within(valid,S.word(S.cell(row,27n))),S.word(0n))
  +stale = S.binary(S.Ne{},S.Exact{},S.within(valid,S.word(S.cell(row,33n))),S.word(e))
  +test = S.choose(S.bit(live),S.choose(S.bit(valid),
    S.binary(S.And{},S.Exact{},S.invert(rec),stale),S.bit(False{})),S.bit(False{}))
  S.choose(test,
    S.bind(S.within(valid,S.word(parent(xs,i))),+j =>
      entry(n,xs,e,frame,j,names(xs,e,frame,S.word(i),old))),
    S.choose(S.bit(Bool.not(live)),S.bit(True{}),S.bit(valid)))

def column(+xs: Rows(), index: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,index,S.word(k)))

# The same loop may carry a row or a borrowed index into the array.
# A borrow must still read the row before the first column test.
def inspect(borrow: Bool, +n: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +i: Nat, valid: Bool) -> S.Value:
  match borrow:
    case False{}:
      +item = S.within(valid,S.Good{S.Row{S.row_at(xs,i)}})
      S.bind(item,+r =>
        S.choose(S.binary(S.Ne{},S.Exact{},S.member(r,27n),S.word(0n)),pair(i,i),
          S.choose(S.binary(S.Eq{},S.Exact{},S.member(r,33n),S.word(e)),
            S.bind(S.member(r,34n),+v => S.apply(~S.pair,S.word(i),v)),
            S.bind(S.member(r,1n),+v => Site.search(n,record(xs,e),S.word(frame),v)))))
    case True{}:
      +item = S.within(valid,S.Good{S.Row{S.row_at(xs,i)}})
      S.bind(S.second(S.apply(~S.pair,item,S.word(i))),+j =>
        S.choose(S.binary(S.Ne{},S.Exact{},column(xs,j,27n),S.word(0n)),pair(i,i),
          S.choose(S.binary(S.Eq{},S.Exact{},column(xs,j,33n),S.word(e)),
            S.bind(column(xs,j,34n),+v => S.apply(~S.pair,S.word(i),v)),
            S.bind(column(xs,j,1n),+v => Site.search(n,record(xs,e),S.word(frame),v)))))

def seen(+n: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +i: Nat, +valid: Bool) -> S.Value:
  +r = S.row_at(xs,i)
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(valid,S.word(S.cell(r,27n))),S.word(0n)),pair(i,i),
    S.choose(S.binary(S.Eq{},S.Exact{},S.within(valid,S.word(S.cell(r,33n))),S.word(e)),
      S.bind(S.within(valid,S.word(S.cell(r,34n))),+v => S.apply(~S.pair,S.word(i),v)),
      S.bind(S.within(valid,S.word(S.cell(r,1n))),+v => Site.search(n,record(xs,e),S.word(frame),v))))

def read(borrow: Bool, +n: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +i: Nat, valid: {here(xs,i) == True{} : Bool}) ->
  {inspect(borrow,n,xs,e,frame,i,True{}) == seen(n,xs,e,frame,i,True{}) : S.Value}:
  match borrow:
    case False{}: {==}
    case True{}:
      %valid : {inspect(True{},n,xs,e,frame,i,True{}) == seen(n,xs,e,frame,i,_) : S.Value}
      {==}

def one(+n: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +i: Nat, live: Bool, valid: Bool) -> S.Value:
  S.choose(S.bit(live),inspect(Site.borrow(),n,xs,e,frame,i,valid),pair(i,0n))

def extend(+n: Nat, +xs: Rows(), +i: Nat, +v: S.Value, valid: {here(xs,i) == True{} : Bool},
           found: Found(n,xs,parent(xs,i),v)) -> Found(1n+n,xs,i,v):
  (+stop,rest) = found
  (a,pairing) = rest
  (same,tail) = pairing
  (stop,(a,(same,prepend(path(n,xs,parent(xs,i),stop),Nat.is_ne(i,stop),here(xs,i),valid,tail))))

def decide(+n: Nat, +xs: Rows(), +i: Nat, cached: Nat, +rec: Bool, +hit: Bool, +v: S.Value, +tail: S.Value,
           valid: {here(xs,i) == True{} : Bool},
           ok: {S.choose(S.choose(S.bit(Bool.not(rec)),S.bit(Bool.not(hit)),S.bit(False{})),tail,S.bit(True{})) == S.bit(True{}) : S.Value},
           go: {tail == S.bit(True{}) : S.Value} -> Found(n,xs,parent(xs,i),v)) ->
  Found(1n+n,xs,i,S.choose(S.bit(rec),pair(i,i),S.choose(S.bit(hit),pair(i,cached),v))):
  match rec hit:
    case True{} _: (i,(i,({==},stop_at(n,xs,i))))
    case False{} True{}: (i,(cached,({==},stop_at(n,xs,i))))
    case False{} False{}: extend(n,xs,i,v,valid,go(ok))

# An absent row makes the guard false. The recursive flag takes
# priority over the epoch. Only a miss needs the induction hypothesis.
def follow(+n: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +i: Nat, +old: G.Env, +live: Bool, +valid: Bool,
           +here_now: {here(xs,i) == valid : Bool},
           ok: {ask(n,xs,e,frame,i,old,live,valid) == S.bit(True{}) : S.Value},
           go: {entry(n,xs,e,frame,S.word(parent(xs,i)),names(xs,e,frame,S.word(i),old)) == S.bit(True{}) : S.Value} ->
             Found(n,xs,parent(xs,i),search(n,xs,e,frame,parent(xs,i)))) ->
  Found(1n+n,xs,i,one(n,xs,e,frame,i,live,valid)):
  match live valid:
    case False{} _: (i,(0n,({==},stop_at(n,xs,i))))
    case True{} False{}: Empty.absurd(Found(1n+n,xs,i,S.Fault{}),Tk.yes(S.bit(False{}),ok))
    case True{} True{}:
      +row = S.row_at(xs,i)
      %Equal.sym(S.Value,inspect(Site.borrow(),n,xs,e,frame,i,True{}),seen(n,xs,e,frame,i,True{}),
        read(Site.borrow(),n,xs,e,frame,i,here_now)) : Found(1n+n,xs,i,_)
      decide(n,xs,i,S.cell(row,34n),Nat.is_ne(S.cell(row,27n),0n),Nat.is_eq(S.cell(row,33n),e),
        search(n,xs,e,frame,parent(xs,i)),entry(n,xs,e,frame,S.word(parent(xs,i)),names(xs,e,frame,S.word(i),old)),
        here_now,ok,go)

def discover(+t: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +i: Nat, +old: G.Env,
             ok: {entry(t,xs,e,frame,S.word(i),old) == S.bit(True{}) : S.Value}) ->
  Found(t,xs,i,search(t,xs,e,frame,i)):
  match t:
    case 0n: Empty.absurd(Found(0n,xs,i,S.Fault{}),Tk.yes(S.Fault{},ok))
    case 1n++n:
      follow(n,xs,e,frame,i,old,positive(i),here(xs,i),{==},ok,
        allowed => discover(n,xs,e,frame,parent(xs,i),names(xs,e,frame,S.word(i),old),allowed))

# Carry both the current row and the tail of the witnessed path across
# each cache write, even if the table has to extend a short row.
def Ready(+t: Nat, +xs: Rows(), +i: Nat, +stop: Nat) -> Data:
  +Sigma<{here(xs,i) == True{} : Bool}, _ => {path(t,xs,parent(xs,i),stop) == True{} : Bool}>

def carried(+t: Nat, +xs: Rows(), +i: Nat, +stop: Nat, +k: Nat, +v: Nat,
            +other: {Nat.is_eq(k,1n) == False{} : Bool}, ready: Ready(t,xs,i,stop)) ->
  Ready(t,S.replaced(xs,i,k,v),i,stop):
  (valid,tail) = ready
  +ys = S.replaced(xs,i,k,v)
  (%Edit.length(xs,i,k,v) : {Nat.is_lt(i,_) == True{} : Bool} valid,
    %Edit.field(xs,i,k,v,i,1n,other) : {path(t,ys,_,stop) == True{} : Bool}
    %kept(t,xs,parent(xs,i),stop,i,k,v,other) : {_ == True{} : Bool} tail)

def write(+r: S.Value, i: Nat, k: Nat, v: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.member(r,9n),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(k),v))),r,9n)

def wrote(+xs: Rows(), +e: Nat, +i: Nat, +k: Nat, +v: Nat, valid: {here(xs,i) == True{} : Bool}) ->
  {write(record(xs,e),i,k,S.word(v)) == record(S.replaced(xs,i,k,v),e) : S.Value}:
  %Equal.sym(S.Value,S.set_row(xs,i,k,v),S.table(S.replaced(xs,i,k,v)),Links.allowed(xs,i,k,v,valid)) :
    {S.update(_,record(xs,e),9n) == record(S.replaced(xs,i,k,v),e) : S.Value}
  {==}

def fill(n: Nat, xs: Rows(), +e: Nat, frame: Nat, old: Rows(), +stop: Nat, +a: Nat, i: Nat) -> S.Value:
  Site.fill(n,record(xs,e),S.word(frame),record(old,e),S.word(stop),S.word(a),pair(stop,a),S.word(i))

def jump(t: Nat, +r: S.Value, e: Nat, frame: Nat, old: Rows(), +stop: Nat, +a: Nat, i: Nat) -> S.Value:
  S.bind(S.apply(~S.column,S.member(r,9n),S.apply(~S.pair,S.word(i),S.word(1n))),+j =>
    Site.fill(t,r,S.word(frame),record(old,e),S.word(stop),S.word(a),pair(stop,a),j))

def store(t: Nat, r: S.Value, e: Nat, frame: Nat, old: Rows(), stop: Nat, +a: Nat, +i: Nat) -> S.Value:
  S.chain(write(r,i,34n,S.word(a)),+new => jump(t,new,e,frame,old,stop,a,i))

def mark(t: Nat, +xs: Rows(), +e: Nat, frame: Nat, old: Rows(), stop: Nat, a: Nat, +i: Nat) -> S.Value:
  S.chain(write(record(xs,e),i,33n,S.word(e)),+r => store(t,r,e,frame,old,stop,a,i))

def done(xs: Rows(), e: Nat, a: Nat, i: Nat) -> S.Value:
  Site.done(record(xs,e),S.word(a),S.word(i))

def advanced(+t: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +old: Rows(), +stop: Nat, +a: Nat, +i: Nat,
             valid: {here(xs,i) == True{} : Bool}) ->
  {jump(t,record(xs,e),e,frame,old,stop,a,i) == fill(t,xs,e,frame,old,stop,a,parent(xs,i)) : S.Value}:
  %Equal.sym(Bool,here(xs,i),True{},valid) :
    {S.bind(S.within(_,S.word(parent(xs,i))),+j =>
      Site.fill(t,record(xs,e),S.word(frame),record(old,e),S.word(stop),S.word(a),pair(stop,a),j)) ==
      fill(t,xs,e,frame,old,stop,a,parent(xs,i)) : S.Value}
  {==}

def Complete(+v: S.Value, +e: Nat, +a: Nat, +xs: Rows()) -> Type:
  (&ys: Rows() -> (&j:Nat -> ({v == done(ys,e,a,j) : S.Value} & L.Preserved(xs,ys))))

def writes(+xs: Rows(), +i: Nat, +e: Nat, +a: Nat) -> Rows():
  S.replaced(S.replaced(xs,i,33n,e),i,34n,a)

def untouched(+xs: Rows(), +i: Nat, +e: Nat, +a: Nat, +v: S.Value, next: Complete(v,e,a,writes(xs,i,e,a))) ->
  Complete(v,e,a,xs):
  (+out,post) = next
  (last,evidence) = post
  (same,stable) = evidence
  (length,cells) = stable
  +ys = S.replaced(xs,i,33n,e)
  +zs = writes(xs,i,e,a)
  (out,(last,(same,(
    Equal.trans(Nat,S.rows(xs),S.rows(zs),S.rows(out),
      Equal.trans(Nat,S.rows(xs),S.rows(ys),S.rows(zs),Edit.length(xs,i,33n,e),Edit.length(ys,i,34n,a)),length),
    +j => +k => +p => +q =>
      Equal.trans(Nat,L.cell(xs,j,k),L.cell(zs,j,k),L.cell(out,j,k),
        Equal.trans(Nat,L.cell(xs,j,k),L.cell(ys,j,k),L.cell(zs,j,k),
          Edit.field(xs,i,33n,e,j,k,p),Edit.field(ys,i,34n,a,j,k,q)),
        cells(j,k,p,q))))))

def idle(+xs: Rows(), +e: Nat, +a: Nat, +i: Nat) -> Complete(done(xs,e,a,i),e,a,xs):
  (xs,(i,({==},({==},+j => +k => +p => +q => {==}))))

def ready(+t: Nat, +xs: Rows(), +i: Nat, +stop: Nat, valid: Bool,
          same: {here(xs,i) == valid : Bool},
          ok: {Bool.pick(Bool,valid,path(t,xs,parent(xs,i),stop),False{}) == True{} : Bool}) ->
  Ready(t,xs,i,stop):
  match valid:
    case True{}: (same,ok)
    case False{}: Edit.impossible(Ready(t,xs,i,stop),Equal.sym(Bool,False{},True{},ok))

def inside(+t: Nat, +xs: Rows(), +i: Nat, +stop: Nat, proof: Ready(t,xs,i,stop)) ->
  {here(xs,i) == True{} : Bool}:
  (valid,tail) = proof
  valid

def rest(+t: Nat, +xs: Rows(), +i: Nat, +stop: Nat, proof: Ready(t,xs,i,stop)) ->
  {path(t,xs,parent(xs,i),stop) == True{} : Bool}:
  (valid,tail) = proof
  tail

def cached(+t: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +old: Rows(), +stop: Nat, +a: Nat, +i: Nat,
           +proof: Ready(t,xs,i,stop),
           go: @+ys:Rows() -> {path(t,ys,parent(ys,i),stop) == True{} : Bool} ->
             Complete(fill(t,ys,e,frame,old,stop,a,parent(ys,i)),e,a,ys)) ->
  Complete(mark(t,xs,e,frame,old,stop,a,i),e,a,xs):
  +ys = S.replaced(xs,i,33n,e)
  +zs = S.replaced(ys,i,34n,a)
  +first = carried(t,xs,i,stop,33n,e,{==},proof)
  +both = carried(t,ys,i,stop,34n,a,{==},first)
  %Equal.sym(S.Value,write(record(xs,e),i,33n,S.word(e)),record(ys,e),wrote(xs,e,i,33n,e,inside(t,xs,i,stop,proof))) :
    Complete(S.chain(_,+r => store(t,r,e,frame,old,stop,a,i)),e,a,xs)
  %Equal.sym(S.Value,write(record(ys,e),i,34n,S.word(a)),record(zs,e),wrote(ys,e,i,34n,a,inside(t,ys,i,stop,first))) :
    Complete(S.chain(_,+r => jump(t,r,e,frame,old,stop,a,i)),e,a,xs)
  %Equal.sym(S.Value,jump(t,record(zs,e),e,frame,old,stop,a,i),fill(t,zs,e,frame,old,stop,a,parent(zs,i)),
    advanced(t,zs,e,frame,old,stop,a,i,inside(t,zs,i,stop,both))) : Complete(_,e,a,xs)
  untouched(xs,i,e,a,fill(t,zs,e,frame,old,stop,a,parent(zs,i)),go(zs,rest(t,zs,i,stop,both)))

# An exhausted path has no next test. On a nonempty path, the fill
# stops at the search endpoint without writing that row.
def progress(+t: Nat, +xs: Rows(), +e: Nat, +stop: Nat, +a: Nat, +i: Nat, +live: Bool, +diff: Bool, +change: S.Value,
             ok: {Bool.pick(Bool,diff,Bool.pick(Bool,here(xs,i),path(t,xs,parent(xs,i),stop),False{}),True{}) == True{} : Bool},
             advance: Ready(t,xs,i,stop) -> Complete(change,e,a,xs)) ->
  Complete(S.choose(S.choose(S.bit(live),S.bit(diff),S.bit(False{})),change,done(xs,e,a,i)),e,a,xs):
  match live diff:
    case False{} _: idle(xs,e,a,i)
    case True{} False{}: idle(xs,e,a,i)
    case True{} True{}: advance(ready(t,xs,i,stop,here(xs,i),{==},ok))

def populate(+n: Nat, +xs: Rows(), +e: Nat, +frame: Nat, +old: Rows(), +stop: Nat, +a: Nat, +i: Nat,
           ok: {path(n,xs,i,stop) == True{} : Bool}) ->
  Complete(fill(n,xs,e,frame,old,stop,a,i),e,a,xs):
  match n:
    case 0n: Edit.impossible(Complete(S.Fault{},e,a,xs),Equal.sym(Bool,False{},True{},ok))
    case 1n++t:
      progress(t,xs,e,stop,a,i,positive(i),Nat.is_ne(i,stop),mark(t,xs,e,frame,old,stop,a,i),ok,
        proof => cached(t,xs,e,frame,old,stop,a,i,proof,
          +ys => tail => populate(t,ys,e,frame,old,stop,a,parent(ys,i),tail)))
