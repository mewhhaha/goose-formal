import Base
import ./ListLinks.bend as L
import ./MemoRows.bend as M
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z

# The source steps of type_link and their explicit row and sign tests.
def need(ok: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(ok),next,S.Fault{})

def write(+r: S.Value, +key: Nat, at: S.Value, column: Nat, value: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.member(r,key),S.apply(~S.pair,at,S.apply(~S.pair,S.word(column),value))),r,key)

# The rest of the function once the gap in the chain is known.
def ending(+r: S.Value, +i: S.Value, +k: S.Value, +gap: S.Value) -> S.Value:
  S.bind(gap, +g => S.bind(S.first(g), +p => S.bind(S.second(g), +at =>
    S.chain(write(r,17n,i,0n,at), +s =>
      S.choose(S.binary(S.SignedLt{},S.Exact{},p,S.word(0n)),write(s,16n,k,0n,i),write(s,17n,p,0n,i))))))

def branches(+r: S.Value, +i: S.Value, +k: S.Value, +last: S.Value, +head: S.Value) -> S.Value:
  S.bind(last, +t =>
    S.choose(S.binary(S.SignedLt{},S.Exact{},t,S.word(0n)),
      S.chain(write(r,16n,k,0n,i), +s => write(s,16n,k,1n,i)),
      S.choose(S.binary(S.SignedLt{},S.Exact{},t,i),
        S.chain(write(r,17n,t,0n,i), +s => write(s,16n,k,1n,i)),
        S.bind(S.boundary(True{},0n), +p => S.bind(head, +at =>
          ending(r,i,k,S.trail(S.member(r,17n),0n,True{},i,p,at)))))))

def cell(+r: S.Value, +k: S.Value, column: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,16n),S.apply(~S.pair,k,S.word(column)))

def linking(+r: S.Value, +i: S.Value, +k: S.Value) -> S.Value:
  branches(r,i,k,cell(r,k,1n),cell(r,k,0n))

def bucket(+r: S.Value, +i: S.Value, count: S.Value) -> S.Value:
  S.binary(S.BitAnd{64n},S.Exact{},S.apply(~S.column,S.member(r,17n),S.apply(~S.pair,i,S.word(1n))),count)

def mask(+policy: S.Policy, +r: S.Value) -> S.Value:
  S.calculate(S.Minus{},False{},policy,S.length(S.member(r,16n)),S.word(1n))

def steps(+r: S.Value, +i: S.Value, +policy: S.Policy) -> S.Value:
  S.bind(bucket(r,i,mask(policy,r)), +k => S.chain(write(r,17n,i,0n,S.boundary(True{},0n)), +s => linking(s,i,k)))

def source(+r: S.Value, +i: S.Value, +policy: S.Policy) -> S.Value:
  S.seq(r,S.seq(i,steps(r,i,policy)))

# The same steps with their row and sign tests made explicit. The row
# before the gap only matters if the chain does not start behind it.
def search(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat) -> S.Value:
  ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),
    S.trail(S.table(ys),0n,True{},S.word(i),S.boundary(True{},0n),S.word(S.cell(S.row_at(a,k),0n))))

def chosen(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +inside: Bool,
           +empty: Cmp, +last: Cmp, +t: Nat, +fits: Cmp, +gap: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(empty)),
    S.choose(S.bit(Cmp.is_ge(last)),
      need(inside,gap),
      S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},need(Cmp.is_lt(fits),need(inside,
        S.Good{O.owner(S.replaced(a,k,1n,i),S.replaced(ys,t,0n,i))})))),
    need(inside,need(Nat.is_lt(k,S.rows(S.replaced(a,k,0n,i))),
      S.Good{O.owner(S.replaced(S.replaced(a,k,0n,i),k,1n,i),ys)})))

def placed(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +order: Cmp, +gap: S.Value) -> S.Value:
  +t = S.cell(S.row_at(a,k),1n)
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},need(Cmp.is_lt(order),
    chosen(a,ys,i,k,Cmp.is_lt(order),Z.compare(t,0n),Z.compare(t,i),t,Nat.cmp(t,S.rows(ys)),gap)))

def inserted(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +minus: Nat, +order: Cmp, +gap: S.Value) -> S.Value:
  +k = O.bucket(a,b,i)
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},need(Cmp.is_lt(order),need(Cmp.is_lt(order),
    placed(a,S.replaced(b,i,0n,minus),i,k,Nat.cmp(k,S.rows(a)),gap))))

def link_ready(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +v: Nat,
               ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {write(S.Good{O.owner(a,ys)},17n,S.word(i),c,S.word(v)) == S.Good{O.owner(a,S.replaced(ys,i,c,v))} : S.Value}:
  %Equal.sym(S.Value,S.set_row(ys,i,c,v),S.table(S.replaced(ys,i,c,v)),L.allowed(ys,i,c,v,ok)) :
    {S.update(_,S.Good{O.owner(a,ys)},17n) == S.Good{O.owner(a,S.replaced(ys,i,c,v))} : S.Value}
  {==}

def bucket_ready(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +k: Nat, +c: Nat, +v: Nat,
                 ok: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}) ->
  {write(S.Good{O.owner(a,ys)},16n,S.word(k),c,S.word(v)) == S.Good{O.owner(S.replaced(a,k,c,v),ys)} : S.Value}:
  %Equal.sym(S.Value,S.set_row(a,k,c,v),S.table(S.replaced(a,k,c,v)),L.allowed(a,k,c,v,ok)) :
    {S.update(_,S.Good{O.owner(a,ys)},16n) == S.Good{O.owner(S.replaced(a,k,c,v),ys)} : S.Value}
  {==}

def both(+r: S.Value, +k: S.Value, +i: S.Value) -> S.Value:
  S.chain(r, +s => write(s,16n,k,1n,i))

# The first row of an empty chain is also its last.
def first(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat,
          +ok: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}) ->
  {both(write(S.Good{O.owner(a,ys)},16n,S.word(k),0n,S.word(i)),S.word(k),S.word(i)) ==
   need(Nat.is_lt(k,S.rows(S.replaced(a,k,0n,i))),S.Good{O.owner(S.replaced(S.replaced(a,k,0n,i),k,1n,i),ys)}) : S.Value}:
  +bs = S.replaced(a,k,0n,i)
  +goal : S.Value = S.Good{O.owner(S.replaced(bs,k,1n,i),ys)}
  +same : {Nat.is_lt(k,S.rows(bs)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(bs),S.rows(a),M.length(a,k,0n,i)) : {Nat.is_lt(k,_) == True{} : Bool} ok
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(bs)),True{},same) :
    {both(write(S.Good{O.owner(a,ys)},16n,S.word(k),0n,S.word(i)),S.word(k),S.word(i)) == need(_,goal) : S.Value}
  %Equal.sym(S.Value,write(S.Good{O.owner(a,ys)},16n,S.word(k),0n,S.word(i)),S.Good{O.owner(bs,ys)},
    bucket_ready(a,ys,k,0n,i,ok)) : {both(_,S.word(k),S.word(i)) == goal : S.Value}
    bucket_ready(bs,ys,k,1n,i,same)

def extended(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat,
             +ok: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}, +fits: Cmp) ->
  {both(S.update(S.within(Cmp.is_lt(fits),S.table(zs)),S.Good{O.owner(a,ys)},17n),S.word(k),S.word(i)) ==
   S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},need(Cmp.is_lt(fits),
     S.Good{O.owner(S.replaced(a,k,1n,i),zs)})) : S.Value}:
  match fits:
    case LT{}: bucket_ready(a,zs,k,1n,i,ok)
    case EQ{}: {==}
    case GT{}: {==}

# A row behind the last one extends the chain.
def behind(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +t: Nat,
           +ok: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}, +fits: Cmp, +same: {Nat.cmp(t,S.rows(ys)) == fits : Cmp}) ->
  {both(write(S.Good{O.owner(a,ys)},17n,S.word(t),0n,S.word(i)),S.word(k),S.word(i)) ==
   S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},need(Cmp.is_lt(fits),
     S.Good{O.owner(S.replaced(a,k,1n,i),S.replaced(ys,t,0n,i))})) : S.Value}:
  +zs = S.replaced(ys,t,0n,i)
  %Equal.sym(S.Value,S.set_row(ys,t,0n,i),S.within(Nat.is_lt(t,S.rows(ys)),S.table(zs)),L.edit(ys,t,0n,i)) :
    {both(S.update(_,S.Good{O.owner(a,ys)},17n),S.word(k),S.word(i)) ==
     S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},need(Cmp.is_lt(fits),
       S.Good{O.owner(S.replaced(a,k,1n,i),zs)})) : S.Value}
  %Equal.sym(Cmp,Nat.cmp(t,S.rows(ys)),fits,same) :
    {both(S.update(S.within(Cmp.is_lt(_),S.table(zs)),S.Good{O.owner(a,ys)},17n),S.word(k),S.word(i)) ==
     S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},need(Cmp.is_lt(fits),
       S.Good{O.owner(S.replaced(a,k,1n,i),zs)})) : S.Value}
  extended(a,ys,zs,i,k,ok,fits)

def split(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +empty: Cmp, +last: Cmp, +t: Nat, 
          +ok: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_lt(empty)),
      both(write(S.Good{O.owner(a,ys)},16n,S.word(k),0n,S.word(i)),S.word(k),S.word(i)),
      S.choose(S.bit(Cmp.is_lt(last)),
        both(write(S.Good{O.owner(a,ys)},17n,S.word(t),0n,S.word(i)),S.word(k),S.word(i)),
        ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),
          S.trail(S.table(ys),0n,True{},S.word(i),S.boundary(True{},0n),S.word(S.cell(S.row_at(a,k),0n)))))) ==
   chosen(a,ys,i,k,True{},empty,last,t,Nat.cmp(t,S.rows(ys)),search(a,ys,i,k)) : S.Value}:
  match empty last:
    case LT{} _: first(a,ys,i,k,ok)
    case EQ{} LT{}: behind(a,ys,i,k,t,ok,Nat.cmp(t,S.rows(ys)),{==})
    case GT{} LT{}: behind(a,ys,i,k,t,ok,Nat.cmp(t,S.rows(ys)),{==})
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def found(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +order: Cmp,
          ok: {Cmp.is_lt(order) == True{} : Bool} -> {Nat.is_lt(k,S.rows(a)) == True{} : Bool}) ->
  {branches(S.Good{O.owner(a,ys)},S.word(i),S.word(k),S.within(Cmp.is_lt(order),S.word(S.cell(S.row_at(a,k),1n))),
     S.within(Cmp.is_lt(order),S.word(S.cell(S.row_at(a,k),0n)))) == placed(a,ys,i,k,order,search(a,ys,i,k)) : S.Value}:
  match order:
    case LT{}:
      +t = S.cell(S.row_at(a,k),1n)
      split(a,ys,i,k,Z.compare(t,0n),Z.compare(t,i),t,ok({==}))
    case EQ{}: {==}
    case GT{}: {==}

def located(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat) ->
  {linking(S.Good{O.owner(a,ys)},S.word(i),S.word(k)) == placed(a,ys,i,k,Nat.cmp(k,S.rows(a)),search(a,ys,i,k)) : S.Value}:
  found(a,ys,i,k,Nat.cmp(k,S.rows(a)),e => e)

# Look up the bucket, mark the new row as the end of a chain and link it.
def started(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +minus: Nat, +order: Cmp,
            next: {linking(S.Good{O.owner(a,S.replaced(b,i,0n,minus))},S.word(i),S.word(O.bucket(a,b,i))) ==
              placed(a,S.replaced(b,i,0n,minus),i,O.bucket(a,b,i),Nat.cmp(O.bucket(a,b,i),S.rows(a)),
                search(a,S.replaced(b,i,0n,minus),i,O.bucket(a,b,i))) : S.Value}) ->
  {S.bind(S.binary(S.BitAnd{64n},S.Exact{},S.within(Cmp.is_lt(order),S.word(S.cell(S.row_at(b,i),1n))),
       S.word(S.difference(64n,S.rows(a),1n))), +k =>
     S.chain(S.update(S.within(Cmp.is_lt(order),S.table(S.replaced(b,i,0n,minus))),S.Good{O.owner(a,b)},17n), +s =>
       linking(s,S.word(i),k))) == inserted(a,b,i,minus,order,search(a,S.replaced(b,i,0n,minus),i,O.bucket(a,b,i))) : S.Value}:
  match order:
    case LT{}: next
    case EQ{}: {==}
    case GT{}: {==}

def opened(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +minus: Nat, +count: S.Value,
           same: {count == S.word(S.difference(64n,S.rows(a),1n)) : S.Value}) ->
  {S.bind(bucket(S.Good{O.owner(a,b)},S.word(i),count), +k =>
     S.chain(S.update(S.set_row(b,i,0n,minus),S.Good{O.owner(a,b)},17n), +s => linking(s,S.word(i),k))) ==
   inserted(a,b,i,minus,Nat.cmp(i,S.rows(b)),search(a,S.replaced(b,i,0n,minus),i,O.bucket(a,b,i))) : S.Value}:
  %Equal.sym(S.Value,S.set_row(b,i,0n,minus),S.within(Nat.is_lt(i,S.rows(b)),S.table(S.replaced(b,i,0n,minus))),
    L.edit(b,i,0n,minus)) :
    {S.bind(bucket(S.Good{O.owner(a,b)},S.word(i),count), +k =>
       S.chain(S.update(_,S.Good{O.owner(a,b)},17n), +s => linking(s,S.word(i),k))) ==
     inserted(a,b,i,minus,Nat.cmp(i,S.rows(b)),search(a,S.replaced(b,i,0n,minus),i,O.bucket(a,b,i))) : S.Value}
  %Equal.sym(S.Value,count,S.word(S.difference(64n,S.rows(a),1n)),same) :
    {S.bind(bucket(S.Good{O.owner(a,b)},S.word(i),_), +k =>
       S.chain(S.update(S.within(Nat.is_lt(i,S.rows(b)),S.table(S.replaced(b,i,0n,minus))),S.Good{O.owner(a,b)},17n), +s =>
         linking(s,S.word(i),k))) ==
     inserted(a,b,i,minus,Nat.cmp(i,S.rows(b)),search(a,S.replaced(b,i,0n,minus),i,O.bucket(a,b,i))) : S.Value}
  started(a,b,i,minus,Nat.cmp(i,S.rows(b)),located(a,S.replaced(b,i,0n,minus),i,O.bucket(a,b,i)))

# The gap is closed from both sides. The new row points to the row behind
# the gap and the row before it, or the bucket, points to the new row.
def before(+a: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +p: Nat, +sign: Cmp, +fits: Cmp, +inside: Bool) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),
    S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},need(Cmp.is_lt(fits),S.Good{O.owner(a,S.replaced(zs,p,0n,i))})),
    need(inside,S.Good{O.owner(S.replaced(a,k,0n,i),zs)}))

def closed(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, p: S.Atom, +at: Nat) -> S.Value:
  match p:
    case S.Word{+q}:
      +zs = S.replaced(ys,i,0n,at)
      need(Nat.is_lt(i,S.rows(ys)),before(a,zs,i,k,q,Z.compare(q,0n),Nat.cmp(q,S.rows(zs)),Nat.is_lt(k,S.rows(a))))
    case _: need(Nat.is_lt(i,S.rows(ys)),need(Nat.is_lt(k,S.rows(a)),S.Good{O.owner(S.replaced(a,k,0n,i),S.replaced(ys,i,0n,at))}))

def pointed(+a: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +inside: Bool) ->
  {S.update(S.within(inside,S.table(S.replaced(a,k,0n,i))),S.Good{O.owner(a,zs)},16n) ==
   need(inside,S.Good{O.owner(S.replaced(a,k,0n,i),zs)}) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def head(+a: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat) ->
  {write(S.Good{O.owner(a,zs)},16n,S.word(k),0n,S.word(i)) ==
   need(Nat.is_lt(k,S.rows(a)),S.Good{O.owner(S.replaced(a,k,0n,i),zs)}) : S.Value}:
  %Equal.sym(S.Value,S.set_row(a,k,0n,i),S.within(Nat.is_lt(k,S.rows(a)),S.table(S.replaced(a,k,0n,i))),L.edit(a,k,0n,i)) :
    {S.update(_,S.Good{O.owner(a,zs)},16n) == need(Nat.is_lt(k,S.rows(a)),S.Good{O.owner(S.replaced(a,k,0n,i),zs)}) : S.Value}
  pointed(a,zs,i,k,Nat.is_lt(k,S.rows(a)))

def behind_row(+a: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +fits: Cmp) ->
  {S.update(S.within(Cmp.is_lt(fits),S.table(S.replaced(zs,p,0n,i))),S.Good{O.owner(a,zs)},17n) ==
   S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},need(Cmp.is_lt(fits),S.Good{O.owner(a,S.replaced(zs,p,0n,i))})) : S.Value}:
  match fits:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def signed(+a: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +p: Nat, +sign: Cmp) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),write(S.Good{O.owner(a,zs)},16n,S.word(k),0n,S.word(i)),
     S.update(S.within(Nat.is_lt(p,S.rows(zs)),S.table(S.replaced(zs,p,0n,i))),S.Good{O.owner(a,zs)},17n)) ==
   before(a,zs,i,k,p,sign,Nat.cmp(p,S.rows(zs)),Nat.is_lt(k,S.rows(a))) : S.Value}:
  match sign:
    case LT{}: head(a,zs,i,k)
    case EQ{}: behind_row(a,zs,i,p,Nat.cmp(p,S.rows(zs)))
    case GT{}: behind_row(a,zs,i,p,Nat.cmp(p,S.rows(zs)))

def sided(+a: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +p: Nat, +sign: Cmp) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),write(S.Good{O.owner(a,zs)},16n,S.word(k),0n,S.word(i)),
     write(S.Good{O.owner(a,zs)},17n,S.word(p),0n,S.word(i))) ==
   before(a,zs,i,k,p,sign,Nat.cmp(p,S.rows(zs)),Nat.is_lt(k,S.rows(a))) : S.Value}:
  %Equal.sym(S.Value,S.set_row(zs,p,0n,i),S.within(Nat.is_lt(p,S.rows(zs)),S.table(S.replaced(zs,p,0n,i))),L.edit(zs,p,0n,i)) :
    {S.choose(S.bit(Cmp.is_lt(sign)),write(S.Good{O.owner(a,zs)},16n,S.word(k),0n,S.word(i)),
       S.update(_,S.Good{O.owner(a,zs)},17n)) ==
     before(a,zs,i,k,p,sign,Nat.cmp(p,S.rows(zs)),Nat.is_lt(k,S.rows(a))) : S.Value}
  signed(a,zs,i,k,p,sign)

def closing(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +p: S.Atom, +at: Nat, +inside: Bool) -> S.Value:
  S.bind(S.Good{p}, +q =>
    S.chain(S.update(S.within(inside,S.table(S.replaced(ys,i,0n,at))),S.Good{O.owner(a,ys)},17n), +s =>
      S.choose(S.binary(S.SignedLt{},S.Exact{},q,S.word(0n)),write(s,16n,S.word(k),0n,S.word(i)),write(s,17n,q,0n,S.word(i)))))

def after_row(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +p: Nat, +at: Nat, +inside: Bool) ->
  {closing(a,ys,i,k,S.Word{p},at,inside) == need(inside,
     before(a,S.replaced(ys,i,0n,at),i,k,p,Z.compare(p,0n),Nat.cmp(p,S.rows(S.replaced(ys,i,0n,at))),Nat.is_lt(k,S.rows(a)))) : S.Value}:
  match inside:
    case True{}: sided(a,S.replaced(ys,i,0n,at),i,k,p,Z.compare(p,0n))
    case False{}: {==}

def after_none(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +at: Nat, +inside: Bool) ->
  {closing(a,ys,i,k,S.Limit{True{},0n},at,inside) == need(inside,
     need(Nat.is_lt(k,S.rows(a)),S.Good{O.owner(S.replaced(a,k,0n,i),S.replaced(ys,i,0n,at))})) : S.Value}:
  match inside:
    case True{}: head(a,S.replaced(ys,i,0n,at),i,k)
    case False{}: {==}

def ends_row(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +p: Nat, +at: Nat) ->
  {ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),S.Good{S.Pair{S.Word{p},S.Word{at}}}) == closed(a,ys,i,k,S.Word{p},at) : S.Value}:
  %Equal.sym(S.Value,S.set_row(ys,i,0n,at),S.within(Nat.is_lt(i,S.rows(ys)),S.table(S.replaced(ys,i,0n,at))),L.edit(ys,i,0n,at)) :
    {S.chain(S.update(_,S.Good{O.owner(a,ys)},17n), +s =>
       S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(p),S.word(0n)),write(s,16n,S.word(k),0n,S.word(i)),write(s,17n,S.word(p),0n,S.word(i)))) ==
     closed(a,ys,i,k,S.Word{p},at) : S.Value}
  after_row(a,ys,i,k,p,at,Nat.is_lt(i,S.rows(ys)))

def ends_none(+a: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +at: Nat) ->
  {ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}}) ==
   closed(a,ys,i,k,S.Limit{True{},0n},at) : S.Value}:
  %Equal.sym(S.Value,S.set_row(ys,i,0n,at),S.within(Nat.is_lt(i,S.rows(ys)),S.table(S.replaced(ys,i,0n,at))),L.edit(ys,i,0n,at)) :
    {S.chain(S.update(_,S.Good{O.owner(a,ys)},17n), +s =>
       S.choose(S.binary(S.SignedLt{},S.Exact{},S.boundary(True{},0n),S.word(0n)),write(s,16n,S.word(k),0n,S.word(i)),
         write(s,17n,S.boundary(True{},0n),0n,S.word(i)))) ==
     closed(a,ys,i,k,S.Limit{True{},0n},at) : S.Value}
  after_none(a,ys,i,k,at,Nat.is_lt(i,S.rows(ys)))
