import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./IntervalSpec.bend as L

# The two loops over arbitrary values, under either reading of overflow.
def add(p: S.Policy, a: S.Value, b: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},p,a,b)

def cell(t: S.Value, i: S.Value, k: Nat) -> S.Value:
  S.widen32(S.apply(~S.column,t,S.apply(~S.pair,i,S.word(k))))

def scan(n: Nat, +p: S.Policy, +t: S.Value, +x: S.Value, +a: S.Value, +c: S.Value, +i: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      S.choose(S.binary(S.SignedLt{},S.Exact{},i,c),S.choose(S.binary(S.Eq{},S.Exact{},cell(t,add(p,a,i),0n),x),add(p,a,i),
        S.seq(add(p,i,S.word(1n)),scan(k,p,t,x,a,c,add(p,i,S.word(1n))))),S.boundary(True{},0n))

def middle(p: S.Policy, +lo: S.Value, hi: S.Value) -> S.Value:
  +p = p
  add(p,lo,S.apply(~S.shr_signed,S.calculate(S.Minus{},False{},p,hi,lo),S.word(1n)))

def halve(n: Nat, +p: S.Policy, +t: S.Value, +x: S.Value, +lo: S.Value, +hi: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+ +k:
      +mid = middle(p,lo,hi)
      +k0 = cell(t,mid,0n)
      S.choose(S.binary(S.SignedLt{},S.Exact{},lo,hi),S.seq(mid,S.seq(k0,S.choose(S.binary(S.Eq{},S.Exact{},k0,x),mid,
        S.choose(S.binary(S.SignedLt{},S.Exact{},k0,x),S.seq(add(p,mid,S.word(1n)),halve(k,p,t,x,add(p,mid,S.word(1n)),hi)),
          S.seq(mid,halve(k,p,t,x,lo,mid)))))),S.boundary(True{},0n))

def math(+op: S.Math, +p: S.Policy, +x: Nat, +y: Nat) ->
  {S.calculate(op,False{},p,S.word(x),S.word(y)) == S.checked(L.fits(p,op,x,y),S.result(op,64n,x,y)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def inside(+b: Bool, +w: Nat, +x: Nat) ->
  {S.binary(S.Eq{},S.Exact{},S.widen32(S.within(b,S.word(w))),S.word(x)) ==
   S.seq(S.within(b,S.bit(True{})),S.bit(Nat.is_eq(D.wide(w),x))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def looked(+more: Bool, +sum: Bool, +inside: Bool, +hit: Bool, +step: Bool, +j: Nat, +i2: Nat, +next: S.Value, +r: L.Reply,
           ok: {next == L.value(r) : S.Value}) ->
  {S.choose(S.bit(more),S.choose(S.seq(S.checked(sum,j),S.seq(S.within(inside,S.bit(True{})),S.bit(hit))),S.checked(sum,j),
     S.seq(S.checked(step,i2),next)),S.boundary(True{},0n)) == L.value(L.looked(more,sum,inside,hit,step,j,r)) : S.Value}:
  match more sum inside hit step:
    case False{} _ _ _ _: {==}
    case True{} False{} _ _ _: {==}
    case True{} True{} False{} _ _: {==}
    case True{} True{} True{} True{} _: {==}
    case True{} True{} True{} False{} True{}: ok
    case True{} True{} True{} False{} False{}: {==}

# The cell a round reads, whatever became of the sum before it.
def equal(+sum: Bool, +j: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat) ->
  {S.binary(S.Eq{},S.Exact{},cell(S.table(xs),S.checked(sum,j),0n),S.word(x)) ==
   S.seq(S.checked(sum,j),S.seq(S.within(Nat.is_lt(j,S.rows(xs)),S.bit(True{})),S.bit(Nat.is_eq(L.key(xs,j),x)))) : S.Value}:
  match sum:
    case False{}: {==}
    case True{}: inside(Nat.is_lt(j,S.rows(xs)),S.cell(S.row_at(xs,j),0n),x)

# A failed step ends the loop. Otherwise the next round starts from it.
def settled(+ok: Bool, +y: Nat, +k: Nat, +p: S.Policy, +t: S.Value, +x: Nat, +a: Nat, +c: Nat) ->
  {S.seq(S.checked(ok,y),scan(k,p,t,S.word(x),S.word(a),S.word(c),S.checked(ok,y))) ==
   S.seq(S.checked(ok,y),scan(k,p,t,S.word(x),S.word(a),S.word(c),S.word(y))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def scanned(n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +a: Nat, +c: Nat, +i: Nat) ->
  {scan(n,p,S.table(xs),S.word(x),S.word(a),S.word(c),S.word(i)) == L.value(L.scan(n,p,xs,x,a,c,i)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +sum = L.fits(p,S.Plus{},a,i)
      +step = L.fits(p,S.Plus{},i,1n)
      +j = L.plus(a,i)
      +i2 = L.plus(i,1n)
      +t = S.table(xs)
      +goal = L.value(L.scan(1n+k,p,xs,x,a,c,i))
      %Equal.sym(S.Value,add(p,S.word(a),S.word(i)),S.checked(sum,j),math(S.Plus{},p,a,i)) :
        {S.choose(S.bit(L.less(i,c)),S.choose(S.binary(S.Eq{},S.Exact{},cell(t,_,0n),S.word(x)),_,
          S.seq(add(p,S.word(i),S.word(1n)),scan(k,p,t,S.word(x),S.word(a),S.word(c),add(p,S.word(i),S.word(1n))))),S.boundary(True{},0n)) == goal : S.Value}
      %Equal.sym(S.Value,add(p,S.word(i),S.word(1n)),S.checked(step,i2),math(S.Plus{},p,i,1n)) :
        {S.choose(S.bit(L.less(i,c)),S.choose(S.binary(S.Eq{},S.Exact{},cell(t,S.checked(sum,j),0n),S.word(x)),S.checked(sum,j),
          S.seq(_,scan(k,p,t,S.word(x),S.word(a),S.word(c),_))),S.boundary(True{},0n)) == goal : S.Value}
      %Equal.sym(S.Value,S.binary(S.Eq{},S.Exact{},cell(t,S.checked(sum,j),0n),S.word(x)),
          S.seq(S.checked(sum,j),S.seq(S.within(Nat.is_lt(j,S.rows(xs)),S.bit(True{})),S.bit(Nat.is_eq(L.key(xs,j),x)))),equal(sum,j,xs,x)) :
        {S.choose(S.bit(L.less(i,c)),S.choose(_,S.checked(sum,j),
          S.seq(S.checked(step,i2),scan(k,p,t,S.word(x),S.word(a),S.word(c),S.checked(step,i2)))),S.boundary(True{},0n)) == goal : S.Value}
      %Equal.sym(S.Value,S.seq(S.checked(step,i2),scan(k,p,t,S.word(x),S.word(a),S.word(c),S.checked(step,i2))),
          S.seq(S.checked(step,i2),scan(k,p,t,S.word(x),S.word(a),S.word(c),S.word(i2))),settled(step,i2,k,p,t,x,a,c)) :
        {S.choose(S.bit(L.less(i,c)),S.choose(S.seq(S.checked(sum,j),S.seq(S.within(Nat.is_lt(j,S.rows(xs)),S.bit(True{})),S.bit(Nat.is_eq(L.key(xs,j),x)))),
          S.checked(sum,j),_),S.boundary(True{},0n)) == goal : S.Value}
      looked(L.less(i,c),sum,Nat.is_lt(j,S.rows(xs)),Nat.is_eq(L.key(xs,j),x),step,j,i2,
        scan(k,p,t,S.word(x),S.word(a),S.word(c),S.word(i2)),L.scan(k,p,xs,x,a,c,i2),scanned(k,p,xs,x,a,c,i2))

# The row in the middle, with its two checks.
def center(width: Bool, sum: Bool, j: Nat) -> S.Value:
  S.within(width,S.checked(sum,j))

def halfway(+p: S.Policy, +width: Bool, +lo: Nat, +d: Nat) ->
  {add(p,S.word(lo),S.apply(~S.shr_signed,S.checked(width,d),S.word(1n))) ==
   center(width,L.fits(p,S.Plus{},lo,S.signed_shift(d,1n)),L.plus(lo,S.signed_shift(d,1n))) : S.Value}:
  match width:
    case True{}: math(S.Plus{},p,lo,S.signed_shift(d,1n))
    case False{}: {==}

def centered(+p: S.Policy, +lo: Nat, +hi: Nat) ->
  {middle(p,S.word(lo),S.word(hi)) == center(L.fits(p,S.Minus{},hi,lo),L.fits(p,S.Plus{},lo,S.signed_shift(L.minus(hi,lo),1n)),L.middle(lo,hi)) : S.Value}:
  %Equal.sym(S.Value,S.calculate(S.Minus{},False{},p,S.word(hi),S.word(lo)),S.checked(L.fits(p,S.Minus{},hi,lo),L.minus(hi,lo)),math(S.Minus{},p,hi,lo)) :
    {add(p,S.word(lo),S.apply(~S.shr_signed,_,S.word(1n))) ==
     center(L.fits(p,S.Minus{},hi,lo),L.fits(p,S.Plus{},lo,S.signed_shift(L.minus(hi,lo),1n)),L.middle(lo,hi)) : S.Value}
  halfway(p,L.fits(p,S.Minus{},hi,lo),lo,L.minus(hi,lo))

# One round, given the row in the middle.
def round(+p: S.Policy, k: Nat, +t: S.Value, +x: S.Value, +lo: S.Value, +hi: S.Value, +mid: S.Value) -> S.Value:
  +k0 = cell(t,mid,0n)
  +k = k
  S.choose(S.binary(S.SignedLt{},S.Exact{},lo,hi),S.seq(mid,S.seq(k0,S.choose(S.binary(S.Eq{},S.Exact{},k0,x),mid,
    S.choose(S.binary(S.SignedLt{},S.Exact{},k0,x),S.seq(add(p,mid,S.word(1n)),halve(k,p,t,x,add(p,mid,S.word(1n)),hi)),
      S.seq(mid,halve(k,p,t,x,lo,mid)))))),S.boundary(True{},0n))

def plain(+r: L.Reply) -> {S.seq(S.word(0n),L.value(r)) == L.value(r) : S.Value}:
  match r:
    case L.Broken{}: {==}
    case L.Missing{}: {==}
    case L.At{i}: {==}

def last(+hit: Bool, +below: Bool, +step: Bool, +j: Nat, +up: S.Value, +down: S.Value, +ru: L.Reply, +rd: L.Reply,
         u: {up == S.seq(S.checked(step,0n),L.value(ru)) : S.Value}, d: {down == L.value(rd) : S.Value}) ->
  {S.choose(S.bit(hit),S.word(j),S.choose(S.bit(below),up,down)) ==
   L.value(Bool.pick(L.Reply,hit,L.At{j},Bool.pick(L.Reply,below,L.need(step,ru),rd))) : S.Value}:
  match hit below step:
    case True{} _ _: {==}
    case False{} True{} True{}: Equal.trans(S.Value,up,S.seq(S.word(0n),L.value(ru)),L.value(ru),u,plain(ru))
    case False{} True{} False{}: u
    case False{} False{} _: d

def stepped(+step: Bool, +k: Nat, +p: S.Policy, +t: S.Value, +x: Nat, +hi: Nat, +j2: Nat) ->
  {S.seq(S.checked(step,j2),halve(k,p,t,S.word(x),S.checked(step,j2),S.word(hi))) ==
   S.seq(S.checked(step,0n),halve(k,p,t,S.word(x),S.word(j2),S.word(hi))) : S.Value}:
  match step:
    case True{}: {==}
    case False{}: {==}

def upper(+p: S.Policy, +j: Nat, +k: Nat, +t: S.Value, +x: Nat, +hi: Nat, +step: Bool, +j2: Nat, +r: L.Reply,
          m: {add(p,S.word(j),S.word(1n)) == S.checked(step,j2) : S.Value},
          ok: {halve(k,p,t,S.word(x),S.word(j2),S.word(hi)) == L.value(r) : S.Value}) ->
  {S.seq(add(p,S.word(j),S.word(1n)),halve(k,p,t,S.word(x),add(p,S.word(j),S.word(1n)),S.word(hi))) == S.seq(S.checked(step,0n),L.value(r)) : S.Value}:
  %Equal.sym(S.Value,add(p,S.word(j),S.word(1n)),S.checked(step,j2),m) :
    {S.seq(_,halve(k,p,t,S.word(x),_,S.word(hi))) == S.seq(S.checked(step,0n),L.value(r)) : S.Value}
  %ok : {S.seq(S.checked(step,j2),halve(k,p,t,S.word(x),S.checked(step,j2),S.word(hi))) == S.seq(S.checked(step,0n),_) : S.Value}
  stepped(step,k,p,t,x,hi,j2)

def rounded(+more: Bool, +width: Bool, +sum: Bool, +inside: Bool, +w: Nat, +p: S.Policy, +k: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +lo: Nat, +hi: Nat, +j: Nat,
            +step: Bool, +ru: L.Reply, +rd: L.Reply,
            u: {S.seq(add(p,S.word(j),S.word(1n)),halve(k,p,S.table(xs),S.word(x),add(p,S.word(j),S.word(1n)),S.word(hi))) == S.seq(S.checked(step,0n),L.value(ru)) : S.Value},
            d: {halve(k,p,S.table(xs),S.word(x),S.word(lo),S.word(j)) == L.value(rd) : S.Value}) ->
  {S.choose(S.bit(more),S.seq(center(width,sum,j),S.seq(S.widen32(S.seq(center(width,sum,j),S.within(inside,S.word(w)))),
     S.choose(S.binary(S.Eq{},S.Exact{},S.widen32(S.seq(center(width,sum,j),S.within(inside,S.word(w)))),S.word(x)),center(width,sum,j),
       S.choose(S.binary(S.SignedLt{},S.Exact{},S.widen32(S.seq(center(width,sum,j),S.within(inside,S.word(w)))),S.word(x)),
         S.seq(add(p,center(width,sum,j),S.word(1n)),halve(k,p,S.table(xs),S.word(x),add(p,center(width,sum,j),S.word(1n)),S.word(hi))),
         S.seq(center(width,sum,j),halve(k,p,S.table(xs),S.word(x),S.word(lo),center(width,sum,j))))))),S.boundary(True{},0n)) ==
   L.value(L.halved(more,width,sum,inside,Nat.is_eq(D.wide(w),x),L.less(D.wide(w),x),step,j,ru,rd)) : S.Value}:
  match more width sum inside:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}:
      last(Nat.is_eq(D.wide(w),x),L.less(D.wide(w),x),step,j,
        S.seq(add(p,S.word(j),S.word(1n)),halve(k,p,S.table(xs),S.word(x),add(p,S.word(j),S.word(1n)),S.word(hi))),
        halve(k,p,S.table(xs),S.word(x),S.word(lo),S.word(j)),ru,rd,u,d)

# What a round reads at the middle row, once the row number is known.
def reads(+width: Bool, +sum: Bool, +j: Nat, +xs: List<&2,List<&2,Nat>>) ->
  {cell(S.table(xs),center(width,sum,j),0n) ==
   S.widen32(S.seq(center(width,sum,j),S.within(Nat.is_lt(j,S.rows(xs)),S.word(S.cell(S.row_at(xs,j),0n))))) : S.Value}:
  match width sum:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def halving(n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +lo: Nat, +hi: Nat) ->
  {halve(n,p,S.table(xs),S.word(x),S.word(lo),S.word(hi)) == L.value(L.halve(n,p,xs,x,lo,hi)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +width = L.fits(p,S.Minus{},hi,lo)
      +sum = L.fits(p,S.Plus{},lo,S.signed_shift(L.minus(hi,lo),1n))
      +j = L.middle(lo,hi)
      +j2 = L.plus(j,1n)
      +step = L.fits(p,S.Plus{},j,1n)
      +t = S.table(xs)
      +mid = center(width,sum,j)
      +goal = L.value(L.halve(1n+k,p,xs,x,lo,hi))
      %Equal.sym(S.Value,middle(p,S.word(lo),S.word(hi)),mid,centered(p,lo,hi)) : {round(p,k,t,S.word(x),S.word(lo),S.word(hi),_) == goal : S.Value}
      %Equal.sym(S.Value,cell(t,mid,0n),S.widen32(S.seq(mid,S.within(Nat.is_lt(j,S.rows(xs)),S.word(S.cell(S.row_at(xs,j),0n))))),reads(width,sum,j,xs)) :
        {S.choose(S.bit(L.less(lo,hi)),S.seq(mid,S.seq(_,S.choose(S.binary(S.Eq{},S.Exact{},_,S.word(x)),mid,
           S.choose(S.binary(S.SignedLt{},S.Exact{},_,S.word(x)),S.seq(add(p,mid,S.word(1n)),halve(k,p,t,S.word(x),add(p,mid,S.word(1n)),S.word(hi))),
             S.seq(mid,halve(k,p,t,S.word(x),S.word(lo),mid)))))),S.boundary(True{},0n)) == goal : S.Value}
      rounded(L.less(lo,hi),width,sum,Nat.is_lt(j,S.rows(xs)),S.cell(S.row_at(xs,j),0n),p,k,xs,x,lo,hi,j,step,L.halve(k,p,xs,x,j2,hi),L.halve(k,p,xs,x,lo,j),
        upper(p,j,k,t,x,hi,step,j2,L.halve(k,p,xs,x,j2,hi),math(S.Plus{},p,j,1n),halving(k,p,xs,x,j2,hi)),halving(k,p,xs,x,lo,j))

def held(strict: Bool, x: S.Value, y: S.Value) -> S.Value:
  match strict:
    case True{}: S.seq(x,y)
    case False{}: y

# The whole function. The source also names the two ends of the interval
# before the halving search, so a fault in one of them comes first.
def body(+strict: Bool, +n: Nat, +p: S.Policy, +t: S.Value, +x: S.Value, +a: S.Value, +c: S.Value) -> S.Value:
  S.seq(a,S.seq(c,S.choose(S.binary(S.Eq{},S.Exact{},c,S.word(0n)),S.boundary(True{},0n),
    S.choose(S.binary(S.SignedLt{},S.Exact{},c,S.word(8n)),held(strict,S.word(0n),held(strict,c,scan(n,p,t,x,a,c,S.word(0n)))),
      held(strict,a,held(strict,add(p,a,c),halve(n,p,t,x,a,add(p,a,c))))))))

def call(+strict: Bool, +n: Nat, +p: S.Policy, +o: S.Value, +s: S.Value, +t: S.Value, +i: S.Value, +x: S.Value) -> S.Value:
  S.seq(o,S.seq(i,S.seq(x,body(strict,n,p,t,x,cell(s,i,0n),cell(s,i,1n)))))

def scans(+strict: Bool, +v: S.Value, +w: S.Value, +c: Nat, ok: {v == w : S.Value}) ->
  {held(strict,S.word(0n),held(strict,S.word(c),v)) == w : S.Value}:
  match strict:
    case True{}: ok
    case False{}: ok

def halves(+strict: Bool, +ok: Bool, +n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +a: Nat, +b: Nat) ->
  {held(strict,S.word(a),held(strict,S.checked(ok,b),halve(1n+n,p,S.table(xs),S.word(x),S.word(a),S.checked(ok,b)))) ==
   L.value(L.need(ok,L.halve(1n+n,p,xs,x,a,b))) : S.Value}:
  match strict ok:
    case True{} True{}: halving(1n+n,p,xs,x,a,b)
    case False{} True{}: halving(1n+n,p,xs,x,a,b)
    case True{} False{}: {==}
    case False{} False{}: {==}

def chosen(+none: Bool, +few: Bool, +v: S.Value, +w: S.Value, +r: L.Reply, +q: L.Reply, a: {v == L.value(r) : S.Value}, b: {w == L.value(q) : S.Value}) ->
  {S.choose(S.bit(none),S.boundary(True{},0n),S.choose(S.bit(few),v,w)) ==
   L.value(Bool.pick(L.Reply,none,L.Missing{},Bool.pick(L.Reply,few,r,q))) : S.Value}:
  match none few:
    case True{} _: {==}
    case False{} True{}: a
    case False{} False{}: b

def bodied(+strict: Bool, +n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +a: Nat, +c: Nat) ->
  {body(strict,1n+n,p,S.table(xs),S.word(x),S.word(a),S.word(c)) == L.value(L.chosen(1n+n,p,xs,x,a,c)) : S.Value}:
  +ok = L.fits(p,S.Plus{},a,c)
  +b = L.plus(a,c)
  +v = held(strict,S.word(0n),held(strict,S.word(c),scan(1n+n,p,S.table(xs),S.word(x),S.word(a),S.word(c),S.word(0n))))
  %Equal.sym(S.Value,add(p,S.word(a),S.word(c)),S.checked(ok,b),math(S.Plus{},p,a,c)) :
    {S.choose(S.bit(Nat.is_eq(c,0n)),S.boundary(True{},0n),S.choose(S.bit(L.less(c,8n)),v,
      held(strict,S.word(a),held(strict,_,halve(1n+n,p,S.table(xs),S.word(x),S.word(a),_))))) == L.value(L.chosen(1n+n,p,xs,x,a,c)) : S.Value}
  chosen(Nat.is_eq(c,0n),L.less(c,8n),v,held(strict,S.word(a),held(strict,S.checked(ok,b),halve(1n+n,p,S.table(xs),S.word(x),S.word(a),S.checked(ok,b)))),
    L.scan(1n+n,p,xs,x,a,c,0n),L.need(ok,L.halve(1n+n,p,xs,x,a,b)),
    scans(strict,scan(1n+n,p,S.table(xs),S.word(x),S.word(a),S.word(c),S.word(0n)),L.value(L.scan(1n+n,p,xs,x,a,c,0n)),c,scanned(1n+n,p,xs,x,a,c,0n)),
    halves(strict,ok,n,p,xs,x,a,b))

def opened(+inside: Bool, +strict: Bool, +n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +a: Nat, +c: Nat) ->
  {body(strict,1n+n,p,S.table(xs),S.word(x),S.widen32(S.within(inside,S.word(a))),S.widen32(S.within(inside,S.word(c)))) ==
   L.value(L.need(inside,L.chosen(1n+n,p,xs,x,D.wide(a),D.wide(c)))) : S.Value}:
  match inside:
    case True{}: bodied(strict,n,p,xs,x,D.wide(a),D.wide(c))
    case False{}: {==}

def found(+strict: Bool, +n: Nat, +p: S.Policy, +o: S.Atom, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {call(strict,1n+n,p,S.Good{o},S.table(sets),S.table(xs),S.word(i),S.word(x)) == L.value(L.find(1n+n,p,sets,xs,i,x)) : S.Value}:
  opened(Nat.is_lt(i,S.rows(sets)),strict,n,p,xs,x,S.cell(S.row_at(sets,i),0n),S.cell(S.row_at(sets,i),1n))
