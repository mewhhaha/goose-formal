import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Positive.bend as Pos
import ./SignedOrder.bend as O
import ./SignedMath.bend as M
import ./Threshold.bend as T
import ./CloneDepth.bend as Depth
import ./Recursion.bend as Rec

# Queries that stop once their depth exceeds a limit. The number of calls
# is a constant that waits for an input, see S.after_known. The proofs
# replace it here, so that nothing ever compares two terms with all calls.
def known(+input: Nat,+calls: Nat) -> {S.after_known(input,calls) == calls : Nat}:
  match input:
    case 0n: {==}
    case 1n+_: {==}

# The depths from d up to the limit, counted by the calls that are left.
def rest(l: Nat,d: Nat) -> Nat:
  match l d:
    case 0n _: 0n
    case 1n+l 0n: 1n+l
    case 1n+l 1n+d: rest(l,d)

def rest_all(l: Nat) -> {rest(l,0n) == l : Nat}:
  match l:
    case 0n: {==}
    case 1n+l: {==}

def wider(a: Nat,b: Nat,ok: Rec.Yes(Rec.within(a,b))) -> Rec.Yes(Rec.within(a,1n+b)):
  match a b:
    case 0n _: {==}
    case 1n+ +a 0n: Empty.absurd(Rec.Yes(Rec.within(a,0n)),Rec.never(ok))
    case 1n+a 1n+b: wider(a,b,ok)

def rest_within(l: Nat,d: Nat) -> Rec.Yes(Rec.within(rest(l,d),l)):
  match l d:
    case 0n _: {==}
    case 1n+ +l 0n: Rec.within_same(1n+l)
    case 1n+ +l 1n+ +d: wider(rest(l,d),l,rest_within(l,d))

def started(+limit: Nat,+d: Nat) -> Rec.Yes(Rec.within(1n+rest(1n+limit,d),2n+limit)):
  rest_within(1n+limit,d)

def nothing_below(d: Nat,ok: Z.Below(d,0n)) -> Empty:
  match d:
    case 0n: ok
    case 1n+_: ok

def shorter(l: Nat,d: Nat,+n: Nat,below: Z.Below(d,l),ok: Rec.Yes(Rec.within(rest(l,d),n))) -> Rec.Yes(Rec.within(1n+rest(l,1n+d),n)):
  match l d:
    case 0n _: Empty.absurd(Rec.Yes(Rec.within(1n,n)),nothing_below(d,below))
    case 1n+ +l 0n:
      %Equal.sym(Nat,rest(l,0n),l,rest_all(l)) : Rec.Yes(Rec.within(1n+_,n))
      ok
    case 1n+l 1n+d: shorter(l,d,n,below,ok)

# A depth that is not negative is below the sign weight.
def not_high(b: Bool,+d: Nat,ok: Rec.Yes(Cmp.is_ge(Z.order(b,False{},d,0n)))) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},Rec.never(ok))

def not_past(c: Cmp,ok: {Cmp.is_ge(c) == False{} : Bool}) -> Rec.Yes(Cmp.is_lt(c)):
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd(Rec.Yes(False{}),Rec.never(Equal.sym(Bool,True{},False{},ok)))
    case GT{}: Empty.absurd(Rec.Yes(False{}),Rec.never(Equal.sym(Bool,True{},False{},ok)))

def positive_at(+k: Nat,+d: Nat,ok: {Z.high(k,d) == False{} : Bool}) -> Rec.Yes(Rec.word_at(k,d)):
  not_past(Nat.cmp(d,Z.weight(k)),%Z.sign_threshold(k,d) : {_ == False{} : Bool} ok)

def positive(+d: Nat,ok: Rec.Yes(Cmp.is_ge(Z.compare(d,0n)))) -> Rec.Yes(Rec.word_at(63n,d)):
  positive_at(63n,d,not_high(Z.high(63n,d),d,ok))

def low_at(+k: Nat,+d: Nat,fit: Z.Below(d,Z.weight(k))) -> {Z.high(k,d) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(k,d),Nat.is_ge(d,Z.weight(k)),Z.sign_threshold(k,d)) : {_ == False{} : Bool}
  %Equal.sym(Cmp,Nat.cmp(d,Z.weight(k)),LT{},O.less(d,Z.weight(k),fit)) : {Cmp.is_ge(_) == False{} : Bool}
  {==}

# A test that did not stop the query, on two numbers without a sign.
def under(+k: Nat,+d: Nat,+limit: Nat,fit: Rec.Yes(Rec.word_at(k,d)),small: Z.Below(limit,Z.weight(k)),
             open: {Cmp.is_gt(O.order(k,d,limit)) == False{} : Bool}) -> Z.Below(d,1n+limit):
  M.at_most(d,limit,Depth.closed(Nat.cmp(d,limit),
    %low_at(k,d,Rec.word_below(k,d,fit)) : {Cmp.is_gt(Z.order(_,False{},d,limit)) == False{} : Bool}
    %low_at(k,limit,small) : {Cmp.is_gt(Z.order(Z.high(k,d),_,d,limit)) == False{} : Bool}
    open))

def next_below(+k: Nat,+d: Nat,+limit: Nat,below: Z.Below(d,1n+limit),room: Z.Below(1n+limit,Z.weight(k))) -> Z.Below(1n+d,Z.weight(k)):
  T.grow(1n+d,2n+limit,Z.weight(k),below,room)

def next_at(+k: Nat,+d: Nat,fit: Z.Below(1n+d,Z.weight(k))) -> {S.sum(1n+k,d,1n) == 1n+d : Nat}:
  %A.swap(d,1n) : {S.sum(1n+k,d,1n) == _ : Nat}
  Pos.residue(1n+k,d,1n,%Equal.sym(Nat,Nat.add(d,1n),1n+d,A.swap(d,1n)) : Z.Below(_,Z.weight(1n+k)) Pos.extend(k,1n+d,fit))

def next(+k: Nat,+d: Nat,+limit: Nat,below: Z.Below(d,1n+limit),room: Z.Below(1n+limit,Z.weight(k))) -> {S.sum(1n+k,d,1n) == 1n+d : Nat}:
  next_at(k,d,next_below(k,d,limit,below,room))

# What a nested call needs, one level deeper and with one call less.
def next_fits(+k: Nat,+d: Nat,+limit: Nat,below: Z.Below(d,1n+limit) & Z.Below(d,1n+limit),
              room: Z.Below(1n+limit,Z.weight(k)) & Z.Below(1n+limit,Z.weight(k))) -> Rec.Yes(Rec.word_at(k,S.sum(1n+k,d,1n))):
  (b,c) = below
  (r,s) = room
  %Equal.sym(Nat,S.sum(1n+k,d,1n),1n+d,next(k,d,limit,b,r)) : Rec.Yes(Rec.word_at(k,_))
  Rec.shown_below(1n+d,Z.weight(k),next_below(k,d,limit,c,s))

def deeper(+k: Nat,+d: Nat,+limit: Nat,+n: Nat,below: Z.Below(d,1n+limit) & Z.Below(d,1n+limit),
           room: Z.Below(1n+limit,Z.weight(k)),ok: Rec.Yes(Rec.within(1n+rest(1n+limit,d),1n+n))) ->
  Rec.Yes(Rec.within(1n+rest(1n+limit,S.sum(1n+k,d,1n)),n)):
  (b,c) = below
  %Equal.sym(Nat,S.sum(1n+k,d,1n),1n+d,next(k,d,limit,b,room)) : Rec.Yes(Rec.within(1n+rest(1n+limit,_),n))
  shorter(1n+limit,d,n,c,ok)

# A nested call has an answer, unless the test stopped the query first.
def call_at(c: Cmp,-answer: Bool,ok: {Cmp.is_gt(c) == False{} : Bool} -> Rec.Yes(answer)) -> Rec.Yes(Rec.implies(Cmp.is_le(c),answer)):
  match c:
    case LT{}: ok({==})
    case EQ{}: ok({==})
    case GT{}: {==}

def word(+k: Nat,+d: Nat,ok: Rec.Yes(Rec.word_at(k,d))) -> Rec.Yes(Rec.word_at(1n+k,d)):
  Rec.shown_below(d,Z.weight(1n+k),Pos.extend(k,d,Rec.word_below(k,d,ok)))

# The same two facts for signed 64-bit depths. The limit is still a
# variable here, because Bend runs out of stack when it is a number.
def nested_call_at(+k: Nat,+d: Nat,+limit: Nat,+n: Nat,+fit: Rec.Yes(Rec.word_at(k,limit)),+room: Rec.Yes(Rec.word_at(k,1n+limit)),
                   +word: Rec.Yes(Rec.word_at(k,d)),ok: Rec.Yes(Rec.within(1n+rest(1n+limit,d),1n+n)),
                   +open: {Cmp.is_gt(O.order(k,d,limit)) == False{} : Bool}) ->
  Rec.Yes(Rec.within(1n+rest(1n+limit,S.sum(1n+k,d,1n)),n)):
  deeper(k,d,limit,n,(under(k,d,limit,word,Rec.word_below(k,limit,fit),open),under(k,d,limit,word,Rec.word_below(k,limit,fit),open)),Rec.word_below(k,1n+limit,room),ok)

def nested_word_at(+k: Nat,+d: Nat,+limit: Nat,+fit: Rec.Yes(Rec.word_at(k,limit)),
                   +room: Rec.Yes(Rec.word_at(k,1n+limit)),
                   +word: Rec.Yes(Rec.word_at(k,d)),
                   +open: {Cmp.is_gt(O.order(k,d,limit)) == False{} : Bool}) -> Rec.Yes(Rec.word_at(k,S.sum(1n+k,d,1n))):
  next_fits(k,d,limit,(under(k,d,limit,word,Rec.word_below(k,limit,fit),open),under(k,d,limit,word,Rec.word_below(k,limit,fit),open)),(Rec.word_below(k,1n+limit,room),Rec.word_below(k,1n+limit,room)))

def nested_call_in(+k: Nat,+d: Nat,+limit: Nat,+n: Nat,fit: Z.Below(limit,Z.weight(k)),room: Z.Below(1n+limit,Z.weight(k)),
                   +word: Rec.Yes(Rec.word_at(k,d)),ok: Rec.Yes(Rec.within(1n+rest(1n+limit,d),1n+n)),
                   +open: {Cmp.is_gt(O.order(k,d,limit)) == False{} : Bool}) ->
  Rec.Yes(Rec.within(1n+rest(1n+limit,S.sum(1n+k,d,1n)),n)):
  nested_call_at(k,d,limit,n,Rec.shown_below(limit,Z.weight(k),fit),Rec.shown_below(1n+limit,Z.weight(k),room),word,ok,open)

def nested_word_in(+k: Nat,+d: Nat,+limit: Nat,fit: Z.Below(limit,Z.weight(k)),room: Z.Below(1n+limit,Z.weight(k)),
                   +word: Rec.Yes(Rec.word_at(k,d)),
                   +open: {Cmp.is_gt(O.order(k,d,limit)) == False{} : Bool}) -> Rec.Yes(Rec.word_at(k,S.sum(1n+k,d,1n))):
  nested_word_at(k,d,limit,Rec.shown_below(limit,Z.weight(k),fit),Rec.shown_below(1n+limit,Z.weight(k),room),word,open)

# The nested call for all depths e at once, used at the depth d + 1. The
# caller never sees the sum, which Bend would try to evaluate.
def call_at_next(+k: Nat,+d: Nat,+limit: Nat,+n: Nat,-answer: Nat -> Bool,
                 fit: Z.Below(limit,Z.weight(k)) & Z.Below(limit,Z.weight(k)),
                 room: Z.Below(1n+limit,Z.weight(k)) & Z.Below(1n+limit,Z.weight(k)),
                 +word: Rec.Yes(Rec.word_at(k,d)),+ok: Rec.Yes(Rec.within(1n+rest(1n+limit,d),1n+n)),
                 call: @+e:Nat -> Rec.Yes(Rec.within(1n+rest(1n+limit,e),n)) -> Rec.Yes(Rec.word_at(k,e)) -> Rec.Yes(answer(e))) ->
  Rec.Yes(Rec.implies(Cmp.is_le(O.order(k,d,limit)),answer(S.sum(1n+k,d,1n)))):
  (f,g) = fit
  (r,s) = room
  call_at(O.order(k,d,limit),answer(S.sum(1n+k,d,1n)),+open =>
    call(S.sum(1n+k,d,1n),nested_call_in(k,d,limit,n,f,r,word,ok,open),nested_word_in(k,d,limit,g,s,word,open)))

def call_deeper(+d: Nat,+limit: Nat,+n: Nat,-answer: Nat -> Bool,
                fit: Z.Below(limit,Z.weight(63n)) & Z.Below(limit,Z.weight(63n)),
                room: Z.Below(1n+limit,Z.weight(63n)) & Z.Below(1n+limit,Z.weight(63n)),
                +word: Rec.Yes(Rec.word_at(63n,d)),+ok: Rec.Yes(Rec.within(1n+rest(1n+limit,d),1n+n)),
                call: @+e:Nat -> Rec.Yes(Rec.within(1n+rest(1n+limit,e),n)) -> Rec.Yes(Rec.word_at(63n,e)) -> Rec.Yes(answer(e))) ->
  Rec.Yes(Rec.implies(Cmp.is_le(Z.compare(d,limit)),answer(S.sum(64n,d,1n)))):
  call_at_next(63n,d,limit,n,answer,fit,room,word,ok,call)
