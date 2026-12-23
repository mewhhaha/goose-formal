import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Contracts.bend as E
import ./Capture.bend as C
import ./Requires.bend as R
import ./Model.bend as M
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./IndexKey.bend as K
import ./ArrayPath.bend as A
import ./ArrayPathValue.bend as V
import ./ArrayPathSafety.bend as P
import ./Token.bend as T
import ./Bounds.bend as B
import ./TokenWindow.bend as X
import ./Window.bend as W
import ./LenTarget.bend as Spec
import ./LenTargetPath.bend as Q
import ./LenTargetName.bend as N
import ./LenTargetSource.bend as L
import ./LenTargetSafety.bend as F

# Connect the entry condition of the function, and the condition that is
# tested before each call, with the decisions of the function.
def path(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  P.pathed(xs,ys,zs,fs,P.walked(xs,v))

def name(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +lo = S.widen32(L.col(tokens,v,1n))
  +hi = S.widen32(L.col(tokens,v,2n))
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),S.binary(S.SignedGe{},S.Exact{},v,S.length(S.table(tokens)))),
    S.binary(S.And{},S.Exact{},S.binary(S.Le{},S.Exact{},lo,hi),S.binary(S.Le{},S.Exact{},hi,S.length(S.view(text)))))

def needed(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +k: S.Value, +u: S.Value, +first: S.Value, one: S.Value, text: S.Value, two: S.Value) -> S.Value:
  +yes = S.bit(True{})
  S.choose(F.both(S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(20n)),S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n))),
    S.choose(F.both(F.both(S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},L.col(zs,S.widen32(u),5n),S.word(64n)),S.word(0n)),
        S.binary(S.Eq{},S.Exact{},L.col(zs,S.widen32(u),9n),S.word(21n))),S.binary(S.SignedGe32{},S.Exact{},first,S.word(0n))),
      S.choose(S.binary(S.SignedLt32{},S.Exact{},L.col(xs,S.widen32(first),6n),S.word(0n)),one,yes),yes),
    S.choose(F.both(S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(21n)),S.binary(S.SignedLt32{},S.Exact{},u,S.word(0n))),S.choose(text,two,S.bit(False{})),yes))

def needs(sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +kind: Nat, +sym: Nat, +first: Nat, one: S.Value, text: S.Value, two: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),needed(xs,zs,S.within(inside,S.word(kind)),S.within(inside,S.word(sym)),S.within(inside,S.word(first)),one,text,two))

def condition(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {G.eval(R.entry(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{}) ==
   needs(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,zs,D.value(xs,i,2n),D.value(xs,i,11n),D.value(xs,i,4n),path(xs,ys,zs,fs,L.row(Nat.is_lt(i,S.rows(xs)),D.value(xs,i,4n))),
     name(text,tokens,L.row(Nat.is_lt(i,S.rows(xs)),D.value(xs,i,3n))),path(xs,ys,zs,fs,L.row(Nat.is_lt(i,S.rows(xs)),D.value(xs,i,7n)))) : S.Value}:
  {==}

# The condition tested before each call is the same one.
def asked(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +v: S.Value, +env: G.Env) ->
  {G.eval(L.rule(R.rules(),4n),Q.scope(Q.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),v,env),S.Exact{}) == path(xs,ys,zs,fs,v) : S.Value}:
  {==}

def spelled(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +v: S.Value, +env: G.Env) ->
  {G.eval(L.rule(R.rules(),1n),N.scope(Q.program(text,tokens,xs,ys,zs),v,L.len(),env),S.Exact{}) == name(text,tokens,v) : S.Value}:
  {==}

# Each decision reads its cell or fails with it.
def reduced(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +kind: Nat, +sym: Nat, +first: Nat, +one: S.Value, +text: S.Value, +two: S.Value,
            ok: P.Holds(needed(xs,zs,S.word(kind),S.word(sym),S.word(first),one,text,two))) ->
  P.Holds(F.entry(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)))),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Nat.is_eq(D.value(zs,D.wide(sym),9n),21n))),Cmp.is_ge(Z.compare32(first,0n)),S.within(Nat.is_lt(D.wide(first),S.rows(xs)),S.bit(Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)))),Nat.is_eq(D.wide(kind),21n),one,text,two)):
  %L.flagged(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n)) : P.Holds(F.entry(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),_,S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Nat.is_eq(D.value(zs,D.wide(sym),9n),21n))),Cmp.is_ge(Z.compare32(first,0n)),S.within(Nat.is_lt(D.wide(first),S.rows(xs)),S.bit(Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)))),Nat.is_eq(D.wide(kind),21n),one,text,two))
  %L.indexed(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),9n)) : P.Holds(F.entry(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),L.builtin(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n)),_,Cmp.is_ge(Z.compare32(first,0n)),S.within(Nat.is_lt(D.wide(first),S.rows(xs)),S.bit(Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)))),Nat.is_eq(D.wide(kind),21n),one,text,two))
  %L.ended(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n)) : P.Holds(F.entry(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),L.builtin(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n)),L.length(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),9n)),Cmp.is_ge(Z.compare32(first,0n)),_,Nat.is_eq(D.wide(kind),21n),one,text,two))
  ok

def outcome(sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +kind: Nat, +sym: Nat, +first: Nat, +hit: S.Value, +other: S.Value, +same: S.Value, +no: S.Value) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(inside,Spec.called(Nat.is_eq(D.wide(kind),20n),Cmp.is_ge(Z.compare32(sym,0n)),Nat.is_lt(D.wide(sym),S.rows(zs)),Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)),Nat.is_eq(D.value(zs,D.wide(sym),9n),21n),Cmp.is_ge(Z.compare32(first,0n)),Nat.is_lt(D.wide(first),S.rows(xs)),Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)),hit,
    Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(kind),21n),Cmp.is_lt(Z.compare32(sym,0n))),S.choose(same,other,no),no))))

def total(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +kind: Nat, +sym: Nat, +first: Nat, +one: S.Value, +text: S.Value, +two: S.Value, +hit: S.Value, +other: S.Value, +valid: Bool, +same: Bool, +no: S.Value,
          ok: P.Holds(needs(sign,inside,xs,zs,kind,sym,first,one,text,two)), call: B.Truth(inside) -> P.Holds(one) -> P.Total(hit), spell: B.Truth(inside) -> P.Holds(text) -> {valid == True{} : Bool},
          go: B.Truth(inside) -> P.Holds(two) -> P.Total(other), none: P.Total(no)) ->
  P.Total(outcome(sign,inside,xs,zs,kind,sym,first,hit,other,S.within(valid,S.bit(same)),no)):
  match sign inside:
    case LT{} _: none
    case EQ{} False{}: P.fault(S.Fault{},ok)
    case GT{} False{}: P.fault(S.Fault{},ok)
    case EQ{} True{}: F.total(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),Nat.is_lt(D.wide(sym),S.rows(zs)),Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)),Nat.is_eq(D.value(zs,D.wide(sym),9n),21n),Cmp.is_ge(Z.compare32(first,0n)),Nat.is_lt(D.wide(first),S.rows(xs)),Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)),Nat.is_eq(D.wide(kind),21n),valid,same,one,text,two,hit,other,no,
      reduced(xs,zs,kind,sym,first,one,text,two,ok),call(Unit{}),spell(Unit{}),go(Unit{}),none)
    case GT{} True{}: F.total(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),Nat.is_lt(D.wide(sym),S.rows(zs)),Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)),Nat.is_eq(D.value(zs,D.wide(sym),9n),21n),Cmp.is_ge(Z.compare32(first,0n)),Nat.is_lt(D.wide(first),S.rows(xs)),Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)),Nat.is_eq(D.wide(kind),21n),valid,same,one,text,two,hit,other,no,
      reduced(xs,zs,kind,sym,first,one,text,two,ok),call(Unit{}),spell(Unit{}),go(Unit{}),none)

# The checks before the calls hold, so they do not change the result.
def kept(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +kind: Nat, +sym: Nat, +first: Nat, +one: S.Value, +text: S.Value, +two: S.Value, +hit: S.Value, +other: S.Value, +same: S.Value, +no: S.Value,
         ok: P.Holds(needed(xs,zs,S.word(kind),S.word(sym),S.word(first),one,text,two))) ->
  {L.tests(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),L.builtin(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n)),L.length(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),9n)),Cmp.is_ge(Z.compare32(first,0n)),L.last(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n)),S.choose(one,hit,S.Fault{}),S.choose(F.both(F.both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),S.choose(text,same,S.Fault{})),S.choose(two,other,S.Fault{}),no)) == L.tests(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),L.builtin(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n)),L.length(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),9n)),Cmp.is_ge(Z.compare32(first,0n)),L.last(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n)),hit,S.choose(F.both(F.both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),same),other,no)) : S.Value}:
  %Equal.sym(S.Value,L.builtin(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n)),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)))),L.flagged(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),5n))) : {L.tests(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),_,L.length(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),9n)),Cmp.is_ge(Z.compare32(first,0n)),L.last(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n)),S.choose(one,hit,S.Fault{}),S.choose(F.both(F.both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),S.choose(text,same,S.Fault{})),S.choose(two,other,S.Fault{}),no)) == L.tests(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),_,L.length(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),9n)),Cmp.is_ge(Z.compare32(first,0n)),L.last(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n)),hit,S.choose(F.both(F.both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),same),other,no)) : S.Value}
  %Equal.sym(S.Value,L.length(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),9n)),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Nat.is_eq(D.value(zs,D.wide(sym),9n),21n))),L.indexed(Nat.is_lt(D.wide(sym),S.rows(zs)),D.value(zs,D.wide(sym),9n))) : {L.tests(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)))),_,Cmp.is_ge(Z.compare32(first,0n)),L.last(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n)),S.choose(one,hit,S.Fault{}),S.choose(F.both(F.both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),S.choose(text,same,S.Fault{})),S.choose(two,other,S.Fault{}),no)) == L.tests(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)))),_,Cmp.is_ge(Z.compare32(first,0n)),L.last(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n)),hit,S.choose(F.both(F.both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),same),other,no)) : S.Value}
  %Equal.sym(S.Value,L.last(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n)),S.within(Nat.is_lt(D.wide(first),S.rows(xs)),S.bit(Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)))),L.ended(Nat.is_lt(D.wide(first),S.rows(xs)),D.value(xs,D.wide(first),6n))) : {L.tests(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)))),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Nat.is_eq(D.value(zs,D.wide(sym),9n),21n))),Cmp.is_ge(Z.compare32(first,0n)),_,S.choose(one,hit,S.Fault{}),S.choose(F.both(F.both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),S.choose(text,same,S.Fault{})),S.choose(two,other,S.Fault{}),no)) == L.tests(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)))),S.within(Nat.is_lt(D.wide(sym),S.rows(zs)),S.bit(Nat.is_eq(D.value(zs,D.wide(sym),9n),21n))),Cmp.is_ge(Z.compare32(first,0n)),_,hit,S.choose(F.both(F.both(S.bit(Nat.is_eq(D.wide(kind),21n)),S.bit(Cmp.is_lt(Z.compare32(sym,0n)))),same),other,no)) : S.Value}
  F.checked(Nat.is_eq(D.wide(kind),20n),Z.compare32(sym,0n),Nat.is_lt(D.wide(sym),S.rows(zs)),Bool.not(K.clear(64n,D.value(zs,D.wide(sym),5n),64n)),Nat.is_eq(D.value(zs,D.wide(sym),9n),21n),Cmp.is_ge(Z.compare32(first,0n)),Nat.is_lt(D.wide(first),S.rows(xs)),Cmp.is_lt(Z.compare32(D.value(xs,D.wide(first),6n),0n)),Nat.is_eq(D.wide(kind),21n),same,one,text,two,hit,other,no,reduced(xs,zs,kind,sym,first,one,text,two,ok))

def unchanged(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +kind: Nat, +sym: Nat, +first: Nat, +one: S.Value, +text: S.Value, +two: S.Value, +hit: S.Value, +other: S.Value, +same: S.Value, +no: S.Value,
              ok: P.Holds(needs(sign,inside,xs,zs,kind,sym,first,one,text,two))) ->
  {L.opened(sign,inside,xs,zs,kind,sym,first,S.choose(one,hit,S.Fault{}),S.choose(two,other,S.Fault{}),S.choose(text,same,S.Fault{}),no) ==
   L.opened(sign,inside,xs,zs,kind,sym,first,hit,other,same,no) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: kept(xs,zs,kind,sym,first,one,text,two,hit,other,same,no,ok)
    case GT{} True{}: kept(xs,zs,kind,sym,first,one,text,two,hit,other,same,no,ok)

def pathed(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +inside: Bool, +v: Nat, +env: G.Env) ->
  {L.path(True{},Q.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),L.row(inside,v),env,S.Exact{}) ==
   S.within(inside,S.choose(path(xs,ys,zs,fs,L.row(inside,v)),A.result(xs,ys,zs,fs,b,c,D.wide(v)),S.Fault{})) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +w = S.word(D.wide(v))
      +out = A.result(xs,ys,zs,fs,b,c,D.wide(v))
      %Q.checked(text,tokens,xs,ys,zs,fs,a,b,c,D.wide(v),env) : {S.choose(G.eval(L.rule(R.rules(),4n),Q.scope(Q.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),w,env),S.Exact{}),
        G.eval(Q.body(True{}),Q.scope(Q.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),w,env),S.Exact{}),S.Fault{}) == S.choose(path(xs,ys,zs,fs,w),_,S.Fault{}) : S.Value}
      %asked(text,tokens,xs,ys,zs,fs,a,b,c,w,env) : {S.choose(G.eval(L.rule(R.rules(),4n),Q.scope(Q.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),w,env),S.Exact{}),
        G.eval(Q.body(True{}),Q.scope(Q.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),w,env),S.Exact{}),S.Fault{}) == S.choose(_,G.eval(Q.body(True{}),Q.scope(Q.program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),w,env),S.Exact{}),S.Fault{}) : S.Value}
      {==}

def compared(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +inside: Bool, +v: Nat, +env: G.Env) ->
  {L.token(True{},Q.program(text,tokens,xs,ys,zs),L.row(inside,v),env,S.Exact{}) ==
   S.within(inside,S.choose(name(text,tokens,L.row(inside,v)),X.same(text,tokens,D.wide(v),[108n,101n,110n]),S.Fault{})) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +w = S.word(D.wide(v))
      +scope = N.scope(Q.program(text,tokens,xs,ys,zs),w,L.len(),env)
      +body = G.eval(C.body1(),scope,S.Exact{})
      %N.source(S.Exact{},env,text,tokens,xs,ys,zs,D.wide(v),[108n,101n,110n]) : {S.choose(G.eval(L.rule(R.rules(),1n),scope,S.Exact{}),body,S.Fault{}) == S.choose(name(text,tokens,w),_,S.Fault{}) : S.Value}
      %spelled(text,tokens,xs,ys,zs,w,env) : {S.choose(G.eval(L.rule(R.rules(),1n),scope,S.Exact{}),body,S.Fault{}) == S.choose(_,body,S.Fault{}) : S.Value}
      {==}

# Both trees reach the same calls with conditions that hold.
def calls(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, ok: P.Holds(G.eval(R.entry(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{}))) ->
  {G.eval(E.enforce(C.tree(),R.rules()),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{}) == G.eval(C.tree(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{}) : S.Value}:
  +r = Q.program(text,tokens,xs,ys,zs)
  +s = V.facts(fs)
  +k = V.state(a,b,c)
  +w = S.word(i)
  +in = Nat.is_lt(i,S.rows(xs))
  +env = L.inner(r,s,k,w)
  +first = D.value(xs,i,4n)
  +left = D.value(xs,i,7n)
  +word = D.value(xs,i,3n)
  +one = path(xs,ys,zs,fs,L.row(in,first))
  +two = path(xs,ys,zs,fs,L.row(in,left))
  +text_ok = name(text,tokens,L.row(in,word))
  +hit = A.result(xs,ys,zs,fs,b,c,D.wide(first))
  +next = A.result(xs,ys,zs,fs,b,c,D.wide(left))
  +same = X.same(text,tokens,D.wide(word),[108n,101n,110n])
  +out = Spec.result(text,tokens,xs,ys,zs,fs,b,c,i)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{}),out,L.source(text,tokens,xs,ys,zs,fs,a,b,c,i,S.Exact{})) :
    {G.eval(E.enforce(C.tree(),R.rules()),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{}) == _ : S.Value}
  %L.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i) : {G.eval(E.enforce(C.tree(),R.rules()),_,S.Exact{}) == out : S.Value}
  %L.guarded() : {G.eval(_,L.scope(r,s,k,w),S.Exact{}) == out : S.Value}
  L.resulted(True{},r,s,k,w,S.Exact{},L.row(in,first),L.row(in,left),L.row(in,word),
    S.within(in,S.choose(one,hit,S.Fault{})),S.within(in,S.choose(two,next,S.Fault{})),S.within(in,S.choose(text_ok,same,S.Fault{})),out,{==},{==},{==},
    pathed(text,tokens,xs,ys,zs,fs,a,b,c,in,first,env),pathed(text,tokens,xs,ys,zs,fs,a,b,c,in,left,env),compared(text,tokens,xs,ys,zs,in,word,env),
    Equal.trans(S.Value,L.opened(Z.compare(i,0n),in,xs,zs,D.value(xs,i,2n),D.value(xs,i,11n),first,S.choose(one,hit,S.Fault{}),S.choose(two,next,S.Fault{}),S.choose(text_ok,same,S.Fault{}),A.miss(b,c)),
      L.opened(Z.compare(i,0n),in,xs,zs,D.value(xs,i,2n),D.value(xs,i,11n),first,hit,next,same,A.miss(b,c)),out,
      unchanged(Z.compare(i,0n),in,xs,zs,D.value(xs,i,2n),D.value(xs,i,11n),first,one,text_ok,two,hit,next,same,A.miss(b,c),ok),
      L.finished(text,tokens,xs,ys,zs,fs,a,b,c,i)))

def reached(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +inside: Bool, +v: Nat, here: B.Truth(inside), ok: P.Holds(path(xs,ys,zs,fs,L.row(inside,v)))) -> P.Total(A.result(xs,ys,zs,fs,b,c,D.wide(v))):
  match inside:
    case False{}: match here:
    case True{}: P.total(xs,ys,zs,fs,b,c,D.wide(v),ok)

def fits(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +inside: Bool, +v: Nat, here: B.Truth(inside), ok: P.Holds(name(text,tokens,L.row(inside,v)))) ->
  {T.valid(text,tokens,D.wide(v)) == True{} : Bool}:
  match inside:
    case False{}: match here:
    case True{}:
      +t = D.wide(v)
      T.safe(Cmp.is_lt(Z.compare(t,0n)),Cmp.is_ge(Z.compare(t,S.rows(tokens))),Nat.is_lt(t,S.rows(tokens)),S.row_at(tokens,t),S.count(text),ok)

def defined(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, ok: P.Holds(G.eval(R.entry(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{}))) -> P.Total(Spec.result(text,tokens,xs,ys,zs,fs,b,c,i)):
  +in = Nat.is_lt(i,S.rows(xs))
  +first = D.value(xs,i,4n)
  +left = D.value(xs,i,7n)
  +word = D.value(xs,i,3n)
  total(Z.compare(i,0n),in,xs,zs,D.value(xs,i,2n),D.value(xs,i,11n),first,path(xs,ys,zs,fs,L.row(in,first)),name(text,tokens,L.row(in,word)),path(xs,ys,zs,fs,L.row(in,left)),
    A.result(xs,ys,zs,fs,b,c,D.wide(first)),A.result(xs,ys,zs,fs,b,c,D.wide(left)),T.valid(text,tokens,D.wide(word)),W.same(X.selected(text,tokens,D.wide(word)),W.whole([108n,101n,110n])),A.miss(b,c),ok,
    here => yes => reached(text,tokens,xs,ys,zs,fs,a,b,c,in,first,here,yes),here => yes => fits(text,tokens,in,word,here,yes),here => yes => reached(text,tokens,xs,ys,zs,fs,a,b,c,in,left,here,yes),P.missed(b,c))
